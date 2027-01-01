#!/usr/bin/env python3
"""Concat-sweep: axiom-check declarations that classic import can't see.

Covers (a) module-system files whose constants aren't externally visible
(RiemannHypothesis, VPvsVNP, NumberTheoryRSA, ConcreteGroups) and (b) orphan
work files whose own declarations were never elaborated by the import-based
sweep (G3Evaluator, CookLevinControls).

Method: audit file = original source + appended `#print axioms` lines, so the
declarations elaborate in-place. Fixed name regex includes `!?` (getElem! et al).

Merges results into axioms-summary.json; verbatim logs to axioms-concat-*.log.
"""
import json
import re
import subprocess
from pathlib import Path

LEAN_DIR = Path("/home/crombo/projects/experiments/shor-grover-exploration/lean")
SCRATCH = Path.home() / ".hermes/cache/scratch/gym-audit"

TARGETS = {
    "RiemannHypothesis": "RiemannHypothesis.lean",
    "VPvsVNP": "VPvsVNP.lean",
    "NumberTheoryRSA": "NumberTheoryRSA.lean",
    "ConcreteGroups": "ConcreteGroups.lean",
    "G3Evaluator (orphan)": "G3Evaluator.lean",
    "CookLevinControls (orphan)": "CookLevinControls.lean",
    "ThetaLiftMechanism": "ThetaLiftMechanism.lean",
    "DistanceSetCertificates": "DistanceSetCertificates.lean",
    "LatticeEnergyCertificates": "LatticeEnergyCertificates.lean",
    "TensorRankCertificates": "TensorRankCertificates.lean",
    "ThreeObserversCertificates": "ThreeObserversCertificates.lean",
}

NAME = r"[A-Za-z_][A-Za-z0-9_.'!?]*"
NS_RE = re.compile(rf"^\s*namespace\s+({NAME})")
SEC_RE = re.compile(r"^\s*section\b")
END_NAMED_RE = re.compile(rf"^\s*end\s+({NAME})")
END_BARE_RE = re.compile(r"^\s*end\s*$")
DECL_RE = re.compile(
    rf"^\s*(protected\s+|private\s+)?(theorem|lemma|def|abbrev)\s+"
    rf"(?:\{{[^}}]*\}}\s*(?:\[[^\]]*\]\s*)?)?({NAME})"
)


def strip_block_comments(lines):
    out, depth = [], 0
    for line in lines:
        buf, i = [], 0
        while i < len(line):
            if depth > 0:
                if line.startswith("-/", i):
                    depth -= 1
                    i += 2
                    continue
                i += 1
                continue
            if line.startswith("/-", i):
                depth += 1
                i += 2
                continue
            buf.append(line[i])
            i += 1
        out.append("".join(buf))
    return out


def extract_decls(path: Path):
    lines = strip_block_comments(path.read_text(errors="replace").split("\n"))
    stack, decls = [], []
    for line in lines:
        s = line.strip()
        if s.startswith("--"):
            continue
        m = NS_RE.match(line)
        if m:
            stack.append(("ns", m.group(1)))
            continue
        if SEC_RE.match(line):
            em = re.match(r"^\s*section\s+([A-Za-z_][A-Za-z0-9_.']*)", line)
            stack.append(("sec", em.group(1) if em else None))
            continue
        m = END_NAMED_RE.match(line)
        if m:
            for j in range(len(stack) - 1, -1, -1):
                if stack[j][1] == m.group(1):
                    del stack[j]
                    break
            continue
        if END_BARE_RE.match(line) and stack:
            stack.pop()
            continue
        dm = DECL_RE.match(line)
        if dm and not dm.group(1):  # skip private
            ns_parts = [n for (t, n) in stack if t == "ns" and n]
            decls.append(".".join(ns_parts + [dm.group(3)]))
    return decls


def main():
    summary_path = SCRATCH / "axioms-summary.json"
    summary = json.loads(summary_path.read_text()) if summary_path.exists() else {}

    for lib, rel in TARGETS.items():
        path = LEAN_DIR / rel
        src = path.read_text(errors="replace")
        decls = extract_decls(path)
        stem = Path(rel).stem
        audit = SCRATCH / f"concat-{stem}.lean"
        log_path = SCRATCH / f"axioms-concat-{stem}.log"
        with open(audit, "w") as f:
            f.write(src.rstrip("\n") + "\n\n")
            for full in decls:
                f.write(f"#print axioms {full}\n")
        proc = subprocess.run(
            ["lake", "env", "lean", str(audit)],
            cwd=LEAN_DIR, capture_output=True, text=True, timeout=900,
        )
        log_path.write_text(proc.stdout + ("\n--- STDERR ---\n" + proc.stderr if proc.stderr else ""))
        text = log_path.read_text(errors="replace")
        results = {}
        for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
            results[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
        for m in re.finditer(r"'([^']+)' does not depend on any axioms", text):
            results[m.group(1)] = []
        unknown = sorted(set(re.findall(r"unknown (?:identifier|constant) `?([^'`\s]+)'?", text)))
        errors = [l for l in text.splitlines() if ": error:" in l][:10]
        flagged = {d: ax for d, ax in results.items()
                   if any(a not in ("propext", "Classical.choice", "Quot.sound") for a in ax)}
        summary[lib] = {
            "method": "concat (source + #print axioms in one elaboration)",
            "rc": proc.returncode, "decls_extracted": len(decls), "resolved": len(results),
            "unknown_identifiers": unknown, "other_errors": errors,
            "flagged_nonstandard_axioms": flagged,
        }
        print(f"[{lib}] decls={len(decls)} resolved={len(results)}/{len(decls)} "
              f"rc={proc.returncode} unknown={len(unknown)} flagged={len(flagged)}", flush=True)
        for d, ax in flagged.items():
            print(f"    FLAGGED {d} -> {ax}", flush=True)

    summary_path.write_text(json.dumps(summary, indent=2))
    print(f"\nMERGED into {summary_path}")


if __name__ == "__main__":
    main()