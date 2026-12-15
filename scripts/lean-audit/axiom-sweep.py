#!/usr/bin/env python3
"""Gym Lean audit: per-library #print axioms sweep.

For each declared lean_lib (plus two orphan work files):
  1. parse source for public top-level theorem/lemma/def/abbrev names
     (namespace-stack aware; skips `private`)
  2. generate an audit .lean with `import <lib>` + one `#print axioms` per name
  3. run it via `lake env lean`, capture verbatim output
  4. aggregate: per-declaration axiom lists, flag sorryAx / non-standard axioms

Output: scratch/gym-audit/axioms-<lib>.log (verbatim) + axioms-summary.json
"""
import json
import re
import subprocess
import sys
from pathlib import Path

LEAN_DIR = Path("/home/crombo/projects/experiments/shor-grover-exploration/lean")
SCRATCH = Path.home() / ".hermes/cache/scratch/gym-audit"
SCRATCH.mkdir(parents=True, exist_ok=True)

# lib name -> source files whose declarations we sweep.
# KvCacheCompress: only the root module (directory copy checked separately).
LIBS = {
    "PositionalCompress": ["PositionalCompress/PositionalCompress.lean"],
    "KvCacheCompress": ["KvCacheCompress.lean"],
    "PvsNP": ["PvsNP.lean"],
    "RiemannHypothesis": ["RiemannHypothesis.lean"],
    "VPvsVNP": ["VPvsVNP.lean"],
    "NumberTheoryRSA": ["NumberTheoryRSA.lean"],
    "SimpleTMToFinTM2": ["SimpleTMToFinTM2.lean"],
    "HSPSkeleton": ["HSPSkeleton.lean"],
    "AlphaRenaming": ["AlphaRenaming.lean"],
    "ExprLocallyNameless": ["ExprLocallyNameless.lean"],
    "PrimeSpectrum": ["PrimeSpectrum.lean"],
    "ConcreteGroups": ["ConcreteGroups.lean"],
    "ShorSkeleton": ["ShorSkeleton.lean"],
    "MagnitudeGeometry": ["MagnitudeGeometry.lean"],
}
# Orphan work files (not lean_libs): swept via direct elaboration, import PvsNP.
ORPHANS = ["G3Evaluator.lean", "CookLevinControls.lean"]

NS_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.']*)")
SEC_RE = re.compile(r"^\s*section\b")
END_NAMED_RE = re.compile(r"^\s*end\s+([A-Za-z_][A-Za-z0-9_.']*)")
END_BARE_RE = re.compile(r"^\s*end\s*$")
DECL_RE = re.compile(
    r"^\s*(protected\s+|private\s+)?(theorem|lemma|def|abbrev)\s+"
    r"(?:\{[^}]*\}\s*(?:\[[^\]]*\]\s*)?)?([A-Za-z_][A-Za-z0-9_.']*)"
)


def strip_block_comments(lines):
    """Yield (lineno, line) with /- -/ block comments blanked (nesting-aware)."""
    out = []
    depth = 0
    for idx, line in enumerate(lines, 1):
        buf = []
        i = 0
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
        out.append((idx, "".join(buf)))
    return out


def extract_decls(path: Path):
    """Public top-level theorem/lemma/def/abbrev full names, namespace-aware."""
    lines = strip_block_comments(path.read_text(errors="replace").split("\n"))
    stack = []  # entries: ("ns", name) or ("sec", name_or_None)
    decls = []
    for _, line in lines:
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
            name = m.group(1)
            for j in range(len(stack) - 1, -1, -1):
                if stack[j][1] == name:
                    del stack[j]
                    break
            continue
        if END_BARE_RE.match(line) and stack:
            stack.pop()
            continue
        dm = DECL_RE.match(line)
        if dm:
            priv, kind, name = dm.group(1), dm.group(2), dm.group(3)
            if not priv:
                ns_parts = [n for (t, n) in stack if t == "ns" and n]
                full = ".".join(ns_parts + [name])
                decls.append((full, kind))
    return decls


def run_sweep(lib: str, imports: list[str], decls: list[tuple[str, str]]):
    audit = SCRATCH / f"axioms-src-{lib}.lean"
    log = SCRATCH / f"axioms-{lib}.log"
    with open(audit, "w") as f:
        for imp in imports:
            f.write(f"import {imp}\n")
        for full, kind in decls:
            f.write(f"#print axioms {full}\n")
    proc = subprocess.run(
        ["lake", "env", "lean", str(audit)],
        cwd=LEAN_DIR, capture_output=True, text=True, timeout=900,
    )
    log.write_text(proc.stdout + ("\n--- STDERR ---\n" + proc.stderr if proc.stderr else ""))
    return proc.returncode


def parse_log(lib: str):
    """Parse verbatim sweep output into {decl: axioms|status}."""
    text = (SCRATCH / f"axioms-{lib}.log").read_text(errors="replace")
    results = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        results[m.group(1)] = {"axioms": [a.strip() for a in m.group(2).split(",") if a.strip()]}
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", text):
        results[m.group(1)] = {"axioms": []}
    unknown = re.findall(r"unknown identifier '([^']+)'", text)
    errors = [l for l in text.splitlines() if ": error:" in l and "unknown identifier" not in l]
    return results, sorted(set(unknown)), errors


def main():
    summary = {}
    targets = [(lib, flist, lib) for lib, flist in LIBS.items()]
    for lib, files, _ in targets:
        decls = []
        for rel in files:
            decls.extend(extract_decls(LEAN_DIR / rel))
        print(f"[{lib}] {len(decls)} public decls extracted", flush=True)
        rc = run_sweep(lib, [lib], decls)
        results, unknown, errors = parse_log(lib)
        flagged = {d: r["axioms"] for d, r in results.items()
                   if any(a not in ("propext", "Classical.choice", "Quot.sound") for a in r["axioms"])}
        summary[lib] = {
            "rc": rc, "decls_extracted": len(decls), "resolved": len(results),
            "unknown_identifiers": unknown, "other_errors": errors[:10],
            "flagged_nonstandard_axioms": flagged,
        }
        print(f"[{lib}] rc={rc} resolved={len(results)}/{len(decls)} "
              f"unknown={len(unknown)} flagged={len(flagged)}", flush=True)
    # Orphans: direct elaboration (they import PvsNP themselves)
    for rel in ORPHANS:
        lib = Path(rel).stem
        decls = extract_decls(LEAN_DIR / rel)
        print(f"[{lib}:orphan] {len(decls)} public decls extracted", flush=True)
        audit = SCRATCH / f"axioms-src-{lib}.lean"
        log = SCRATCH / f"axioms-{lib}.log"
        with open(audit, "w") as f:
            for full, kind in decls:
                f.write(f"#print axioms {full}\n")
        # prepend nothing; the file's own imports apply when run from LEAN_DIR?
        # No: lake env lean <file> elaborates the file standalone — its `import PvsNP` works.
        proc = subprocess.run(["lake", "env", "lean", str(audit)],
                              cwd=LEAN_DIR, capture_output=True, text=True, timeout=900)
        # The audit file lacks the orphan's imports; regenerate with them.
        src_imports = [l.strip() for l in (LEAN_DIR / rel).read_text(errors="replace").splitlines()
                       if l.strip().startswith("import ")]
        with open(audit, "w") as f:
            for imp in src_imports:
                f.write(imp + "\n")
            for full, kind in decls:
                f.write(f"#print axioms {full}\n")
        proc = subprocess.run(["lake", "env", "lean", str(audit)],
                              cwd=LEAN_DIR, capture_output=True, text=True, timeout=900)
        log.write_text(proc.stdout + ("\n--- STDERR ---\n" + proc.stderr if proc.stderr else ""))
        results, unknown, errors = parse_log(lib)
        flagged = {d: r["axioms"] for d, r in results.items()
                   if any(a not in ("propext", "Classical.choice", "Quot.sound") for a in r["axioms"])}
        summary[lib + " (orphan)"] = {
            "rc": proc.returncode, "decls_extracted": len(decls), "resolved": len(results),
            "unknown_identifiers": unknown, "other_errors": errors[:10],
            "flagged_nonstandard_axioms": flagged,
        }
        print(f"[{lib}:orphan] rc={proc.returncode} resolved={len(results)}/{len(decls)} "
              f"unknown={len(unknown)} flagged={len(flagged)}", flush=True)

    out = SCRATCH / "axioms-summary.json"
    out.write_text(json.dumps(summary, indent=2))
    print(f"\nWROTE {out}")
    # Console digest: everything flagged with sorryAx or other non-standard axioms
    print("\n=== FLAGGED (non-standard axioms) ===")
    for lib, s in summary.items():
        for d, ax in s["flagged_nonstandard_axioms"].items():
            print(f"{lib}: {d} -> {ax}")


if __name__ == "__main__":
    main()