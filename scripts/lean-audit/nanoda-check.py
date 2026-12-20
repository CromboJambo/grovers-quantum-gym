#!/usr/bin/env python3
"""Gym Lean audit: nanoda independent re-check of Aeneas-pilot artifacts.

Second comparator beside axiom-sweep.py. The axiom sweep trusts the Lean
kernel's own `#print axioms` tracking; this one re-typechecks the exported
proof terms with an independent Rust kernel (nanoda_bin, shipped in the Lean
toolchain as of 4.36) under a hard-error axiom policy:

    permitted_axioms = [propext, Classical.choice, Quot.sound]
    unpermitted_axiom_hard_error = true   (any other axiom aborts the check)
    nat_extension / string_extension = true ( proofs use Nat arithmetic;
                                              nanoda disables these by default )

Pipeline per target:
  1. `leanexport <module> -- <decl>` from the Aeneas backend dir — exports the
     TRANSITIVE DEPENDENCY CLOSURE of the decl (dumpConstant recurses via
     dumpDeps), so the NDJSON is self-contained for re-checking.
  2. nanoda_bin over that export with the config above.
  3. Verdict = exit code + "Checked N declarations" count.

--selftest runs two negative probes BEFORE the real targets (verify the
checker can go red before trusting green):
  a. allowlist-strip: first target's export re-checked with Classical.choice
     removed from permitted_axioms -> MUST hard-error.
  b. sorryAx probe: compile + export `theorem sorry_probe : True := by sorry`
     -> MUST hard-error on sorryAx.

Toolchain: binaries resolved via `elan which` from the Aeneas backend dir
(lean-toolchain pinned v4.36.0 — the same toolchain that built the oleans,
so exporter/checker versions match the artifact exactly).

Scope note: the anchor family joined the sweep after the I64.abs intrinsic
contract landed (AbsSpec) and `anchor_roundtrip` was proved axiom-clean —
its closure no longer carries the extraction's uninterpreted-abs axiom, so
the hard-error policy accepts it. Signature targets remain deferred.

Output: scratch/gym-audit/nanoda/<target>.{ndjson,log} + nanoda-summary.json
"""
import json
import os
import subprocess
import sys
import time
from pathlib import Path

SCRATCH = Path.home() / ".hermes/cache/scratch/gym-audit" / "nanoda"
SCRATCH.mkdir(parents=True, exist_ok=True)

BACKENDS_LEAN = Path.home() / "tools/aeneas-pilot/aeneas/backends/lean"
PILOT_OUTPUT = Path.home() / "tools/aeneas-pilot/output"

PERMITTED = ["propext", "Classical.choice", "Quot.sound"]

# (target name, lean module to import, declaration whose closure we export)
TARGETS = [
    ("delta_roundtrip", "DeltaRoundtrip", "DeltaRoundtrip.delta_roundtrip"),
    ("abs_spec", "AbsSpec", "AbsSpec.abs_spec"),
    ("abs_fail_spec", "AbsSpec", "AbsSpec.abs_fail_spec"),
    ("anchor_roundtrip", "AnchorSpec", "AnchorSpec.anchor_roundtrip"),
]


def resolve_bin(name: str) -> str:
    """Resolve a toolchain binary via elan from the pinned backend dir."""
    proc = subprocess.run(["elan", "which", name], cwd=BACKENDS_LEAN,
                          capture_output=True, text=True, timeout=30)
    if proc.returncode != 0:
        sys.exit(f"elan which {name} failed: {proc.stderr.strip()}")
    return proc.stdout.strip()


def export_closure(module: str, decl: str, dest: Path) -> int:
    """leanexport <module> -- <decl> with the pilot oleans on LEAN_PATH."""
    cmd = (f'LEAN_PATH="{PILOT_OUTPUT}:$LEAN_PATH" '
           f'{resolve_bin("leanexport")} {module} -- {decl}')
    with open(dest, "w") as out:
        proc = subprocess.run(["lake", "env", "sh", "-c", cmd],
                              cwd=BACKENDS_LEAN, stdout=out,
                              stderr=subprocess.PIPE, text=True, timeout=900)
    if proc.returncode != 0 or dest.stat().st_size == 0:
        print(f"  EXPORT FAILED rc={proc.returncode}: {proc.stderr.strip()[:300]}")
    return proc.returncode


def write_config(export_path: Path, permitted: list[str], log: Path) -> Path:
    cfg = {
        "export_file_path": str(export_path),
        "use_stdin": False,
        "num_threads": 4,
        "permitted_axioms": permitted,
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "print_success_message": True,
    }
    path = log.with_suffix(".json")
    path.write_text(json.dumps(cfg, indent=2))
    return path


def run_nanoda(nanoda_bin: str, cfg_path: Path, log: Path) -> tuple[int, str]:
    proc = subprocess.run([nanoda_bin, str(cfg_path)], capture_output=True,
                          text=True, timeout=3600)
    out = (proc.stdout + ("\n--- STDERR ---\n" + proc.stderr if proc.stderr else ""))
    log.write_text(out)
    return proc.returncode, out


def checked_count(output: str):
    for line in output.splitlines():
        if "Checked" in line and "declarations" in line:
            return line.strip()
    return None


def error_line(output: str):
    """First 'Error:' line from nanoda output (skip stderr separators)."""
    for line in output.splitlines():
        if line.startswith("Error:"):
            return line.strip()
    lines = [l for l in output.splitlines() if l.strip() and not l.startswith("---")]
    return lines[0].strip() if lines else ""


def selftest(nanoda_bin: str) -> dict:
    """Two negative probes: the checker MUST go red on both."""
    results = {}

    # (a) allowlist-strip on the first target's export
    first_nd = SCRATCH / f"{TARGETS[0][0]}.ndjson"
    if first_nd.exists():
        cfg = write_config(first_nd, ["propext"], SCRATCH / "selftest-strip")
        rc, out = run_nanoda(nanoda_bin, cfg, SCRATCH / "selftest-strip.log")
        ok = rc != 0 and "unpermitted axiom" in out
        results["allowlist_strip"] = {"verdict": "PASS" if ok else "FAIL",
                                      "rc": rc, "detail": error_line(out)}
    else:
        results["allowlist_strip"] = {"verdict": "SKIP", "detail": "no export yet"}

    # (b) sorryAx probe: compile + export a real sorry proof
    probe_dir = SCRATCH / "sorry-probe"
    probe_dir.mkdir(exist_ok=True)
    (probe_dir / "SorryProbe.lean").write_text("theorem sorry_probe : True := by sorry\n")
    lean_bin = resolve_bin("lean")
    # `lean -o` requires the input file to be contained in the project root;
    # run with cwd=probe_dir so the probe file is inside it.
    proc = subprocess.run([lean_bin, "-o", str(probe_dir / "SorryProbe.olean"),
                           str(probe_dir / "SorryProbe.lean")],
                          capture_output=True, text=True, timeout=120,
                          cwd=str(probe_dir))
    if proc.returncode != 0:
        results["sorry_axiom"] = {"verdict": "FAIL", "detail": f"probe compile rc={proc.returncode}"}
    else:
        cmd = (f'LEAN_PATH="{probe_dir}:$LEAN_PATH" '
               f'{resolve_bin("leanexport")} SorryProbe -- sorry_probe')
        nd = probe_dir / "probe.ndjson"
        with open(nd, "w") as out:
            subprocess.run(["lake", "env", "sh", "-c", cmd], cwd=BACKENDS_LEAN,
                           stdout=out, stderr=subprocess.DEVNULL, text=True, timeout=300)
        cfg = write_config(nd, PERMITTED, probe_dir / "cfg")
        rc, out = run_nanoda(nanoda_bin, cfg, probe_dir / "nanoda.log")
        ok = rc != 0 and "sorryAx" in out
        results["sorry_axiom"] = {"verdict": "PASS" if ok else "FAIL",
                                  "rc": rc, "detail": error_line(out)}
    return results


def main():
    nanoda_bin = resolve_bin("nanoda_bin")
    print(f"nanoda_bin: {nanoda_bin}", flush=True)

    summary = {"toolchain_binaries": {"nanoda_bin": nanoda_bin,
                                      "leanexport": resolve_bin("leanexport")}}

    if "--selftest" in sys.argv:
        # Selftest needs the first target's export for probe (a); build it first.
        for name, module, decl in TARGETS[:1]:
            nd = SCRATCH / f"{name}.ndjson"
            if not nd.exists():
                export_closure(module, decl, nd)
        st = selftest(nanoda_bin)
        summary["selftest"] = st
        for k, v in st.items():
            print(f"[selftest:{k}] {v['verdict']} — {v.get('detail', '')}", flush=True)
        if any(v["verdict"] == "FAIL" for v in st.values()):
            sys.exit("SELFTEST FAILED — harness cannot go red; verdicts untrustworthy")
        if "--only-selftest" in sys.argv:
            (SCRATCH / "nanoda-summary.json").write_text(json.dumps(summary, indent=2))
            return

    all_pass = True
    for name, module, decl in TARGETS:
        t0 = time.time()
        nd = SCRATCH / f"{name}.ndjson"
        print(f"[{name}] exporting closure of {decl} ...", flush=True)
        rc = export_closure(module, decl, nd)
        if rc != 0:
            summary[name] = {"verdict": "EXPORT_FAIL", "rc": rc}
            all_pass = False
            continue
        size_mb = nd.stat().st_size / 1e6
        cfg = write_config(nd, PERMITTED, SCRATCH / f"{name}")
        rc, out = run_nanoda(nanoda_bin, cfg, SCRATCH / f"{name}.log")
        elapsed = time.time() - t0
        count = checked_count(out)
        verdict = "PASS" if rc == 0 else "FAIL"
        if rc != 0:
            all_pass = False
        summary[name] = {"verdict": verdict, "rc": rc, "export_mb": round(size_mb, 1),
                         "checked": count, "seconds": round(elapsed, 1),
                         "first_error": error_line(out) if rc != 0 else None}
        print(f"[{name}] {verdict} rc={rc} export={size_mb:.1f}MB {elapsed:.0f}s — {count or out.strip()[:120]}",
              flush=True)

    summary["all_pass"] = all_pass
    (SCRATCH / "nanoda-summary.json").write_text(json.dumps(summary, indent=2))
    print(f"\nWROTE {SCRATCH / 'nanoda-summary.json'}")
    sys.exit(0 if all_pass else 1)


if __name__ == "__main__":
    main()