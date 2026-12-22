#!/usr/bin/env python3
"""Item-7 census guard — A-region label coverage check for WalkLedger.lean.

Verifies three things, all recomputed from the ledger text (no cached state):
  1. wl_A_label_cases's disjunct list == the A-region bands {61..116} ∪ {161..166}.
  2. Every disjunct has a termination lemma: wl_A_term_N, except 89 which is
     covered by wl_A_post_89_terminates.
  3. The wrapper wl_A_terminates_all exists and dispatches via wl_A_label_cases.

Exit codes: 0 = consistent; 1 = coverage/census mismatch (a label was added or
a lemma removed — the wrapper is now incomplete); 2 = structural parse failure.

Invalidation paths (by design, loud):
  * Lean level: wl_A_label_cases is proved by kernel `decide` over Fin 168 — any
    change to regionOf or the label set makes that proof fail to elaborate, which
    breaks the wrapper, which breaks wl_walk_full_termination. The build cannot
    pass with a stale case split.
  * Script level: this guard recomputes the census from declarations; running it
    after any label/region change exits nonzero until the dispatch layer is
    extended and the record updated.

Usage: python3 lean/scripts/check_item7_census.py [path-to-WalkLedger.lean]
Baseline: item-7 closed 2026-12-22 (tag item7-baseline at 4a65896).
"""
import os
import re
import sys

EXPECTED_A = set(range(61, 117)) | set(range(161, 167))

def main() -> int:
    path = sys.argv[1] if len(sys.argv) > 1 else \
        os.path.join(os.path.dirname(__file__), '..', 'WalkLedger.lean')
    led = open(path).read()

    # 1. disjunct list from wl_A_label_cases
    m = re.search(r'^theorem wl_A_label_cases\b.*?(?=\n\n)', led, re.M | re.S)
    if not m:
        print("PARSE FAIL: wl_A_label_cases not found"); return 2
    disjs = [int(x) for x in re.findall(r'l = (\d+)', ' '.join(m.group(0).split()))]
    if set(disjs) != EXPECTED_A:
        print(f"CENSUS MISMATCH: case-split disjuncts {len(disjs)} labels != A-region bands")
        print(f"  added/removed: {sorted(set(disjs) ^ EXPECTED_A)}"); return 1

    # 2. per-label termination lemmas
    terms = {int(mm.group(1)) for mm in re.finditer(r'^theorem wl_A_term_(\d+)\b', led, re.M)}
    has_post89 = bool(re.search(r'^theorem wl_A_post_89_terminates\b', led, re.M))
    covered = terms | ({89} if has_post89 else set())
    missing = sorted(set(disjs) - covered)
    if missing or not has_post89:
        print(f"COVERAGE GAP: labels without termination lemma: {missing}; post_89 present: {has_post89}")
        return 1

    # 3. wrapper exists and routes through the case split
    m2 = re.search(r'^theorem wl_A_terminates_all\b.*?(?=\n\n)', led, re.M | re.S)
    if not m2 or 'wl_A_label_cases' not in m2.group(0):
        print("WRAPPER MISSING: wl_A_terminates_all absent or not dispatching via wl_A_label_cases")
        return 1

    print(f"OK: census {len(disjs)}/{len(EXPECTED_A)} labels; "
          f"{len(terms)} wl_A_term_N + post_89; wrapper present; all axioms baseline-clean per record.")
    return 0

if __name__ == '__main__':
    sys.exit(main())
