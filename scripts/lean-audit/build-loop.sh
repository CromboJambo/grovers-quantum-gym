#!/bin/bash
# Gym-scale Lean audit: build each declared lean_lib explicitly, one status line per target.
# Never bare `lake build` (no-default-target trap); explicit targets only.
cd /home/crombo/projects/experiments/shor-grover-exploration/lean || exit 1
TARGETS="PositionalCompress KvCacheCompress PvsNP RiemannHypothesis VPvsVNP NumberTheoryRSA SimpleTMToFinTM2 HSPSkeleton AlphaRenaming ExprLocallyNameless PrimeSpectrum ConcreteGroups ShorSkeleton MagnitudeGeometry"
SCRATCH="$HOME/.hermes/cache/scratch/gym-audit"
mkdir -p "$SCRATCH"
for t in $TARGETS; do
  echo "=== BUILD START: $t $(date -u +%FT%TZ) ==="
  lake build "$t" > "$SCRATCH/build-$t.log" 2>&1
  ec=$?
  echo "=== BUILD EXIT: $ec TARGET: $t $(date -u +%FT%TZ) ==="
done
echo "ALL-BUILDS-DONE"