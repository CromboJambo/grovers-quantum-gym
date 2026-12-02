# Geodesic Tensor Diffusion (GTD) for Local Riemannian Metric Estimation

**Paper:** arXiv:2612.02345v1 [cs.LG, stat.ML], December 2, 2026  
**Authors:** Clémentine Puy, Etienne Rolet  
**Affiliations:** Inria Paris; CNRS & Sorbonne Université, LIP6  
**Source URL:** https://arxiv.org/pdf/2612.02345  
**Local copy:** `papers/geodesic_tensor_diffusion/paper.pdf`

## Core Idea

The metric tensor (local ruler) of a data manifold is the **second moment of short random steps** on that manifold:

```
(1 / (c_K · h²)) · E[(y−x)(y−x)ᵀ] ≈ P_x   (tangent projector = metric in ambient coords)
```

where c_K is a kernel constant and h is the step bandwidth. This extends the delta-encoding
work in `lean/KvCacheCompress.lean` from first moments (individual deltas, error bounds)
to second moments (covariance/metric tensor).

## Key Results

1. **Theorem 1 (Density independence):** GTD estimates do not depend on sampling density
   (after α=1 normalization from diffusion maps).

2. **Theorem 2 (Curvature bias):** Systematic error is an explicit curvature term of order h².

3. **Theorem 3 (Consistency):** Uniformly consistent estimator; error depends on ambient
   dimension D only through log D.

4. **Algorithm:** One truncated Dijkstra search + one rank-d SVD per sample. Linear in D,
   embarrassingly parallel, never forms a full D×D matrix.

## Connection to KV Cache Compression (PESTI)

The GTD framework provides the geometric interpretation of what delta encoding captures:

| KvCacheCompress.lean (existing) | GTD extension |
|--------------------------------|---------------|
| Individual deltas δ_t = v[t] - v[t-1] | Displacement vectors y-x on manifold |
| Quantization bound |δ/2| per step | Kernel bandwidth h |
| Error accumulation n·δ/2 (open-loop) | Second moment M = (1/n) Σ δᵢδᵢᵀ |
| Anchor-based reset | Density normalization (α=1) |
| 1D scalar deltas per component | D×D metric tensor from vector deltas |

**Practical implication for PESTI:** KV cache entries don't live in flat Euclidean space —
they live on a curved manifold. The local metric estimated by GTD tells you:
- Which directions in embedding space are "expensive" (high curvature)
- How to weight similarity search in KV caches (geodesic vs Euclidean distance)
- How quantization error propagates through the true geometry, not just coordinate-wise

## Verification Status

Preprint as of December 2, 2026. Not yet peer-reviewed. Claims validated against synthetic
manifolds (Swiss roll, sphere, rotation manifolds) and real datasets (MNIST, CIFAR-10).

## Gym Integration

This paper extends the delta-encoding formalization in `lean/KvCacheCompress.lean` with
second-moment analysis. The Rust implementation in `src/geodesic_tensor_diffusion.rs`
demonstrates GTD on synthetic manifolds to test understanding of:
- Second moment estimation from displacement vectors
- Density normalization
- Tangent space recovery via SVD
