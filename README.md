# Planar distinct distances in structured point sets

**结构化平面点集的不同距离数**。给定平面上的 $N$ 个点，它们之间一共有多少种不同的正距离？本项目研究格点、保留等长关系的变形，以及部分点落在圆上等特殊情形。

**关键词**　Erdős 不同距离问题、仿射方格、弦长、等长刚性、Lean 4。

**验证范围**　草稿提出了稠密仿射方格的距离下界等结果。Lean 已检验三点距离重建、平方距离矩阵的秩界、投影重合的精确计数及带假设的单圆下界。公式（43）的有限秩计数、（58）的整数性和（71）的方格渐近估计仍待完成。完整 Erdős 猜想仍开放。

[中文成果与证明说明](docs/RESULTS.zh-CN.md) · [单圆定理的 Lean 源码](CircleDistanceBounds.lean) · [逐公式验证索引](docs/COVERAGE.md) · [数学课题目录](https://github.com/yoaxi001-math/math-projects)

This repository accompanies research notes on special cases of the Erdős planar distinct distances problem. For a finite point set, the distance count uses positive distances. Squaring preserves equality and positivity, so the Lean proofs usually work with squared distances.

The formal development currently covers selected results. The [coverage index](docs/COVERAGE.md) links each numbered display to the [full mathematical draft](docs/manuscript.tex). Unnumbered arguments in the draft also need individual review.

| Lean source | Results |
|---|---|
| [PlanarIdentities](PlanarIdentities.lean) | Orthogonal parametrization of a binary quadratic form (24), the finite approximate-energy bound (53), the inversion ratio (54), three-anchor reconstruction and the monomial-curve exclusion (43), and the direction-grouped projection identity and grid segment lower bound (71). Within-block ratios determine an endpoint assuming realizability of the block zero locus. |
| [DistanceProgressions](DistanceProgressions.lean) | The planar squared-distance matrix has rank at most four; all five-by-five minors vanish. The residue rank bound in (58) is also checked. |
| [ChordRadii](ChordRadii.lean) | The divisor bound in (48) for the intersection of two radius lists, allowing a different finite set of integer heights for each chord. For (71), each dyadic shell contains at least 2Q²/9 positive primitive vectors. The asymptotic multiplicity assertion in the same display remains open in this formalization. |
| [CircleDistanceBounds](CircleDistanceBounds.lean) | Unit-circle collisions, list intersections, representative selection, cross-variable cancellations and homogeneous fibers, the conditional bound underlying (84), and the quotient-set estimate used in (85). |

In (84), if every two unrelated pins share at most B squared-distance labels, the normalized formal theorem gives N ≤ 33D or M² ≤ 16BD. The proof constructs the representatives. The rank-dependent estimate for B requires an additional arithmetic argument. In (85) the checked circle lemma gives at most 2d+1 distinct ratios for d positive chord lengths. The manuscript also uses a separate low-rank extraction theorem in the proof of (85).

## How the results fit together

- **Lattices and grids.** The notes study how the number of distances changes with the number field, the shape of the observation window, and the density of a subset. Equation (24) parametrizes a quadratic-form collision used in the affine-grid argument for (23).
- **What equal distances reveal about coordinates.** Several sections ask when observed equal lengths force points into a smaller field or force a map of a grid to agree with a similarity. These include (34), (40), (65)–(66), and (80)–(82).
- **Repeated distances, short arcs, and projections.** These sections count coincidences or bound their concentration. For example, (53) converts equal distances in a thin strip into near-equalities between differences on a line; (67)–(79) examine differences measured from pins and combinations of independent squared lengths.
- **Points on circles with arithmetic restrictions.** Equation (84) uses one circle and a rank constraint, (85) tests the chord lengths on one circle, and (86) treats several circles and distances from individual pins. The first two share substantial ingredients.

These are reading routes through the draft. Only the specific Lean declarations above have been checked.
## Reproduce

With Git and Elan installed, run these commands in the repository root.

```sh
lake update
lake exe cache get
lake build
```

The toolchain and mathlib release are both pinned to 4.19.0. Each module can also be checked directly with `lake env lean -DwarningAsError=true FILE.lean`. The named declarations can be inspected with Lean's `#print` and `#print axioms`. The manuscript discusses the full conjecture as motivation. Its remaining written arguments have a different verification status from the declarations listed above.
