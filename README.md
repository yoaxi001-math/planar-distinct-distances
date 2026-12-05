# Planar distinct distances in structured point sets

**结构化平面点集的不同距离数**。给定平面上的 $N$ 个点，它们之间一共有多少种不同的正距离？本项目研究格点、保留等长关系的变形，以及部分点落在圆上等特殊情形。

**关键词**　Erdős 不同距离问题、仿射方格、弦长、等长刚性、Lean 4。

**验证范围**　草稿提出了稠密仿射方格的距离下界等结果。Lean 已检验薄条带等长计数、反演距离比、半径清单的因数界，以及给定重合上界后的单圆计数定理。完整 Erdős 猜想仍开放。

[中文成果与证明说明](docs/RESULTS.zh-CN.md) · [单圆定理的 Lean 源码](CircleDistanceBounds.lean) · [逐公式验证索引](docs/COVERAGE.md) · [数学课题目录](https://github.com/yoaxi001-math/math-projects)
This repository accompanies research notes on special cases of the Erdős planar distinct distances problem. For a finite point set, the distance count uses positive distances. Squaring preserves equality and positivity, so the Lean proofs usually work with squared distances.

The formal development currently covers selected results. The [coverage index](docs/COVERAGE.md) links each numbered display to the [full mathematical draft](docs/manuscript.tex). Unnumbered arguments in the draft also need individual review.

| Lean source | Results |
|---|---|
| [PlanarIdentities](PlanarIdentities.lean) | Orthogonal parametrization of a binary quadratic form (24), the finite approximate-energy bound (53), the inversion ratio (54), and the perpendicularity criterion for equal projection labels. |
| [ChordRadii](ChordRadii.lean) | The divisor bound in (48) for the intersection of two radius lists, allowing a different finite set of integer heights for each chord. The asymptotic multiplicity assertion in the same display remains open in this formalization. |
| [CircleDistanceBounds](CircleDistanceBounds.lean) | Unit-circle collisions, list intersections, representative selection, the conditional bound underlying (84), and the quotient-set estimate used in (85). |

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


For (84), Lean also proves that each cross-variable cancellation forces related pins and that homogeneous monomial data determine a nonzero pair up to simultaneous negation. 公式（84）的跨变量抵消与齐次解的共同符号歧义已通过 Lean 检查。

For (71), PlanarIdentities.projection_energy proves the exact collision count as a diagonal term plus ordered perpendicular segment pairs for every finite planar set. 方格上的渐近估计仍待验证。

Equation (71) now includes the exact direction-grouped identity, the square grid’s quarter-turn symmetry, and an explicit reciprocal-square sieve bound. 公式（71）的方向分组等式、方格垂直方向的计数对称性及筛法中的倒数平方和上界均已验证。

For (71), ChordRadii.primitive_shell_count gives at least 2Q²/9 positive primitive vectors with Q < max(x,y) ≤ 2Q. 每个上述尺度区间的互素向量数下界已通过 Lean 验证。

For (71), Lean proves uniqueness of primitive positive slope representatives and a constructive lower bound on the number of grid segments per direction. 互素斜率的唯一性和方格中每个方向的线段数下界已验证。

[DistanceProgressions](DistanceProgressions.lean) proves the residue matrix rank bound used in (58) over every field. 公式（58）的剩余类矩阵秩下界已验证，整数性和距离下界仍为书面推导。

For (58), Lean also verifies rank at most four and vanishing of every five-by-five minor of a scaled planar squared-distance matrix. 平面平方距离矩阵的秩上界与全部五阶子式消失已验证。

For (43), Lean checks reconstruction from three noncollinear anchors and gives an exact test for realizable squared-distance triples. 三个不共线锚点的距离重建与可实现性判据已验证，有限秩计数仍待验证。

For (43), two_anchor_monomial excludes nonconstant monomial squared-distance curves on the entire positive parameter axis already for two distinct anchors. 两个不同锚点已足以排除定义在全部正参数上的非常数单项式距离曲线。

For (43), equal within-block log ratios force endpoint uniqueness when the joint zeros of the blocks are realizable radius triples. 在各组同时为零即可实现距离三元组的假设下，组内对数比值唯一确定端点。
