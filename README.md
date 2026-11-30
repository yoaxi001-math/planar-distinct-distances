# Planar distinct distances in structured point sets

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

