import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

namespace DistanceProgressions

open scoped BigOperators
open Module LinearMap

variable {K : Type*} [Field K]

/-- The matrix with zero diagonal and constant off-diagonal entry c. -/
def residueMap (n : ℕ) (c : K) : (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun v i := c * ((∑ j, v j) - v i)
  map_add' v w := by ext i; simp [Finset.sum_add_distrib]; ring
  map_smul' r v := by ext i; simp [← Finset.mul_sum]; ring

/-- Over every field a nonzero constant off the diagonal gives rank ≥ n−1,
including characteristics dividing n−1. -/
theorem residue_rank (n : ℕ) {c : K} (hc : c ≠ 0) :
    n ≤ finrank K (range (residueMap n c)) + 1 := by
  classical
  let f := residueMap n c
  have mono : ker f ≤ Submodule.span K {fun _ : Fin n => (1 : K)} := by
    intro v hv
    apply Submodule.mem_span_singleton.mpr
    refine ⟨∑ j, v j, ?_⟩
    ext i
    have e := congrFun (LinearMap.mem_ker.mp hv) i
    change c * ((∑ j, v j) - v i) = 0 at e
    simpa using sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hc)
  have small : finrank K (ker f) ≤ 1 := (Submodule.finrank_mono mono).trans (by
    simpa using (finrank_span_le_card ({fun _ : Fin n => (1 : K)} : Set (Fin n → K))))
  have total := f.finrank_range_add_finrank_ker
  simp at total
  change n ≤ finrank K (range f) + 1
  omega

#print axioms residue_rank
end DistanceProgressions

