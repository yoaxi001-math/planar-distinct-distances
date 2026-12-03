import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
/-- Four coefficients describe each column combination of squared distances. -/
def synthesize (n : ℕ) (x y : Fin n → K) : (Fin 4 → K) →ₗ[K] (Fin n → K) where
  toFun w i := (x i^2+y i^2)*w 0 + w 1 + x i*w 2 + y i*w 3
  map_add' v w := by ext i; simp; ring
  map_smul' r v := by ext i; simp; ring

/-- Row and column points may be chosen independently; the matrix can also
be rescaled, as needed when clearing denominators in (58). -/
def distanceMap (n m : ℕ) (x y : Fin n → K) (u v : Fin m → K) (c : K) :
    (Fin m → K) →ₗ[K] (Fin n → K) where
  toFun w i := ∑ j, c*((x i-u j)^2+(y i-v j)^2)*w j
  map_add' w z := by ext i; simp [mul_add,Finset.sum_add_distrib]
  map_smul' r w := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem distance_rank_le_four (n m : ℕ) (x y : Fin n → K) (u v : Fin m → K) (c : K) :
    finrank K (range (distanceMap n m x y u v c)) ≤ 4 := by
  have sub : range (distanceMap n m x y u v c) ≤ range (synthesize n x y) := by
    rintro _ ⟨w,rfl⟩
    refine ⟨![∑ j, c*w j, ∑ j, c*(u j^2+v j^2)*w j,
      ∑ j, -(2*c*u j)*w j, ∑ j, -(2*c*v j)*w j], ?_⟩
    ext i
    change (x i^2+y i^2)*(∑ j, c*w j) + (∑ j, c*(u j^2+v j^2)*w j) +
      x i*(∑ j, -(2*c*u j)*w j) + y i*(∑ j, -(2*c*v j)*w j) = _
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact (Submodule.finrank_mono sub).trans (by simpa using (synthesize n x y).finrank_range_le)

#print axioms distance_rank_le_four
/-- Every five-by-five minor vanishes, even with independent row and
column choices. -/
theorem five_distance_det (A : Matrix (Fin 5) (Fin 5) K)
    (x y u v : Fin 5 → K) (c : K)
    (entries : ∀ i j, A i j = c*((x i-u j)^2+(y i-v j)^2)) : A.det = 0 := by
  by_contra h
  have unitA : IsUnit A := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h)
  have eval (w : Fin 5 → K) : A.mulVec w = distanceMap 5 5 x y u v c w := by
    ext i
    simp [Matrix.mulVec, dotProduct, distanceMap, entries]
  have inj : Function.Injective (distanceMap 5 5 x y u v c) := by
    intro w z eqn
    apply Matrix.mulVec_injective_of_isUnit unitA
    rw [eval,eval,eqn]
  have bound := distance_rank_le_four 5 5 x y u v c
  rw [LinearMap.finrank_range_of_inj inj] at bound
  simp at bound
#print axioms five_distance_det
end DistanceProgressions








