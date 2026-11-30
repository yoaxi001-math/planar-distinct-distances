import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Finite counting and unit-circle geometry for the Erdős #89 notes.
The overlap bound for different pins is an explicit input. -/

open Finset
open scoped BigOperators ComplexConjugate

namespace CircleDistanceBounds

noncomputable section
local instance {α : Type*} : DecidableEq α := Classical.decEq α

def unitCircle (u : ℂ) : Prop := Complex.normSq u = 1

def squaredDistance (p u : ℂ) : ℝ := Complex.normSq (u - p)

private lemma unit_mul_conj {u : ℂ} (hu : unitCircle u) : u * conj u = 1 := by
  rw [Complex.mul_conj, show Complex.normSq u = 1 from hu]
  simp

theorem collision_equation {p q u v : ℂ} (hu : unitCircle u) (hv : unitCircle v)
    (h : squaredDistance p u = squaredDistance q v) :
    conj p * u + p * conj u - conj q * v - q * conj v = conj p * p - conj q * q := by
  have e := congrArg (fun t : ℝ => (t : ℂ)) h
  change ((Complex.normSq (u - p) : ℂ)) = ((Complex.normSq (v - q) : ℂ)) at e
  simp only [Complex.normSq_eq_conj_mul_self, map_sub] at e
  linear_combination -e + unit_mul_conj hu - unit_mul_conj hv

/-- At equal distances from a noncentral pin, a second unit point is
either the first point or its reflection across the radial line. -/
theorem collision_or_reflection {p u v : ℂ} (hp : p ≠ 0)
    (hu : unitCircle u) (hv : unitCircle v)
    (h : squaredDistance p u = squaredDistance p v) :
    v = u ∨ v = p / (conj p * u) := by
  have e := collision_equation hu hv h
  have f : (u-v) * (conj p * u * v - p) = 0 := by
    linear_combination u*v*e - p*v*(unit_mul_conj hu) + p*u*(unit_mul_conj hv)
  rcases mul_eq_zero.mp f with h₁ | h₂
  · exact Or.inl (sub_eq_zero.mp h₁).symm
  · right
    have hc : conj p ≠ 0 := by simpa using hp
    have hz : u ≠ 0 := by
      intro hzero
      simpa [hzero] using unit_mul_conj hu
    apply (eq_div_iff (mul_ne_zero hc hz)).2
    linear_combination h₂

theorem half_as_many_pinned_labels (a : Finset ℂ)
    (ha : ∀ u ∈ a, unitCircle u) {p : ℂ} (hp : p ≠ 0) :
    a.card ≤ 2 * (a.image (squaredDistance p)).card := by
  apply Finset.card_le_mul_card_image
  intro t ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  let pair : Finset ℂ := {u, p / (conj p * u)}
  have sub : (a.filter fun v => squaredDistance p v = squaredDistance p u) ⊆ pair := by
    intro v hv
    obtain ⟨hv, he⟩ := Finset.mem_filter.mp hv
    simpa [pair] using collision_or_reflection hp (ha u hu) (ha v hv) he.symm
  calc
    _ ≤ pair.card := Finset.card_le_card sub
    _ ≤ 2 := by
      simpa [pair] using Finset.card_insert_le u ({p / (conj p * u)} : Finset ℂ)

/-- A finite incidence estimate. Both diagonal and off-diagonal
contributions are counted from the actual sets. -/
theorem list_second_moment {ι α : Type*} (pins : Finset ι) (labels : Finset α)
    (lists : ι → Finset α) (M B : ℕ)
    (inside : ∀ i ∈ pins, lists i ⊆ labels)
    (size : ∀ i ∈ pins, (lists i).card ≤ M)
    (overlap : ∀ i ∈ pins, ∀ j ∈ pins, i ≠ j → (lists i ∩ lists j).card ≤ B) :
    (∑ i ∈ pins, (lists i).card)^2 ≤
      labels.card * (pins.card * M + pins.card * (pins.card - 1) * B) := by
  classical
  let w (i : ι) (x : α) : ℕ := if x ∈ lists i then 1 else 0
  let d (x : α) : ℕ := ∑ i ∈ pins, w i x
  have mass (i) (hi : i ∈ pins) : ∑ x ∈ labels, w i x = (lists i).card := by
    unfold w
    rw [Finset.sum_boole]
    apply congrArg Finset.card
    ext x
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hx => ⟨inside i hi hx, hx⟩⟩
  have cross (i j) (hi : i ∈ pins) :
      ∑ x ∈ labels, w i x * w j x = (lists i ∩ lists j).card := by
    have h (x) : w i x * w j x = if x ∈ lists i ∩ lists j then 1 else 0 := by
      by_cases h₁ : x ∈ lists i <;> by_cases h₂ : x ∈ lists j <;> simp [w,h₁,h₂]
    simp_rw [h]
    rw [Finset.sum_boole]
    apply congrArg Finset.card
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨And.right, fun hx => ⟨inside i hi hx.1, hx⟩⟩
  have first : ∑ x ∈ labels, d x = ∑ i ∈ pins, (lists i).card := by
    dsimp [d]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl mass
  have row (i) (hi : i ∈ pins) :
      ∑ j ∈ pins, (lists i ∩ lists j).card ≤ M + (pins.card-1)*B := by
    rw [← Finset.add_sum_erase pins _ hi]
    simp only [Finset.inter_self]
    apply Nat.add_le_add (size i hi)
    calc
      _ ≤ ∑ _j ∈ pins.erase i, B := Finset.sum_le_sum fun j hj =>
        overlap i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
      _ = _ := by simp [Finset.card_erase_of_mem hi]
  have energy : ∑ x ∈ labels, d x ^ 2 ≤ pins.card * M + pins.card * (pins.card-1)*B := by
    calc
      _ = ∑ x ∈ labels, ∑ i ∈ pins, ∑ j ∈ pins, w i x * w j x := by
        apply Finset.sum_congr rfl
        intro x _
        change (∑ i ∈ pins, w i x)^2 = _
        rw [pow_two, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
      _ = ∑ i ∈ pins, ∑ j ∈ pins, (lists i ∩ lists j).card := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => cross i j hi
      _ ≤ ∑ _i ∈ pins, (M + (pins.card-1)*B) := Finset.sum_le_sum row
      _ = _ := by simp [Nat.mul_add, Nat.mul_assoc]
  rw [← first]
  exact (by simpa using Finset.sum_mul_sq_le_sq_mul_sq labels (fun _ => (1:ℕ)) d :
    (∑ x ∈ labels, d x)^2 ≤ labels.card * ∑ x ∈ labels, d x^2).trans
      (Nat.mul_le_mul_left _ energy)

/-- Exact finite form of the counting reduction for (84). The
number of common labels of distinct pins is its explicit input. -/
theorem circle_incidence_bound (a pins : Finset ℂ) (labels : Finset ℝ) (B : ℕ)
    (ha : ∀ u ∈ a, unitCircle u) (hp : ∀ p ∈ pins, p ≠ 0)
    (inside : ∀ p ∈ pins, a.image (squaredDistance p) ⊆ labels)
    (overlap : ∀ p ∈ pins, ∀ q ∈ pins, p ≠ q →
      (a.image (squaredDistance p) ∩ a.image (squaredDistance q)).card ≤ B) :
    (pins.card * a.card)^2 ≤ 4 * labels.card *
      (pins.card * a.card + pins.card * (pins.card-1) * B) := by
  let lists := fun p => a.image (squaredDistance p)
  have bound := list_second_moment pins labels lists a.card B inside
    (fun p _ => Finset.card_image_le) overlap
  have low : pins.card * a.card ≤ 2 * ∑ p ∈ pins, (lists p).card := by
    calc
      _ = ∑ _p ∈ pins, a.card := by simp
      _ ≤ ∑ p ∈ pins, 2 * (lists p).card :=
        Finset.sum_le_sum fun p h => half_as_many_pinned_labels a ha (hp p h)
      _ = _ := (Finset.mul_sum ..).symm
  calc
    _ ≤ (2 * ∑ p ∈ pins, (lists p).card)^2 := Nat.pow_le_pow_left low 2
    _ = 4 * (∑ p ∈ pins, (lists p).card)^2 := by ring
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 4 bound

/-- Converts the exact counting inequality into two alternatives.
The possible zero label is included in the allowance D + 1. -/
theorem numeric_alternative {N D k M B : ℕ}
    (hD : 0 < D) (hk : 0 < k) (hM : 0 < M) (hN : N ≤ 1 + 2*k*M)
    (h : (k*M)^2 ≤ 4*(D+1)*(k*M + k*(k-1)*B)) :
    N ≤ 33*D ∨ M^2 ≤ 16*B*D := by
  by_cases hsmall : (k-1)*B ≤ M
  · left
    have cmp := Nat.mul_le_mul_left k hsmall
    have e : k*M + k*(k-1)*B ≤ 2*(k*M) := by
      simpa only [Nat.mul_assoc] using (show k*M + k*((k-1)*B) ≤ 2*(k*M) by omega)
    have prod : (k*M)*(k*M) ≤ (k*M)*(8*(D+1)) := by
      calc
        _ = (k*M)^2 := by ring
        _ ≤ _ := h
        _ ≤ 4*(D+1)*(2*(k*M)) := Nat.mul_le_mul_left _ e
        _ = _ := by ring
    have c := Nat.le_of_mul_le_mul_left prod (Nat.mul_pos hk hM)
    nlinarith only [hN, c, hD]
  · right
    have major : M ≤ k*B := le_trans (by omega : M ≤ (k-1)*B)
      (Nat.mul_le_mul_right B (Nat.sub_le k 1))
    have c₁ := Nat.mul_le_mul_left k major
    have c₂ := Nat.mul_le_mul_right B (Nat.mul_le_mul_left k (Nat.sub_le k 1))
    have e : k*M+k*(k-1)*B ≤ 2*(k*k*B) := by
      rw [← Nat.mul_assoc] at c₁
      omega
    have prod : (k*k)*M^2 ≤ (k*k)*(8*(D+1)*B) := by
      calc
        _ = (k*M)^2 := by ring
        _ ≤ _ := h
        _ ≤ 4*(D+1)*(2*(k*k*B)) := Nat.mul_le_mul_left _ e
        _ = _ := by ring
    have c := Nat.le_of_mul_le_mul_left prod (Nat.mul_pos hk hk)
    calc
      M^2 ≤ 8*(D+1)*B := c
      _ ≤ 8*(2*D)*B := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 8 (by omega))
      _ = _ := by ring

/-- The representative-count and overlap inputs from the arithmetic
argument are hypotheses; the geometry and all subsequent counting
are derived here. -/
theorem circle_distance_alternative (a pins : Finset ℂ) (labels : Finset ℝ)
    (N D B : ℕ) (ha : ∀ u ∈ a, unitCircle u) (hp : ∀ p ∈ pins, p ≠ 0)
    (ha' : 0 < a.card) (hp' : 0 < pins.card) (hD : 0 < D)
    (hN : N ≤ 1 + 2*pins.card*a.card) (hL : labels.card ≤ D+1)
    (inside : ∀ p ∈ pins, a.image (squaredDistance p) ⊆ labels)
    (overlap : ∀ p ∈ pins, ∀ q ∈ pins, p ≠ q →
      (a.image (squaredDistance p) ∩ a.image (squaredDistance q)).card ≤ B) :
    N ≤ 33*D ∨ a.card^2 ≤ 16*B*D := by
  apply numeric_alternative hD hp' ha' hN
  exact (circle_incidence_bound a pins labels B ha hp inside overlap).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hL))

def allLabels (P : Finset ℂ) : Finset ℝ :=
  (P.product P).image fun pair => squaredDistance pair.1 pair.2

def distanceCount (P : Finset ℂ) : ℕ := ((allLabels P).erase 0).card

private lemma actual_labels_card (P : Finset ℂ) :
    (allLabels P).card ≤ distanceCount P + 1 := by
  unfold distanceCount
  by_cases hz : 0 ∈ allLabels P
  · have h := Finset.card_erase_add_one hz
    omega
  · simp [Finset.erase_eq_of_not_mem hz]

private lemma actual_labels_contain {a pins P : Finset ℂ}
    (ha : a ⊆ P) (hp : pins ⊆ P) (p : ℂ) (h : p ∈ pins) :
    a.image (squaredDistance p) ⊆ allLabels P := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  exact Finset.mem_image.mpr ⟨(p,u), Finset.mem_product.mpr ⟨hp h, ha hu⟩, rfl⟩

/-- An unconditional geometric consequence, using the actual distance
count of P. If there are few distances, two different pins must
share more than B squared-distance labels to the same circle set. -/
theorem forced_common_distances (P a pins : Finset ℂ) (B : ℕ)
    (haP : a ⊆ P) (hpP : pins ⊆ P)
    (ha : ∀ u ∈ a, unitCircle u) (hp : ∀ p ∈ pins, p ≠ 0)
    (ha' : 0 < a.card) (hp' : 0 < pins.card) (hD : 0 < distanceCount P)
    (manyPins : P.card ≤ 1+2*pins.card*a.card)
    (fewDistances : 33 * distanceCount P < P.card)
    (manyAnchors : 16 * B * distanceCount P < a.card^2) :
    ∃ p ∈ pins, ∃ q ∈ pins, p ≠ q ∧ B <
      (a.image (squaredDistance p) ∩ a.image (squaredDistance q)).card := by
  by_contra! none
  have h := circle_distance_alternative a pins (allLabels P) P.card (distanceCount P) B
    ha hp ha' hp' hD manyPins (actual_labels_card P)
    (actual_labels_contain haP hpP) none
  omega

/-- A finite maximal family of mutually unrelated pins. Only symmetry
and reflexivity on the given points are needed. -/
private theorem select_pins {α : Type*} (R : α → α → Prop)
    (refl : ∀ x, R x x) (symm : ∀ {x y}, R x y → R y x) (s : Finset α) :
    ∃ t ⊆ s, (∀ x ∈ t, ∀ y ∈ t, x ≠ y → ¬ R x y) ∧
      ∀ x ∈ s, ∃ y ∈ t, R y x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨t, hts, sep, cover⟩ := ih
    by_cases h : ∃ y ∈ t, R y x
    · refine ⟨t, hts.trans (Finset.subset_insert _ _), sep, ?_⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact h
      · exact cover u hu
    · refine ⟨insert x t, Finset.insert_subset_insert _ hts, ?_, ?_⟩
      · intro u hu v hv huv
        by_cases ux : u=x
        · subst u
          have vt := (Finset.mem_insert.mp hv).resolve_left (Ne.symm huv)
          exact fun e => h ⟨v, vt, symm e⟩
        · have ut := (Finset.mem_insert.mp hu).resolve_left ux
          by_cases vx : v=x
          · subst v
            exact fun e => h ⟨u,ut,e⟩
          · exact sep u ut v ((Finset.mem_insert.mp hv).resolve_left vx) huv
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact ⟨u, by simp, refl u⟩
        · obtain ⟨y, hy, hR⟩ := cover u hu
          exact ⟨y, Finset.mem_insert_of_mem hy, hR⟩

/-- Multipliers are complex numbers of modulus one. Closure under
conjugation supplies the inverse without any division at zero. -/
structure AngleGroup where
  angles : Set ℂ
  one_mem : 1 ∈ angles
  mul_mem : ∀ {u v}, u ∈ angles → v ∈ angles → u*v ∈ angles
  conj_mem : ∀ {u}, u ∈ angles → conj u ∈ angles
  unit_mem : ∀ {u}, u ∈ angles → unitCircle u

def turn (G : AngleGroup) (p q : ℂ) : Prop := ∃ z ∈ G.angles, q = p*z
def related (G : AngleGroup) (p q : ℂ) : Prop := turn G p q ∨ turn G (conj p) q

private theorem related_symm {G : AngleGroup} {p q : ℂ} :
    related G p q → related G q p := by
  rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
  · exact Or.inl ⟨conj z, G.conj_mem hz, by rw [mul_assoc, unit_mul_conj (G.unit_mem hz), mul_one]⟩
  · exact Or.inr ⟨z, hz, by
      simp [map_mul, mul_assoc, mul_comm (conj z) z, unit_mul_conj (G.unit_mem hz)]⟩

/-- Each of the four cross-variable cancellations in the unit equation for (84)
puts the two pins in related orbits. -/
theorem related_of_cross_cancellation (G : AngleGroup) {p q u v : ℂ}
    (hu : u ∈ G.angles) (hv : v ∈ G.angles)
    (h : conj p*u = conj q*v ∨ conj p*u = q*conj v ∨
         p*conj u = conj q*v ∨ p*conj u = q*conj v) : related G p q := by
  have hv1 := unit_mul_conj (G.unit_mem hv)
  have direct (e : p*conj u = q*conj v) : turn G p q := by
    refine ⟨conj u*v, G.mul_mem (G.conj_mem hu) hv, ?_⟩
    linear_combination -v*e - q*hv1
  have reflected (e : conj p*u = q*conj v) : turn G (conj p) q := by
    refine ⟨u*v, G.mul_mem hu hv, ?_⟩
    linear_combination -v*e - q*hv1
  rcases h with h|h|h|h
  · exact Or.inl (direct (by simpa using congrArg (fun z : ℂ => conj z) h))
  · exact Or.inr (reflected h)
  · exact Or.inr (reflected (by simpa using congrArg (fun z : ℂ => conj z) h))
  · exact Or.inl (direct h)

/-- The normalized monomials for a homogeneous collision determine (u,v)
up to simultaneous negation; hence there are at most two preimages. -/
theorem homogeneous_fiber_sign {u v x y : ℂ} (hu : u ≠ 0)
    (hs : u^2 = x^2) (hp : u*v = x*y) :
    (x = u ∧ y = v) ∨ (x = -u ∧ y = -v) := by
  have h : (x-u)*(x+u) = 0 := by linear_combination -hs
  rcases mul_eq_zero.mp h with h|h
  · have he := sub_eq_zero.mp h
    subst x
    exact Or.inl ⟨rfl, (mul_left_cancel₀ hu hp).symm⟩
  · have he : x = -u := by linear_combination h
    subst x
    have eqn : u*(y+v) = 0 := by linear_combination hp
    exact Or.inr ⟨rfl, eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp eqn).resolve_left hu)⟩

#print axioms related_of_cross_cancellation
#print axioms homogeneous_fiber_sign
local instance turnDecidable (G : AngleGroup) (p : ℂ) : DecidablePred (turn G p) :=
  fun _ => Classical.propDecidable _

/-- If each orbit has at most M points, two orbits suffice for the
neighbors of a pin under rotations and reflections. -/
theorem orbit_representatives (G : AngleGroup) (P : Finset ℂ) (M : ℕ)
    (bound : ∀ p : ℂ, p ≠ 0 → (P.filter (turn G p)).card ≤ M) :
    ∃ pins ⊆ P.erase 0,
      (∀ p ∈ pins, ∀ q ∈ pins, p ≠ q → ¬ related G p q) ∧
      P.card ≤ 1 + 2*pins.card*M := by
  classical
  obtain ⟨pins, sub, sep, cov⟩ := select_pins (related G)
    (fun p => Or.inl ⟨1,G.one_mem, (mul_one p).symm⟩) related_symm (P.erase 0)
  refine ⟨pins, sub, sep, ?_⟩
  let neighbors := fun p : ℂ => P.filter (turn G p) ∪ P.filter (turn G (conj p))
  have cover : P.erase 0 ⊆ pins.biUnion neighbors := by
    intro x hx
    obtain ⟨p, hp, h⟩ := cov x hx
    apply Finset.mem_biUnion.mpr
    refine ⟨p, hp, Finset.mem_union.mpr ?_⟩
    exact h.imp (fun e => Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hx,e⟩)
      (fun e => Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hx,e⟩)
  have upper : (P.erase 0).card ≤ pins.card * (2*M) := by
    apply (Finset.card_le_card cover).trans
    apply Finset.card_biUnion_le_card_mul
    intro p hp
    have hn := Finset.ne_of_mem_erase (sub hp)
    exact (Finset.card_union_le ..).trans (by
      have a := bound p hn
      have b := bound (conj p) (by simpa using hn)
      omega)
  have one : P.card ≤ (P.erase 0).card + 1 := by
    by_cases h : 0 ∈ P
    · exact (Finset.card_erase_add_one h).ge
    · simp [Finset.erase_eq_of_not_mem h]
  calc
    _ ≤ (P.erase 0).card + 1 := one
    _ ≤ pins.card*(2*M)+1 := Nat.add_le_add_right upper 1
    _ = _ := by ring

/-- Normalized form of (84), given the arithmetic overlap estimate.
The finite pin family and its size bound are now constructed internally. -/
theorem orbit_distance_alternative (G : AngleGroup) (P a : Finset ℂ) (B : ℕ)
    (haP : a ⊆ P) (ha : ∀ u ∈ a, u ∈ G.angles) (ha' : 0 < a.card)
    (hD : 0 < distanceCount P)
    (largest : ∀ p : ℂ, p ≠ 0 → (P.filter (turn G p)).card ≤ a.card)
    (arith : ∀ p ∈ P.erase 0, ∀ q ∈ P.erase 0, ¬ related G p q →
      (a.image (squaredDistance p) ∩ a.image (squaredDistance q)).card ≤ B) :
    P.card ≤ 33 * distanceCount P ∨ a.card^2 ≤ 16 * B * distanceCount P := by
  obtain ⟨pins, sub, sep, cover⟩ := orbit_representatives G P a.card largest
  by_cases hk : 0 < pins.card
  · apply circle_distance_alternative a pins (allLabels P) P.card (distanceCount P) B
      (fun u h => G.unit_mem (ha u h)) (fun _ h => Finset.ne_of_mem_erase (sub h))
      ha' hk hD cover (actual_labels_card P)
      (actual_labels_contain haP (fun _ h => Finset.mem_of_mem_erase (sub h)))
    exact fun p hp q hq h => arith p (sub hp) q (sub hq) (sep p hp q hq h)
  · have h : pins.card = 0 := by omega
    simp [h] at cover
    left
    omega

/-- The distinct unit-circle ratios from (85), including the identity.
Their count is at most twice the positive chord count plus one. -/
theorem quotient_chord_bound (A : Finset ℂ) (hA : ∀ u ∈ A, unitCircle u) :
    ((A ×ˢ A).image (fun p => p.1 * conj p.2)).card ≤ 2 * distanceCount A + 1 := by
  classical
  let R := (A ×ˢ A).image (fun p => p.1 * conj p.2)
  have unitR : ∀ u ∈ R, unitCircle u := by
    intro u hu
    obtain ⟨⟨x,y⟩,h,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
    simp [unitCircle, Complex.normSq_mul, show Complex.normSq x = 1 from hA x hx,
      show Complex.normSq y = 1 from hA y hy]
  have sub : ((R.erase 1).image (squaredDistance 1)) ⊆ (allLabels A).erase 0 := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hne,hur⟩ := Finset.mem_erase.mp hu
    obtain ⟨⟨x,y⟩,h,rfl⟩ := Finset.mem_image.mp hur
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
    apply Finset.mem_erase.mpr
    constructor
    · simpa [squaredDistance, sub_eq_zero] using hne
    · have e : x * conj y - 1 = (x-y)*conj y := by
        rw [sub_mul, unit_mul_conj (hA y hy)]
      have d : squaredDistance 1 (x*conj y) = squaredDistance y x := by
        simp [squaredDistance,e,Complex.normSq_mul,show Complex.normSq y = 1 from hA y hy]
      rw [d]
      exact actual_labels_contain (a := A) (pins := A) (by rfl) (by rfl) y hy
        (Finset.mem_image_of_mem _ hx)
  have half := half_as_many_pinned_labels (R.erase 1)
    (fun u hu => unitR u (Finset.mem_of_mem_erase hu)) (p := 1) one_ne_zero
  have small := Finset.card_le_card sub
  change _ ≤ distanceCount A at small
  change R.card ≤ _
  have del := Finset.card_erase_add_one (s := R) (a := 1)
  by_cases one : 1 ∈ R
  · have := del one; omega
  · rw [Finset.erase_eq_of_not_mem one] at half small
    omega

#print axioms quotient_chord_bound
#print axioms orbit_distance_alternative
#print axioms orbit_representatives
#print axioms forced_common_distances
#print axioms circle_distance_alternative
#print axioms collision_equation

end
end CircleDistanceBounds



