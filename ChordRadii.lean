import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

namespace ChordRadii

def radii (a : ℕ) (T : Finset ℕ) := T.image (fun t => a^2+t^2)

/-- The divisor estimate in (48). Each chord may use its own set of heights. -/
theorem common_radii (a b : ℕ) (h : b < a) (T U : Finset ℕ) :
    ((radii a T) ∩ (radii b U)).card ≤ (a^2-b^2).divisors.card := by
  classical
  let S := radii a T ∩ radii b U
  have reps (n : ℕ) (hn : n ∈ S) :
      ∃ t s : ℕ, a^2+t^2 = n ∧ b^2+s^2 = n := by
    obtain ⟨ht,hs⟩ := Finset.mem_inter.mp hn
    obtain ⟨t,_,ht⟩ := Finset.mem_image.mp ht
    obtain ⟨s,_,hs⟩ := Finset.mem_image.mp hs
    exact ⟨t,s,ht,hs⟩
  choose t s ht hs using reps
  have facts (n : S) : t n n.2 < s n n.2 ∧
      (s n n.2-t n n.2)*(s n n.2+t n n.2) = a^2-b^2 := by
    have e := ht n n.2
    have f := hs n n.2
    have ab : b^2 < a^2 := Nat.pow_lt_pow_left h (by decide)
    have ts : t n n.2 < s n n.2 := by
      by_contra! bad
      have := Nat.pow_le_pow_left bad 2
      omega
    refine ⟨ts, ?_⟩
    zify [ts.le, ab.le] at e f ⊢
    nlinarith
  let delta (n : S) := s n n.2-t n n.2
  have mem (n : S) : delta n ∈ (a^2-b^2).divisors := by
    apply Nat.mem_divisors.mpr
    exact ⟨⟨_, (facts n).2.symm⟩, Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left h (by decide))⟩
  have inj : Function.Injective delta := by
    intro n m eq
    have hn := facts n
    have hm := facts m
    change s n n.2 - t n n.2 = s m m.2 - t m m.2 at eq
    rw [eq, ← hm.2] at hn
    have addEq := Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hm.1) hn.2
    have equalT : t n n.2 = t m m.2 := by omega
    apply Subtype.ext
    rw [← ht n n.2, ← ht m m.2, equalT]
  exact (Fintype.card_le_of_injective (fun n : S => (⟨delta n, mem n⟩ : (a^2-b^2).divisors))
    (fun _ _ e => inj (congrArg Subtype.val e))) |> (by simpa [S] using ·)

/-- Numerical input for the dyadic primitive-direction sieve in (71).
The finite sum starts at denominator 2. -/
theorem reciprocal_square_sieve (n : ℕ) :
    (∑ i ∈ Finset.range n, (1 : ℝ)/((i : ℝ)+2)^2) ≤ 25/36 := by
  have tail (m : ℕ) : (∑ i ∈ Finset.range (m+2), (1 : ℝ)/((i : ℝ)+2)^2)
      ≤ 25/36 - 1/((m : ℝ)+3) := by
    induction m with
    | zero => norm_num [Finset.sum_range_succ]
    | succ m ih =>
      rw [show m+1+2 = (m+2)+1 by omega, Finset.sum_range_succ]
      push_cast
      have step : (1 : ℝ)/((m : ℝ)+2+2)^2 ≤
          1/((m : ℝ)+3) - 1/((m : ℝ)+1+3) := by
        have h : (0 : ℝ) < (m : ℝ)+3 := by positivity
        have j : (0 : ℝ) < (m : ℝ)+4 := by positivity
        have e : (1 : ℝ)/((m : ℝ)+3) - 1/((m : ℝ)+4) =
            1/(((m : ℝ)+3)*((m : ℝ)+4)) := by field_simp; ring
        rw [show (m : ℝ)+1+3 = m+4 by ring, show (m : ℝ)+2+2 = m+4 by ring, e]
        apply one_div_le_one_div_of_le (mul_pos h j)
        nlinarith
      linarith
  rcases n with _|n
  · norm_num
  rcases n with _|m
  · norm_num [Finset.sum_range_succ]
  exact (tail m).trans (sub_le_self _ (by positivity))

#print axioms reciprocal_square_sieve
def positiveBox (n : ℕ) := Finset.Icc 1 n ×ˢ Finset.Icc 1 n

/-- Count nonprimitive positive vectors by covering them with dilated boxes. -/
theorem nonprimitive_count (n : ℕ) :
    ((positiveBox n).filter (fun p => ¬ Nat.Coprime p.1 p.2)).card ≤
      ∑ i ∈ Finset.range n, (n/(i+2))^2 := by
  classical
  let box (i : ℕ) := (positiveBox (n/(i+2))).image
    (fun p => ((i+2)*p.1,(i+2)*p.2))
  have sub : ((positiveBox n).filter (fun p => ¬ Nat.Coprime p.1 p.2)) ⊆
      (Finset.range n).biUnion box := by
    intro p hp
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hp
    obtain ⟨⟨ha,ha'⟩,hb,hb'⟩ : (1 ≤ p.1 ∧ p.1 ≤ n) ∧ 1 ≤ p.2 ∧ p.2 ≤ n := by
      simpa [positiveBox] using hm
    let g := Nat.gcd p.1 p.2
    have ga : g ∣ p.1 := Nat.gcd_dvd_left ..
    have gb : g ∣ p.2 := Nat.gcd_dvd_right ..
    have gp : 0 < g := Nat.gcd_pos_of_pos_left _ ha
    have gt : 2 ≤ g := by change g ≠ 1 at hn; omega
    have gn := (Nat.le_of_dvd ha ga).trans ha'
    refine Finset.mem_biUnion.mpr ⟨g-2, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp [box]
    rw [show g-2+2 = g by omega]
    apply Finset.mem_image.mpr
    refine ⟨(p.1/g,p.2/g), ?_, Prod.ext (Nat.mul_div_cancel' ga) (Nat.mul_div_cancel' gb)⟩
    simp only [positiveBox, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨Nat.div_pos (Nat.le_of_dvd ha ga) gp, Nat.div_le_div_right ha'⟩,
      Nat.div_pos (Nat.le_of_dvd hb gb) gp, Nat.div_le_div_right hb'⟩
  apply (Finset.card_le_card sub).trans
  apply (Finset.card_biUnion_le).trans
  apply Finset.sum_le_sum
  intro i _
  simpa [positiveBox,sq] using (Finset.card_image_le (s := positiveBox (n/(i+2)))
    (f := fun p => ((i+2)*p.1,(i+2)*p.2)))

/-- Uniform lower bound for primitive positive vectors in the dyadic
shell Q < max(x,y) ≤ 2Q. -/
theorem primitive_shell_count (Q : ℕ) :
    let shell := (positiveBox (2*Q)).filter
      (fun p => Nat.Coprime p.1 p.2 ∧ Q < max p.1 p.2)
    2*Q^2 ≤ 9*shell.card := by
  classical
  intro shell
  let n := 2*Q
  let bad := (positiveBox n).filter (fun p => ¬ Nat.Coprime p.1 p.2)
  have cover : positiveBox n ⊆ (shell ∪ bad) ∪ positiveBox Q := by
    intro p hp
    by_cases h : Nat.Coprime p.1 p.2
    · by_cases k : Q < max p.1 p.2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,h,k⟩))
      · apply Finset.mem_union_right
        have hm := Finset.mem_product.mp hp
        have le := max_le_iff.mp (le_of_not_gt k)
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm.1).1,le.1⟩,
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm.2).1,le.2⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,h⟩))
  have mass := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  have unionBound := Finset.card_union_le shell bad
  simp [positiveBox] at mass
  have badBound : (bad.card : ℝ) ≤ (n : ℝ)^2*(25/36) := by
    have h := nonprimitive_count n
    calc
      _ ≤ ∑ i ∈ Finset.range n, ((n/(i+2) : ℕ) : ℝ)^2 := by exact_mod_cast h
      _ ≤ ∑ i ∈ Finset.range n, (n : ℝ)^2*(1/((i : ℝ)+2)^2) := by
        apply Finset.sum_le_sum
        intro i _
        have hd : (0 : ℝ) < (i : ℝ)+2 := by positivity
        have m := Nat.div_mul_le_self n (i+2)
        have mr : ((n/(i+2) : ℕ) : ℝ)*((i : ℝ)+2) ≤ n := by exact_mod_cast m
        have v := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hd).mpr mr) 2
        simpa [div_pow,div_eq_mul_inv,mul_pow,inv_pow] using v
      _ = _ := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_square_sieve n) (sq_nonneg _)
  have total : n*n ≤ shell.card+bad.card+Q*Q := by omega
  have realTotal : (n : ℝ)*n ≤ shell.card+(bad.card : ℝ)+Q*Q := by exact_mod_cast total
  dsimp [n] at badBound realTotal
  push_cast at badBound realTotal
  exact_mod_cast (show (2 : ℝ)*(Q : ℝ)^2 ≤ 9*shell.card by linarith)

#print axioms primitive_shell_count
end ChordRadii





