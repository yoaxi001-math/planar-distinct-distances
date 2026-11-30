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
end ChordRadii



