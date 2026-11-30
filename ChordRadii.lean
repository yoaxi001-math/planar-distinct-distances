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

end ChordRadii
