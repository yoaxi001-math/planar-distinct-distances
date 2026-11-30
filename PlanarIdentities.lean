import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace PlanarIdentities

abbrev Point := ℝ × ℝ

def sqDist (a b : Point) : ℝ := (a.1-b.1)^2 + (a.2-b.2)^2

noncomputable def inversion (u : Point) : Point :=
  (u.1 / (u.1^2 + u.2^2), u.2 / (u.1^2 + u.2^2))

private theorem denominator {u : Point} (hu : u ≠ (0,0)) : u.1^2 + u.2^2 ≠ 0 := by
  intro h
  apply hu
  apply Prod.ext <;> simp only <;> nlinarith [sq_nonneg u.1, sq_nonneg u.2]

/-- Inversion ratio, manuscript (54), in the entire punctured plane. -/
theorem inversion_ratio {u v : Point} (hu : u ≠ (0,0)) (hv : v ≠ (0,0)) :
    sqDist (inversion u) (inversion v) / sqDist (inversion u) (0,0) =
    sqDist u v / sqDist v (0,0) := by
  have U := denominator hu
  have V := denominator hv
  have rad : sqDist (inversion u) (0,0) = 1 / (u.1^2 + u.2^2) := by
    simp [sqDist, inversion]
    field_simp [U]
    ring
  rw [rad]
  simp only [sqDist, inversion, sub_zero]
  field_simp [U,V]
  ring

/-- Alternating squared distances cancel arbitrary row and column offsets. -/
theorem four_point (x y a b : Point) (r s t u : ℝ) :
    (sqDist x a-r-t) - (sqDist x b-r-u) -
    (sqDist y a-s-t) + (sqDist y b-s-u) =
    2*((x.1-y.1)*(b.1-a.1)+(x.2-y.2)*(b.2-a.2)) := by
  unfold sqDist
  ring

theorem projection_collision (x y a b : Point) :
    sqDist x a - sqDist x b = sqDist y a - sqDist y b ↔
    (x.1-y.1)*(b.1-a.1)+(x.2-y.2)*(b.2-a.2) = 0 := by
  unfold sqDist
  constructor <;> intro h <;> linarith

def quadratic (a b c x y : ℝ) := a*x^2+2*b*x*y+c*y^2

/-- Manuscript (24). The two component equations express
2d x = dg u + w JGu with J(s,t) = (-t,s). -/
theorem orthogonal_parameter (a b c x y u v d g w : ℝ)
    (hx : 2*d*x = d*g*u-w*(b*u+c*v))
    (hy : 2*d*y = d*g*v+w*(a*u+b*v)) :
    4*d^2*quadratic a b c x y =
    quadratic a b c u v*(d^2*g^2+(a*c-b^2)*w^2) := by
  calc
    _ = quadratic a b c (2*d*x) (2*d*y) := by unfold quadratic; ring
    _ = _ := by rw [hx,hy]; unfold quadratic; ring

theorem horizontal_gap {a b c e d ρ : ℝ}
    (hr : 0 < ρ) (ha : ρ ≤ a) (hc : ρ ≤ c)
    (hb : b^2 ≤ d^2) (he : e^2 ≤ d^2)
    (h : a^2+b^2 = c^2+e^2) : |a-c| ≤ d^2/(2*ρ) := by
  apply (le_div_iff₀ (by positivity)).2
  by_cases hsign : c ≤ a
  · rw [abs_of_nonneg (sub_nonneg.mpr hsign)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hsign) (show 0 ≤ a+c-2*ρ by linarith), sq_nonneg b]
  · rw [abs_of_nonpos (by linarith : a-c ≤ 0)]
    nlinarith [mul_nonneg (show 0 ≤ c-a by linarith) (show 0 ≤ a+c-2*ρ by linarith), sq_nonneg e]



abbrev Quad := (Point × Point) × (Point × Point)

def gap (p : Point × Point) : ℝ := p.1.1 - p.2.1

def flip (q : Quad) : Quad := (q.1, q.2.swap)

/-- Equation (53), expressed on the selected planar points. Injectivity of
horizontal projection identifies the right-hand count with the count on A. -/
theorem approximate_energy (P : Finset Point) (d ρ : ℝ) (hr : 0 < ρ)
    (width : ∀ x ∈ P, ∀ y ∈ P, (x.2-y.2)^2 ≤ d^2) :
    let pairs := P ×ˢ P
    let Q := pairs ×ˢ pairs
    (Q.filter (fun q => ρ ≤ |gap q.1| ∧ ρ ≤ |gap q.2| ∧
      sqDist q.1.1 q.1.2 = sqDist q.2.1 q.2.2)).card ≤
    2 * (Q.filter (fun q => |gap q.1-gap q.2| ≤ d^2/(2*ρ))).card := by
  classical
  intro pairs Q
  let T := Q.filter (fun q => |gap q.1-gap q.2| ≤ d^2/(2*ρ))
  have bound : (Q.filter (fun q => ρ ≤ |gap q.1| ∧ ρ ≤ |gap q.2| ∧
      sqDist q.1.1 q.1.2 = sqDist q.2.1 q.2.2)) ⊆ T ∪ T.image flip := by
    intro q h
    obtain ⟨hq, h1,h2,h3⟩ := Finset.mem_filter.mp h
    obtain ⟨⟨hx,hy⟩,hz,hw⟩ : (q.1.1 ∈ P ∧ q.1.2 ∈ P) ∧ q.2.1 ∈ P ∧ q.2.2 ∈ P := by
      simpa [Q,pairs] using hq
    have H := horizontal_gap hr h1 h2 (width _ hx _ hy) (width _ hz _ hw)
      (by simpa [gap,sqDist,sq_abs] using h3)
    have cases' : |gap q.1-gap q.2| ≤ d^2/(2*ρ) ∨ |gap q.1+gap q.2| ≤ d^2/(2*ρ) := by
      rcases le_total 0 (gap q.1) with h|h <;> rcases le_total 0 (gap q.2) with k|k
      · left; simpa [abs_of_nonneg h, abs_of_nonneg k] using H
      · right; simpa [abs_of_nonneg h, abs_of_nonpos k] using H
      · right; rw [abs_of_nonpos h,abs_of_nonneg k, sub_eq_add_neg, ← neg_add, abs_neg] at H; exact H
      · left; rw [abs_of_nonpos h,abs_of_nonpos k, neg_sub_neg, abs_sub_comm] at H; exact H
    apply Finset.mem_union.mpr
    rcases cases' with h|h
    · exact Or.inl (Finset.mem_filter.mpr ⟨hq,h⟩)
    · right
      apply Finset.mem_image.mpr
      refine ⟨flip q, Finset.mem_filter.mpr ⟨?_,?_⟩, rfl⟩
      · simpa [Q,pairs,flip] using And.intro (And.intro hx hy) (And.intro hw hz)
      · change |gap q.1 - (q.2.2.1-q.2.1.1)| ≤ _
        simpa [gap, sub_sub_eq_add_sub, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h
  calc
    _ ≤ (T ∪ T.image flip).card := Finset.card_le_card bound
    _ ≤ T.card + (T.image flip).card := Finset.card_union_le ..
    _ ≤ 2 * T.card := by have := Finset.card_image_le (s := T) (f := flip); omega

/-- Equation (53) with the manuscript's projected-coordinate count.
A height function recovers the chosen representative over each coordinate. -/
theorem projected_energy (A : Finset ℝ) (height : ℝ → ℝ) (d ρ : ℝ) (hr : 0 < ρ)
    (width : ∀ x ∈ A, ∀ y ∈ A, (height x-height y)^2 ≤ d^2) :
    let points := A.image (fun x => (x,height x))
    let pairs := points ×ˢ points
    ((pairs ×ˢ pairs).filter (fun q => ρ ≤ |gap q.1| ∧ ρ ≤ |gap q.2| ∧
      sqDist q.1.1 q.1.2 = sqDist q.2.1 q.2.2)).card ≤
    2 * (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q =>
      |(q.1.1-q.1.2)-(q.2.1-q.2.2)| ≤ d^2/(2*ρ))).card := by
  classical
  intro points pairs
  have get {x : Point} (hx : x ∈ points) : x.1 ∈ A ∧ x.2 = height x.1 := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨ha,rfl⟩
  apply (approximate_energy points d ρ hr (fun x hx y hy => by
    rw [(get hx).2,(get hy).2]; exact width _ (get hx).1 _ (get hy).1)).trans
  apply Nat.mul_le_mul_left
  let project (q : Quad) := ((q.1.1.1,q.1.2.1),(q.2.1.1,q.2.2.1))
  apply Finset.card_le_card_of_injOn project
  · intro q hq
    obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hq
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ : (q.1.1 ∈ points ∧ q.1.2 ∈ points) ∧ q.2.1 ∈ points ∧ q.2.2 ∈ points := by simpa using hm
    exact Finset.mem_filter.mpr ⟨by simpa [project] using And.intro (And.intro (get h1).1 (get h2).1) (And.intro (get h3).1 (get h4).1),hd⟩
  · let lift (q : (ℝ × ℝ) × (ℝ × ℝ)) : Quad :=
      (((q.1.1,height q.1.1),(q.1.2,height q.1.2)),((q.2.1,height q.2.1),(q.2.2,height q.2.2)))
    have inv (q : Quad) (hq : q ∈ pairs ×ˢ pairs) : lift (project q) = q := by
      obtain ⟨⟨h1,h2⟩,h3,h4⟩ : (q.1.1 ∈ points ∧ q.1.2 ∈ points) ∧ q.2.1 ∈ points ∧ q.2.2 ∈ points := by simpa [pairs] using hq
      simp [lift,project, ← (get h1).2, ← (get h2).2, ← (get h3).2, ← (get h4).2]
    intro x hx y hy e
    exact (inv x (Finset.mem_filter.mp hx).1).symm.trans ((congrArg lift e).trans (inv y (Finset.mem_filter.mp hy).1))
/-- Collision energy as a diagonal term plus the ordered perpendicular
segment count. This is the ungrouped exact identity underlying (71). -/
theorem projection_energy (P : Finset Point) :
    let label (p : Point × Point) (x : Point) := sqDist x p.1 - sqDist x p.2
    (∑ p ∈ P.offDiag, ∑ z ∈ P.image (label p),
      (P.filter (fun x => label p x = z)).card^2) =
    P.card^2 * (P.card-1) + ∑ p ∈ P.offDiag, (P.offDiag.filter (fun t =>
      (t.1.1-t.2.1)*(p.2.1-p.1.1)+(t.1.2-t.2.2)*(p.2.2-p.1.2) = 0)).card := by
  classical
  intro label
  have single (p : Point × Point) :
      (∑ z ∈ P.image (label p), (P.filter (fun x => label p x = z)).card^2) =
      P.card + (P.offDiag.filter (fun t => label p t.1 = label p t.2)).card := by
    let C := (P ×ˢ P).filter (fun t => label p t.1 = label p t.2)
    have fiber (z : ℝ) : C.filter (fun t => label p t.1 = z) =
        (P.filter (fun x => label p x = z)) ×ˢ (P.filter (fun x => label p x = z)) := by
      ext t
      simp only [C, Finset.mem_product, Finset.mem_filter]
      aesop
    have energy := Finset.card_eq_sum_card_fiberwise (s := C) (t := P.image (label p))
      (f := fun t => label p t.1) (fun t ht => Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1)
    simp_rw [fiber,Finset.card_product, ← sq] at energy
    rw [← energy]
    have split : C = P.diag ∪ (P.offDiag.filter (fun t => label p t.1 = label p t.2)) := by
      ext t
      simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_diag, Finset.mem_offDiag]
      by_cases h : t.1 = t.2 <;> simp_all
    rw [split, Finset.card_union_of_disjoint ((Finset.disjoint_diag_offDiag P).mono_right (Finset.filter_subset _ _)), Finset.diag_card]
  simp_rw [single, Finset.sum_add_distrib]
  simp only [Finset.sum_const, smul_eq_mul, Finset.offDiag_card]
  have h : (P.card*P.card-P.card)*P.card = P.card^2*(P.card-1) := by
    rw [Nat.mul_sub_one, Nat.sub_mul, sq]
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  ext t
  simp only [Finset.mem_filter, label, projection_collision]

#print axioms projection_energy
end PlanarIdentities




