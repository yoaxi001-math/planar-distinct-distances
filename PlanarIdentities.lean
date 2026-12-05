import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
/-- Unoriented slope, with none for the vertical direction. -/
noncomputable def slope (x y : ℝ) : Option ℝ := if x = 0 then none else some (y/x)

noncomputable def perpendicularSlope : Option ℝ → Option ℝ
  | none => some 0
  | some m => if m = 0 then none else some (-1/m)

theorem perpendicular_slope_iff (a b x y : ℝ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    slope x y = perpendicularSlope (slope a b) ↔ x*a+y*b = 0 := by
  by_cases ha : a = 0
  · subst a
    simp only [ne_eq, not_true_eq_false, false_or] at hab
    by_cases hx : x = 0
    · subst x
      simp_all [slope, perpendicularSlope]
    · simp [slope, perpendicularSlope, hx, hab]
  · by_cases hb : b = 0
    · subst b
      by_cases hx : x = 0 <;> simp [slope, perpendicularSlope, ha, hx]
    · by_cases hx : x = 0
      · subst x
        simp_all [slope, perpendicularSlope]
      · simp [slope, perpendicularSlope, ha, hb, hx]
        constructor <;> intro h
        · field_simp [ha,hb,hx] at h
          nlinarith
        · field_simp [ha,hb,hx]
          nlinarith

noncomputable def segmentSlope (p : Point × Point) :=
  slope (p.2.1-p.1.1) (p.2.2-p.1.2)

noncomputable def directionCount (P : Finset Point) (d : Option ℝ) :=
  (P.offDiag.filter (fun p => segmentSlope p = d)).card

private theorem displacement_nonzero {P : Finset Point} {p : Point × Point}
    (hp : p ∈ P.offDiag) : p.2.1-p.1.1 ≠ 0 ∨ p.2.2-p.1.2 ≠ 0 := by
  by_contra! h
  exact (Finset.mem_offDiag.mp hp).2.2
    (Prod.ext (sub_eq_zero.mp h.1).symm (sub_eq_zero.mp h.2).symm)

/-- The exact direction-grouped identity of manuscript (71). -/
theorem projection_energy_by_direction (P : Finset Point) :
    let label (p : Point × Point) (x : Point) := sqDist x p.1 - sqDist x p.2
    (∑ p ∈ P.offDiag, ∑ z ∈ P.image (label p),
      (P.filter (fun x => label p x = z)).card^2) =
    P.card^2*(P.card-1) + ∑ d ∈ P.offDiag.image segmentSlope,
      directionCount P d * directionCount P (perpendicularSlope d) := by
  classical
  intro label
  rw [projection_energy]
  congr 1
  have fiber (p) (hp : p ∈ P.offDiag) :
      (P.offDiag.filter (fun t => (t.1.1-t.2.1)*(p.2.1-p.1.1)+
        (t.1.2-t.2.2)*(p.2.2-p.1.2) = 0)).card =
        directionCount P (perpendicularSlope (segmentSlope p)) := by
    unfold directionCount
    congr 1
    apply Finset.filter_congr
    intro t ht
    rw [segmentSlope, segmentSlope, perpendicular_slope_iff _ _ _ _
      (displacement_nonzero hp) (displacement_nonzero ht)]
    constructor <;> intro h <;> linarith
  rw [Finset.sum_congr rfl fiber]
  symm
  simpa only [directionCount, Finset.sum_const, smul_eq_mul] using
    Finset.sum_fiberwise_of_maps_to' (fun p hp => Finset.mem_image_of_mem segmentSlope hp)
      (fun d => directionCount P (perpendicularSlope d))

#print axioms projection_energy_by_direction
def quarterTurn (c : ℝ) (p : Point) : Point := (c-p.2,p.1)

private theorem quarterTurn_slope (c : ℝ) (p : Point × Point) (h : p.1 ≠ p.2) :
    segmentSlope (quarterTurn c p.1,quarterTurn c p.2) =
    perpendicularSlope (segmentSlope p) := by
  have nz : p.2.1-p.1.1 ≠ 0 ∨ p.2.2-p.1.2 ≠ 0 := by
    by_contra! e
    exact h (Prod.ext (sub_eq_zero.mp e.1).symm (sub_eq_zero.mp e.2).symm)
  unfold segmentSlope
  apply (perpendicular_slope_iff _ _ _ _ nz ?_).2
  · simp [quarterTurn]
    ring
  · change (c-p.2.2)-(c-p.1.2) ≠ 0 ∨ p.2.1-p.1.1 ≠ 0
    rcases nz with h|h
    · exact Or.inr h
    · exact Or.inl (by intro e; apply h; linarith)

theorem perpendicularSlope_involutive (d : Option ℝ) :
    perpendicularSlope (perpendicularSlope d) = d := by
  cases d with
  | none => simp [perpendicularSlope]
  | some m => by_cases h : m = 0 <;> simp [perpendicularSlope,h]

/-- Direction multiplicities agree under a quarter turn on any finite
point set closed under that turn. -/
theorem quarterTurn_direction_count (P : Finset Point) (c : ℝ)
    (closed : ∀ p ∈ P, quarterTurn c p ∈ P) (d : Option ℝ) :
    directionCount P d = directionCount P (perpendicularSlope d) := by
  classical
  have inj : Function.Injective (quarterTurn c) := by
    intro x y e
    have a := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    apply Prod.ext b
    change c-x.2 = c-y.2 at a
    linarith
  have le (v : Option ℝ) : directionCount P v ≤ directionCount P (perpendicularSlope v) := by
    apply Finset.card_le_card_of_injOn (fun p => (quarterTurn c p.1, quarterTurn c p.2))
    · intro p hp
      obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx,hy,hn⟩ := Finset.mem_offDiag.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨closed _ hx, closed _ hy,
        fun e => hn (inj e)⟩, (quarterTurn_slope c p hn).trans (congrArg perpendicularSlope hd)⟩
    · intro x _ y _ e
      exact Prod.ext (inj (congrArg Prod.fst e)) (inj (congrArg Prod.snd e))
  exact le_antisymm (le d) (by simpa only [perpendicularSlope_involutive] using le (perpendicularSlope d))

/-- Grid coordinates are 0 through n inclusive. -/
theorem grid_direction_count (n : ℕ) (d : Option ℝ) :
    let axis := (Finset.range (n+1)).image (fun i : ℕ => (i : ℝ))
    directionCount (axis ×ˢ axis) d = directionCount (axis ×ˢ axis) (perpendicularSlope d) := by
  classical
  intro axis
  apply quarterTurn_direction_count _ n
  intro p hp
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hy
  have bound : i ≤ n := by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hi
  exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨n-i, Finset.mem_range.mpr (by omega),
    by change ((n-i : ℕ) : ℝ) = n-p.2; rw [Nat.cast_sub bound,he]⟩,hx⟩

#print axioms grid_direction_count
/-- Reduced positive integer vectors are unique representatives of a slope. -/
theorem primitive_slope_injective {a b c d : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hab : a.Coprime b) (hcd : c.Coprime d)
    (h : slope a b = slope c d) : a = c ∧ b = d := by
  have ar : (a : ℝ) ≠ 0 := by positivity
  have cr : (c : ℝ) ≠ 0 := by positivity
  simp [slope, ar, cr, div_eq_div_iff ar cr] at h
  have e : b*c = d*a := by exact_mod_cast h
  have ac : a ∣ c := hab.dvd_of_dvd_mul_left (e ▸ dvd_mul_left a d)
  have ca : c ∣ a := hcd.dvd_of_dvd_mul_left (e.symm ▸ dvd_mul_left c b)
  have eq := Nat.dvd_antisymm ac ca
  subst c
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right ha e⟩

/-- On the closed grid [0,n]^2 use starts in [0,s)^2 and steps
k(a,b), 1 ≤ k ≤ K. All K s² resulting ordered segments are distinct. -/
theorem grid_segment_lower (n s K a b : ℕ) (ha : 0 < a)
    (fits : s + K * max a b ≤ n+1) :
    let axis := (Finset.range (n+1)).image (fun i : ℕ => (i : ℝ))
    K*s^2 ≤ directionCount (axis ×ˢ axis) (slope a b) := by
  classical
  intro axis
  let starts := Finset.range s ×ˢ Finset.range s
  let choices := Finset.Icc 1 K ×ˢ starts
  let seg (p : ℕ × ℕ × ℕ) : Point × Point :=
    (((p.2.1 : ℕ) , (p.2.2 : ℕ)), ((p.2.1+p.1*a : ℕ), (p.2.2+p.1*b : ℕ)))
  have bound := Finset.card_le_card_of_injOn (s := choices)
    (t := ((axis ×ˢ axis).offDiag.filter (fun p => segmentSlope p = slope a b))) seg
  have count : choices.card = K*s^2 := by simp [choices, starts,sq]
  rw [← count]
  apply bound
  · intro p hp
    obtain ⟨⟨hk,hK⟩,hi,hj⟩ : (1 ≤ p.1 ∧ p.1 ≤ K) ∧ p.2.1 < s ∧ p.2.2 < s := by
      simpa [choices,starts] using hp
    have am := Nat.mul_le_mul hK (le_max_left a b)
    have bm := Nat.mul_le_mul hK (le_max_right a b)
    have mem (u : ℕ) (hu : u < n+1) : (u : ℝ) ∈ axis :=
      Finset.mem_image.mpr ⟨u,Finset.mem_range.mpr hu,rfl⟩
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_offDiag.mpr
      refine ⟨Finset.mem_product.mpr ⟨mem _ (by omega),mem _ (by omega)⟩,
        Finset.mem_product.mpr ⟨mem _ (by omega),mem _ (by omega)⟩, ?_⟩
      intro e
      have ee := congrArg Prod.fst e
      change (p.2.1 : ℝ) = ((p.2.1+p.1*a : ℕ) : ℝ) at ee
      have nz := Nat.mul_pos hk ha
      have impossible : p.2.1 = p.2.1+p.1*a := by exact_mod_cast ee
      omega
    · have k : (p.1 : ℝ) ≠ 0 := by positivity
      have u : (a : ℝ) ≠ 0 := by positivity
      simp [segmentSlope,seg,slope,k,u, mul_div_mul_left _ _ k]
  · intro p _ q _ e
    have start := congrArg Prod.fst e
    have finish := congrArg (fun t : Point × Point => t.2.1) e
    have hi : (p.2.1 : ℝ) = (q.2.1 : ℝ) := congrArg Prod.fst start
    have hj : (p.2.2 : ℝ) = (q.2.2 : ℝ) := congrArg Prod.snd start
    change ((p.2.1+p.1*a : ℕ) : ℝ) = ((q.2.1+q.1*a : ℕ) : ℝ) at finish
    have i : p.2.1 = q.2.1 := by exact_mod_cast hi
    have j : p.2.2 = q.2.2 := by exact_mod_cast hj
    have z : p.2.1+p.1*a = q.2.1+q.1*a := by exact_mod_cast finish
    rw [i] at z
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right ha (Nat.add_left_cancel z)) (Prod.ext i j)

#print axioms grid_segment_lower
#print axioms primitive_slope_injective
/-- Signed double area of the triangle of anchors in (43). -/
def anchorDet (a b c : Point) :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

private def rhs (a b : Point) (r s : ℝ) :=
  sqDist b a + r - s

/-- Cramer's rule applied to the two differences of squared distances. -/
noncomputable def reconstruct (a b c : Point) (r s t : ℝ) : Point :=
  (a.1 + (rhs a b r s*(c.2-a.2)-rhs a c r t*(b.2-a.2))/(2*anchorDet a b c),
   a.2 + ((b.1-a.1)*rhs a c r t-(c.1-a.1)*rhs a b r s)/(2*anchorDet a b c))

theorem reconstruct_actual (a b c x : Point) (h : anchorDet a b c ≠ 0) :
    reconstruct a b c (sqDist x a) (sqDist x b) (sqDist x c) = x := by
  apply Prod.ext <;> simp only [reconstruct,rhs,sqDist] <;>
    field_simp [h] <;> unfold anchorDet <;> ring

private theorem reconstruction_differences (a b c : Point) (r s t : ℝ)
    (h : anchorDet a b c ≠ 0) :
    let x := reconstruct a b c r s t
    sqDist x a - sqDist x b = r-s ∧ sqDist x a - sqDist x c = r-t := by
  intro x
  have diff (z : Point) : sqDist x a - sqDist x z =
      2*((x.1-a.1)*(z.1-a.1)+(x.2-a.2)*(z.2-a.2))-sqDist z a := by
    unfold sqDist
    ring
  rw [diff b,diff c]
  constructor <;> simp only [x,reconstruct,add_sub_cancel_left,rhs] <;>
    field_simp [h] <;> unfold anchorDet <;> ring

/-- One scalar equation characterizes all realizable triples, including
zero squared distances. Its solution point is unique. -/
theorem three_radius_image (a b c : Point) (r s t : ℝ) (h : anchorDet a b c ≠ 0) :
    (∃! x : Point, sqDist x a = r ∧ sqDist x b = s ∧ sqDist x c = t) ↔
    sqDist (reconstruct a b c r s t) a = r := by
  constructor
  · rintro ⟨x,⟨ha,hb,hc⟩,_⟩
    rw [← ha,← hb,← hc,reconstruct_actual a b c x h]
  · intro ha
    obtain ⟨hb,hc⟩ := reconstruction_differences a b c r s t h
    refine ⟨_,⟨ha,by linarith,by linarith⟩,?_⟩
    rintro y ⟨hy,hz,hw⟩
    rw [← hy,← hz,← hw,reconstruct_actual a b c y h]

theorem reconstruct_shift (a b c : Point) (r s t k : ℝ) :
    reconstruct a b c (r+k) (s+k) (t+k) = reconstruct a b c r s t := by
  have e (z : Point) (w : ℝ) : rhs a z (r+k) (w+k) = rhs a z r w := by
    unfold rhs
    ring
  simp only [reconstruct,e]

#print axioms three_radius_image
#print axioms reconstruct_shift
private theorem sqDist_triangle_bound (x a b : Point) :
    sqDist x a ≤ 2*(sqDist x b + sqDist b a) := by
  unfold sqDist
  nlinarith [sq_nonneg (x.1-2*b.1+a.1),sq_nonneg (x.2-2*b.2+a.2)]

/-- If squared distances from two distinct anchors at paired endpoints have
fixed products, the first squared distance is uniformly bounded. -/
theorem paired_radius_bound (a b : Point) (h : 0 < sqDist b a) (A B : ℝ) :
    ∃ M : ℝ, ∀ x y : Point,
      sqDist x a * sqDist y a = A → sqDist x b * sqDist y b = B →
      sqDist x a ≤ M := by
  let D := sqDist b a
  let L := (|A|+|B|+1)*8/D
  have hL : 0 < L := by dsimp [L,D]; positivity
  refine ⟨2*(L+D)+L, ?_⟩
  intro x y hA hB
  by_contra! big
  have t := sqDist_triangle_bound x a b
  change sqDist x a ≤ 2*(sqDist x b+D) at t
  change 0 < D at h
  have xa : L < sqDist x a := by linarith
  have xb : L < sqDist x b := by linarith
  have prodL : L*D = (|A|+|B|+1)*8 := by dsimp [L]; field_simp
  have small (r z C : ℝ) (hr : L < r) (hp : r*z = C) (hb : C < L*D/8) :
      z < D/8 := by
    by_contra! large
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) h.le,
      mul_nonneg (show 0 ≤ r by linarith) (sub_nonneg.mpr large)]
  have ya := small _ _ _ xa hA (by rw [prodL]; nlinarith [le_abs_self A,abs_nonneg B])
  have yb := small _ _ _ xb hB (by rw [prodL]; nlinarith [le_abs_self B,abs_nonneg A])
  have sep := sqDist_triangle_bound b a y
  have symm (p q : Point) : sqDist p q = sqDist q p := by unfold sqDist; ring
  rw [symm b y] at sep
  change D ≤ _ at sep
  linarith

/-- Already two distinct anchors rule out a nonconstant full positive
monomial curve. The reciprocal parameter pairs the two endpoints. -/
theorem two_anchor_monomial (a b : Point) (h : 0 < sqDist b a)
    (A B u v : ℝ) (hA : 0 < A) (hB : 0 < B)
    (curve : ∀ t : ℝ, 0 < t → ∃ x : Point,
      sqDist x a = A*t^u ∧ sqDist x b = B*t^v) : u = 0 ∧ v = 0 := by
  have bounded (a b : Point) (h : 0 < sqDist b a) (A B u v : ℝ) (ha : 0 < A)
      (path : ∀ t : ℝ, 0 < t → ∃ x : Point,
        sqDist x a = A*t^u ∧ sqDist x b = B*t^v) : u = 0 := by
    obtain ⟨M, bound⟩ := paired_radius_bound a b h (A*A) (B*B)
    by_contra nz
    let T := (|M|+1)/A
    have ht : 0 < T := by dsimp [T]; positivity
    let t := T^(u⁻¹)
    have pos : 0 < t := Real.rpow_pos_of_pos ht _
    obtain ⟨x,hx,kx⟩ := path t pos
    obtain ⟨y,hy,ky⟩ := path t⁻¹ (inv_pos.mpr pos)
    have prod (C e : ℝ) : C*t^e*(C*(t⁻¹)^e) = C*C := by
      rw [Real.inv_rpow pos.le]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos pos e)]
      ring
    have bad := bound x y (by rw [hx,hy]; exact prod A u) (by rw [kx,ky]; exact prod B v)
    rw [hx,show t^u = T by simp [t,← Real.rpow_mul ht.le,nz]] at bad
    dsimp [T] at bad
    field_simp at bad
    linarith [le_abs_self M]
  refine ⟨bounded a b h A B u v hA curve, bounded b a ?_ B A v u hB ?_⟩
  · have eq : sqDist a b = sqDist b a := by unfold sqDist; ring
    rwa [eq]
  · intro t ht
    obtain ⟨x,hx,kx⟩ := curve t ht
    exact ⟨x,kx,hx⟩

#print axioms two_anchor_monomial
/-- On a log-linear path a block whose terms have the same logarithmic
increment stays zero for all positive parameters. -/
theorem zero_block_path {ι : Type*} (block : Finset ι) (coeff weight : ι → ℝ)
    (d : ℝ) (same : ∀ j ∈ block, weight j = d)
    (vanish : ∑ j ∈ block, coeff j = 0) (t : ℝ) :
    ∑ j ∈ block, coeff j*t^(weight j) = 0 := by
  calc
    _ = ∑ j ∈ block, coeff j*t^d := Finset.sum_congr rfl (fun j hj => by rw [same j hj])
    _ = _ := by rw [← Finset.sum_mul,vanish,zero_mul]

/-- A system of vanishing exponential sums in log-radius coordinates
with realizable zero locus has at most one endpoint per block-ratio tuple.
Equal within-block log ratios mean each exponent changes by a block constant. -/
theorem block_ratio_endpoint_unique {ι κ : Type*} (blocks : Finset κ)
    (terms : κ → Finset ι) (coef : ι → ℝ) (exponent : ι → (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
    (a b c : Point) (det : anchorDet a b c ≠ 0)
    (hab : 0 < sqDist b a) (hac : 0 < sqDist c a)
    (realize : ∀ z : Fin 3 → ℝ,
      (∀ k ∈ blocks, ∑ j ∈ terms k, coef j*Real.exp (exponent j z) = 0) →
      ∃ p : Point, sqDist p a = Real.exp (z 0) ∧ sqDist p b = Real.exp (z 1) ∧
        sqDist p c = Real.exp (z 2))
    (z w : Fin 3 → ℝ) (p q : Point)
    (hp : sqDist p a = Real.exp (z 0) ∧ sqDist p b = Real.exp (z 1) ∧ sqDist p c = Real.exp (z 2))
    (hq : sqDist q a = Real.exp (w 0) ∧ sqDist q b = Real.exp (w 1) ∧ sqDist q c = Real.exp (w 2))
    (vanish : ∀ k ∈ blocks, ∑ j ∈ terms k, coef j*Real.exp (exponent j z) = 0)
    (ratios : ∀ k ∈ blocks, ∃ d : ℝ, ∀ j ∈ terms k, exponent j (w-z) = d) : p = q := by
  have path (t : ℝ) (ht : 0 < t) := realize (z + Real.log t • (w-z)) (by
    intro k hk
    obtain ⟨d,hd⟩ := ratios k hk
    have e := zero_block_path (terms k) (fun j => coef j*Real.exp (exponent j z))
      (fun j => exponent j (w-z)) d hd (vanish k hk) t
    simpa only [map_add,map_smul,smul_eq_mul,Real.exp_add, Real.rpow_def_of_pos ht,
      mul_assoc] using e)
  have coords (t : ℝ) (ht : 0 < t) := path t ht
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Real.exp_add] at coords
  have ab := two_anchor_monomial a b hab _ _ ((w-z) 0) ((w-z) 1)
    (Real.exp_pos (z 0)) (Real.exp_pos (z 1)) (by
      intro t ht
      obtain ⟨x,h₀,h₁,_⟩ := coords t ht
      exact ⟨x, by simpa [Real.rpow_def_of_pos ht] using h₀, by simpa [Real.rpow_def_of_pos ht] using h₁⟩)
  have ac := two_anchor_monomial a c hac _ _ ((w-z) 0) ((w-z) 2)
    (Real.exp_pos (z 0)) (Real.exp_pos (z 2)) (by
      intro t ht
      obtain ⟨x,h₀,_,h₂⟩ := coords t ht
      exact ⟨x, by simpa [Real.rpow_def_of_pos ht] using h₀, by simpa [Real.rpow_def_of_pos ht] using h₂⟩)
  have eq : w = z := by
    funext i
    fin_cases i
    · exact sub_eq_zero.mp ab.1
    · exact sub_eq_zero.mp ab.2
    · exact sub_eq_zero.mp ac.2
  subst w
  rw [← reconstruct_actual a b c p det, hp.1,hp.2.1,hp.2.2,
    ← hq.1,← hq.2.1,← hq.2.2,reconstruct_actual a b c q det]

#print axioms block_ratio_endpoint_unique
end PlanarIdentities












