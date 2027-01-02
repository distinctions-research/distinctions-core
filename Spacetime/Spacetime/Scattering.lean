module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
C06. Collinear scattering. The positive numbers x,y,z denote inverse masses.
The pair gains kinetic energy Q. A stationary unlike-sign pass leaves both
velocities unchanged. The histories below compare the two possible orders
of a triple encounter on an initially unanimous word. No order condition on
the intermediate or final velocities is included in the algebraic relation.
-/

namespace Scattering
noncomputable section

/-- Conservation of momentum, then the kinetic energy increment, each
scaled by the product of the two inverse masses. -/
def Laws (x y a b A B Q : ℝ) : Prop :=
  y*A + x*B = y*a + x*b ∧
  y*A^2 + x*B^2 = y*a^2 + x*b^2 + 2*x*y*Q

/-- The same two laws in signed impulse coordinates. -/
def Pair (x y a b A B Q : ℝ) : Prop :=
  ∃ p : ℝ, A = a + x*p ∧ B = b - y*p ∧
    p * (2*(a-b) + (x+y)*p) = 2*Q

variable {x y z a b c A B C Q : ℝ}

theorem pair_iff_laws (hx : 0 < x) (hy : 0 < y) :
    Pair x y a b A B Q ↔ Laws x y a b A B Q := by
  constructor
  · rintro ⟨p,rfl,rfl,hp⟩
    constructor
    · ring
    · have e := congrArg (fun r : ℝ => x*y*r) hp
      linarith only [e]
  · rintro ⟨hm,he⟩
    let p := (A-a)/x
    have pa : x*p = A-a := mul_div_cancel₀ _ hx.ne'
    have ea : A = a + x*p := by linarith only [pa]
    have eb : B = b - y*p := by
      apply mul_left_cancel₀ hx.ne'
      rw [ea] at hm
      linarith only [hm]
    refine ⟨p,ea,eb,?_⟩
    apply mul_left_cancel₀ (mul_pos hx hy).ne'
    rw [ea,eb] at he
    linarith only [he]

theorem relative_square (h : Pair x y a b A B Q) :
    (A-B)^2 = (a-b)^2 + 2*(x+y)*Q := by
  obtain ⟨p,rfl,rfl,hp⟩ := h
  have e := congrArg (fun r : ℝ => (x+y)*r) hp
  linarith only [e]

theorem elastic (h : Pair x y a b A B 0) :
    A-B = a-b ∨ A-B = -(a-b) := by
  have e : (A-B-(a-b))*(A-B+(a-b)) = 0 := by
    linarith only [relative_square h]
  rcases mul_eq_zero.mp e with h1|h2
  · exact Or.inl (by linarith only [h1])
  · exact Or.inr (by linarith only [h2])

theorem elastic_transmission (hx : 0 < x) (hy : 0 < y)
    (h : Pair x y a b A B 0) (hi : b < a) (ho : B ≤ A) :
    A = a ∧ B = b := by
  have m := ((pair_iff_laws hx hy).mp h).1
  have e : A-B = a-b := (elastic h).resolve_right (by linarith)
  have ea : A = a := by
    apply mul_left_cancel₀ (add_pos hx hy).ne'
    have t := congrArg (fun r : ℝ => x*r) e
    linarith only [m,t]
  exact ⟨ea, by linarith only [ea,e]⟩

theorem rest_cannot_launch (h : Pair x y a a A B 0) : A = B := by
  rcases elastic h with h1|h2 <;> linarith

theorem release_from_rest (hx : 0 < x) (hy : 0 < y)
    (h : Pair x y a a A B Q) (hQ : 0 < Q) :
    (A-B)^2 = 2*(x+y)*Q ∧ A ≠ B := by
  have e : (A-B)^2 = 2*(x+y)*Q := by linarith only [relative_square h]
  refine ⟨e,?_⟩
  intro he
  rw [he,sub_self,zero_pow (by decide)] at e
  exact (mul_pos (mul_pos zero_lt_two (add_pos hx hy)) hQ).ne e

theorem absorption_threshold (h : Pair x y a b A B (-Q)) :
    2*(x+y)*Q ≤ (a-b)^2 := by
  linarith only [relative_square h, sq_nonneg (A-B)]

/-- 12 (release Q), 13 (unchanged), 23 (absorb Q). -/
def LeftPath (x y z a b c A B C Q : ℝ) : Prop :=
  ∃ t, Pair x y a b A t Q ∧ Pair y z t c B C (-Q)

/-- 23 (release Q), 13 (unchanged), 12 (absorb Q). -/
def RightPath (x y z a b c A B C Q : ℝ) : Prop :=
  ∃ t, Pair y z b c t C Q ∧ Pair x y a t A B (-Q)

/-- The two resolutions have a common velocity output. -/
def Common (x y z a b c A B C Q : ℝ) : Prop :=
  LeftPath x y z a b c A B C Q ∧ RightPath x y z a b c A B C Q

/-- The two individual gains and the cross term between their impulses. -/
def Match (x y z a b c A B C Q p q : ℝ) : Prop :=
  A = a+x*p ∧ B = b-y*p+y*q ∧ C = c-z*q ∧
  p*(2*(a-b)+(x+y)*p) = 2*Q ∧
  q*(2*(b-c)+(y+z)*q) = 2*Q ∧
  y*p*q = 2*Q

theorem common_iff_match (hz : 0 < z) :
    Common x y z a b c A B C Q ↔ ∃ p q, Match x y z a b c A B C Q p q := by
  constructor
  · rintro ⟨⟨t,⟨p,hA,ht,hp⟩,⟨q',hB,hC',hq'⟩⟩,
            ⟨s,⟨q,_,hC,hq⟩,_⟩⟩
    have eq : q' = q := by
      apply mul_left_cancel₀ hz.ne'
      linarith only [hC',hC]
    subst q'
    rw [ht] at hB hq'
    exact ⟨p,q,hA,hB,hC,hp,hq,by linarith only [hq,hq']⟩
  · rintro ⟨p,q,hA,hB,hC,hp,hq,hxq⟩
    exact ⟨⟨b-y*p,⟨p,hA,rfl,hp⟩,
             ⟨q,hB,hC,by linarith only [hq,hxq]⟩⟩,
           ⟨b+y*q,⟨q,rfl,hC,hq⟩,
             ⟨p,hA,by linarith only [hB],by linarith only [hp,hxq]⟩⟩⟩

variable {p q : ℝ}

/-- Nonzero gain fixes the relative velocity changes completely. -/
theorem forced_impulses (m : Match x y z a b c A B C Q p q) (hQ : Q ≠ 0) :
    2*(a-b)+(x+y)*p = y*q ∧ 2*(b-c)+(y+z)*q = y*p := by
  obtain ⟨_,_,_,ep,eq,ec⟩ := m
  have hp : p ≠ 0 := by
    intro h
    rw [h,zero_mul] at ep
    exact hQ (by linarith)
  have hq : q ≠ 0 := by
    intro h
    rw [h,zero_mul] at eq
    exact hQ (by linarith)
  constructor
  · apply mul_left_cancel₀ hp
    linarith only [ep,ec]
  · apply mul_left_cancel₀ hq
    linarith only [eq,ec]

/-- A common output reverses both gaps, even before testing transmission. -/
theorem reversal (hz : 0 < z) (h : Common x y z a b c A B C Q) (hQ : Q ≠ 0) :
    A - B = -(a-b) ∧ B - C = -(b-c) := by
  obtain ⟨p,q,m⟩ := (common_iff_match hz).mp h
  obtain ⟨e,f⟩ := forced_impulses m hQ
  obtain ⟨ha,hb,hc,_⟩ := m
  constructor <;> linarith only [ha,hb,hc,e,f]

theorem negative_impulses (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hab : b < a) (hbc : c < b) (m : Match x y z a b c A B C Q p q)
    (hQ : Q ≠ 0) : p < 0 ∧ q < 0 := by
  obtain ⟨e,f⟩ := forced_impulses m hQ
  have hp : p < 0 := by
    by_contra! hp'
    have hq' : 0 < q := by
      apply pos_of_mul_pos_right _ hy.le
      linarith only [e,hab,mul_nonneg (add_pos hx hy).le hp']
    linarith only [e,f,hab,hbc,mul_nonneg hx.le hp',mul_pos hz hq']
  have hq : q < 0 := by
    by_contra! hq'
    linarith only [f,hbc,mul_neg_of_pos_of_neg hy hp,
      mul_nonneg (add_pos hy hz).le hq']
  exact ⟨hp,hq⟩

/-- For approaching velocities and nonzero gain, both first collisions
would have to reflect. The common gain must be strictly positive. -/
theorem reflected_first (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hab : b < a) (hbc : c < b) (h : Common x y z a b c A B C Q)
    (hQ : Q ≠ 0) :
    0 < Q ∧
    (∀ t, Pair x y a b A t Q → A < t) ∧
    (∀ s, Pair y z b c s C Q → s < C) := by
  obtain ⟨p,q,m⟩ := (common_iff_match hz).mp h
  obtain ⟨e,f⟩ := forced_impulses m hQ
  obtain ⟨hp,hq⟩ := negative_impulses hx hy hz hab hbc m hQ
  obtain ⟨ha,_,hc,_,_,ec⟩ := m
  refine ⟨?_,?_,?_⟩
  · linarith only [ec,mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hy hp) hq]
  · rintro t ⟨p',ea,et,_⟩
    have eq : p' = p := by
      apply mul_left_cancel₀ hx.ne'
      linarith only [ea,ha]
    subst p'
    linarith only [hab,e,mul_neg_of_pos_of_neg hy hq,ea,et]
  · rintro s ⟨q',es,ec',_⟩
    have eq : q' = q := by
      apply mul_left_cancel₀ hz.ne'
      linarith only [ec',hc]
    subst q'
    linarith only [hbc,f,mul_neg_of_pos_of_neg hy hp,ec',es]

/-- The first 12 collision alone suffices as the transmission test. -/
theorem transmitted_no_gain (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hab : b < a) (hbc : c < b) (h : Common x y z a b c A B C Q)
    (transmit : ∃ t, Pair x y a b A t Q ∧ t ≤ A) :
    Q = 0 := by
  by_contra neq
  obtain ⟨t,pa,ht⟩ := transmit
  exact ((reflected_first hx hy hz hab hbc h neq).2.1 t pa).not_ge ht

/-- Unit masses. The exceptional algebraic surface is exact. -/
theorem unit_match_iff (hQ : Q ≠ 0) :
    Common 1 1 1 a b c A B C Q ↔
    9*Q = 2*(2*a-b-c)*(a+b-2*c) ∧
    3*A = -a+2*b+2*c ∧ 3*B = 2*a-b+2*c ∧ 3*C = 2*a+2*b-c := by
  rw [common_iff_match zero_lt_one]
  constructor
  · rintro ⟨p,q,m⟩
    obtain ⟨e,f⟩ := forced_impulses m hQ
    obtain ⟨ha,hb,hc,_,_,ec⟩ := m
    refine ⟨?_,by linarith,by linarith,by linarith⟩
    have ep : p = -2*(2*a-b-c)/3 := by linarith only [e,f]
    have eq : q = -2*(a+b-2*c)/3 := by linarith only [e,f]
    rw [ep,eq] at ec
    linarith only [ec]
  · rintro ⟨eg,ea,eb,ec⟩
    refine ⟨-2*(2*a-b-c)/3,-2*(a+b-2*c)/3,?_,?_,?_,?_,?_,?_⟩ <;>
      linarith

/-- Incoming relative speed strictly positive, outgoing nonnegative. -/
def Transmit (x y a b A B Q : ℝ) : Prop :=
  Pair x y a b A B Q ∧ b < a ∧ B ≤ A

def Forward (x y z a b c A B C Q : ℝ) : Prop :=
  ∃ t, Transmit x y a b A t Q ∧ Transmit y z t c B C (-Q)

def Reverse (x y z a b c A B C Q : ℝ) : Prop :=
  ∃ t, Transmit y z b c t C Q ∧ Transmit x y a t A B (-Q)

theorem positive_impulse (h : Transmit x y a b A B Q) (hQ : 0 < Q) :
    ∃ p : ℝ, 0 < p ∧ A = a+x*p ∧ B = b-y*p ∧
      p * (2*(a-b)+(x+y)*p) = 2*Q := by
  obtain ⟨⟨p,ha,hb,e⟩,hi,ho⟩ := h
  have hsum : 0 < 2*(a-b)+(x+y)*p := by
    linarith only [hi,ho,ha,hb]
  exact ⟨p,pos_of_mul_pos_left (by rw [e]; exact mul_pos zero_lt_two hQ)
    hsum.le,ha,hb,e⟩

theorem negative_impulse (h : Transmit x y a b A B (-Q)) (hQ : 0 < Q) :
    ∃ r : ℝ, 0 < r ∧ A = a-x*r ∧ B = b+y*r ∧
      r * (2*(a-b)-(x+y)*r) = 2*Q := by
  obtain ⟨⟨p,ha,hb,e⟩,hi,ho⟩ := h
  have hsum : 0 < 2*(a-b)-(x+y)*(-p) := by
    linarith only [hi,ho,ha,hb]
  have eq : (-p)*(2*(a-b)-(x+y)*(-p)) = 2*Q := by linarith only [e]
  exact ⟨-p,pos_of_mul_pos_left (by rw [eq]; exact mul_pos zero_lt_two hQ)
    hsum.le,by linarith only [ha],by linarith only [hb],eq⟩

theorem mirror (h : Transmit x y a b A B Q) : Transmit y x (-b) (-a) (-B) (-A) Q := by
  obtain ⟨⟨p,ha,hb,e⟩,hi,ho⟩ := h
  exact ⟨⟨p,by linarith,by linarith,by linarith⟩,by linarith,by linarith⟩

variable {A' B' C' : ℝ}

/-- For positive release the separation times the initial gap strictly exceeds
twice the energy gain times the inverse mass. No velocity cutoff is used. -/
theorem first_separation (hx : 0 < x) (hy : 0 < y) (hQ : 0 < Q)
    (l : Forward x y z a b c A B C Q) (r : Reverse x y z a b c A' B' C' Q) :
    2*x*Q < (a-b)*(A-A') := by
  obtain ⟨t,lt₁,_⟩ := l
  obtain ⟨s,rt₁,rt₂⟩ := r
  have hab := lt₁.2.1
  obtain ⟨p,hp,ea,_,ep⟩ := positive_impulse lt₁ hQ
  obtain ⟨q,hq,es,_,_⟩ := positive_impulse rt₁ hQ
  obtain ⟨u,hu,ea',_,eu⟩ := negative_impulse rt₂ hQ
  rw [es] at eu
  have pp := mul_pos (add_pos hx hy) (mul_pos hp hp)
  have uu := mul_pos (add_pos hx hy) (mul_pos hu hu)
  have qu := mul_pos (mul_pos hy hq) hu
  have up : p < u := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hab).le
    linarith only [ep,eu,pp,uu,qu]
  have diff := mul_pos (add_pos hx hy) (mul_pos (sub_pos.mpr up) (add_pos hu hp))
  have h : 2*Q < (a-b)*(p+u) := by
    linarith only [ep,eu,diff,qu]
  rw [ea,ea']
  linarith only [mul_lt_mul_of_pos_left h hx]

theorem both_separations (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hQ : 0 < Q)
    (l : Forward x y z a b c A B C Q) (r : Reverse x y z a b c A' B' C' Q) :
    2*x*Q < (a-b)*(A-A') ∧ 2*z*Q < (b-c)*(C-C') := by
  refine ⟨first_separation hx hy hQ l r,?_⟩
  obtain ⟨t,l₁,l₂⟩ := l
  obtain ⟨s,r₁,r₂⟩ := r
  have ml : Forward z y x (-c) (-b) (-a) (-C') (-B') (-A') Q :=
    ⟨-s,mirror r₁, mirror r₂⟩
  have mr : Reverse z y x (-c) (-b) (-a) (-C) (-B) (-A) Q :=
    ⟨-t,mirror l₁, mirror l₂⟩
  linarith only [first_separation hz hy hQ ml mr]

theorem common_error_budget (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hQ : 0 < Q)
    (l : Forward x y z a b c A B C Q) (r : Reverse x y z a b c A' B' C' Q)
    {ε : ℝ} (hA : A-A' ≤ ε) (hC : C-C' ≤ ε) :
    2*(x+z)*Q < (a-c)*ε := by
  obtain ⟨g₁,g₂⟩ := both_separations hx hy hz hQ l r
  obtain ⟨_,l₁,_⟩ := l
  obtain ⟨_,r₁,_⟩ := r
  have e₁ := mul_le_mul_of_nonneg_left hA (sub_pos.mpr l₁.2.1).le
  have e₂ := mul_le_mul_of_nonneg_left hC (sub_pos.mpr r₁.2.1).le
  linarith only [e₁,e₂,g₁,g₂]

end
end Scattering

#print axioms Scattering.pair_iff_laws
#print axioms Scattering.relative_square
#print axioms Scattering.elastic
#print axioms Scattering.elastic_transmission
#print axioms Scattering.rest_cannot_launch
#print axioms Scattering.release_from_rest
#print axioms Scattering.absorption_threshold
#print axioms Scattering.common_iff_match
#print axioms Scattering.forced_impulses
#print axioms Scattering.reversal
#print axioms Scattering.negative_impulses
#print axioms Scattering.reflected_first
#print axioms Scattering.transmitted_no_gain
#print axioms Scattering.unit_match_iff
#print axioms Scattering.positive_impulse
#print axioms Scattering.negative_impulse
#print axioms Scattering.mirror
#print axioms Scattering.first_separation
#print axioms Scattering.both_separations
#print axioms Scattering.common_error_budget
