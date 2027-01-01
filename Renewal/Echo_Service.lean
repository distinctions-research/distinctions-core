module

public import Std

@[expose] public section
/- Reversible service with a private reference. The physical transport hypotheses
are derived in the companion paper. This file treats the binary reductions. -/
namespace EchoService

abbrev Link := Bool × Bool × Bool
def visit (r : Bool) (w : Bool × Bool) : Bool × Bool :=
  (!w.1, w.2 ^^ w.1 ^^ r)
def left (r : Bool) (w : Link) : Link :=
  let v := visit r (w.1,w.2.1)
  (v.1,v.2,w.2.2)
def right (r : Bool) (w : Link) : Link :=
  let v := visit r (w.1,w.2.2)
  (v.1,w.2.1,v.2)
theorem single (r z q : Bool) : visit r (visit r (z,q)) = (z,!q) := by
  cases z <;> cases q <;> cases r <;> rfl
theorem double (r s : Bool) (w : Link) :
    right s (left r (right s (left r w))) = w := by
  rcases w with ⟨z,a,b⟩
  cases z <;> cases a <;> cases b <;> cases r <;> cases s <;> rfl

def conflict (P Q σ : Bool) := P ^^ Q ^^ σ
theorem coincide (P Q σ : Bool) :
    (P == ((!Q) ^^ σ)) = conflict P Q σ := by
  cases P <;> cases Q <;> cases σ <;> rfl
theorem second_layer (P Q σ r s : Bool) :
    conflict (Q ^^ r ^^ r) (P ^^ s ^^ s) σ = conflict P Q σ := by
  cases P <;> cases Q <;> cases σ <;> cases r <;> cases s <;> rfl
def colors (σ : Bool) (w : Bool × Bool × Bool × Bool) :=
  let e := conflict (w.1 ^^ w.2.1) (w.2.2.1 ^^ w.2.2.2) σ
  (w.1 ^^ e,w.2.1 ^^ e,w.2.2.1 ^^ e,w.2.2.2 ^^ e)
theorem color_involution (σ : Bool) (w : Bool × Bool × Bool × Bool) :
    colors σ (colors σ w) = w := by
  rcases w with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases σ <;> rfl
theorem joint_frame (r s a b : Bool) :
    ((a ^^ r ^^ s) ^^ (b ^^ r ^^ s)) = (a ^^ b) := by
  cases r <;> cases s <;> cases a <;> cases b <;> rfl

-- Elimination of the delayed frame inputs after indexing the pulse at time t.
-- C_t + C_(t-m-1) = x_t + x_(t-1)
-- x_t + x_(t-m) = J_t + C_(t-m+1) + C_(t-m-1)
set_option maxHeartbeats 3000000
theorem eliminate (c0 cm1 cm cp1 cp2 c2 x y u v j k : Bool)
    (e : (c0 ^^ cp1) = (x ^^ y)) (em : (cm ^^ c2) = (u ^^ v))
    (a : (x ^^ u) = (j ^^ cm1 ^^ cp1))
    (b : (y ^^ v) = (k ^^ cm ^^ cp2)) :
    (c0 ^^ cm1 ^^ cp2 ^^ c2) = (j ^^ k) := by
  decide +revert +kernel

theorem pulse_difference (a b c d A B C D i j k : Bool)
    (r : (a ^^ b ^^ c ^^ d) = (i ^^ j))
    (s : (A ^^ B ^^ C ^^ D) = (j ^^ k)) :
    ((a ^^ A) ^^ (b ^^ B) ^^ (c ^^ C) ^^ (d ^^ D)) = (i ^^ k) := by
  decide +revert +kernel

-- For F = A + z^(m-1) B, coordinates w_i = D_(i-1).
def coeff (m : Nat) (w : Nat → Bool) (j : Nat) :=
  (if j ≤ m then w (j+1) else false) ^^
  (if m-1 ≤ j ∧ j ≤ 2*m-1 then w (j-(m-1)) else false)

theorem middle_alias (m : Nat) (hm : 4 ≤ m) (w : Nat → Bool) :
    coeff m w 1 = coeff m w (m+1) := by
  unfold coeff
  rw [ite_eq_left (by omega : 1 ≤ m), ite_eq_right (by omega : ¬(m-1 ≤ 1 ∧ 1 ≤ 2*m-1)),
    ite_eq_right (by omega : ¬m+1 ≤ m), ite_eq_left (by omega : m-1 ≤ m+1 ∧ m+1 ≤ 2*m-1)]
  rw [show m+1-(m-1)=2 by omega]
  simp

theorem no_alias (m : Nat) (hm : 4 ≤ m) (w r : Nat → Bool)
    (h : r 1 ≠ r (m+1)) : coeff m w ≠ r := by
  intro eq
  rw [← eq] at h
  exact h (middle_alias m hm w)

theorem trivial_kernel (m : Nat) (hm : 4 ≤ m) (w : Nat → Bool)
    (h : ∀ j, j < 2*m → coeff m w j = false) (i : Nat) (hi : i ≤ m+1) :
    w i = false := by
  have low (t : Nat) (h1 : 1 ≤ t) (h2 : t ≤ m-1) : w t = false := by
    have e := h (t-1) (by omega)
    unfold coeff at e
    rw [ite_eq_left (by omega : t-1 ≤ m), ite_eq_right (by omega : ¬(m-1 ≤ t-1 ∧ t-1 ≤ 2*m-1)),
      show t-1+1=t by omega] at e
    simpa using e
  have last : w m = false := by
    have e := h (2*m-1) (by omega)
    unfold coeff at e
    rw [ite_eq_right (by omega : ¬2*m-1 ≤ m), ite_eq_left (by omega : m-1 ≤ 2*m-1 ∧ 2*m-1 ≤ 2*m-1),
      show 2*m-1-(m-1)=m by omega] at e
    simpa using e
  by_cases z : i=0
  · have e := h (m-1) (by omega)
    unfold coeff at e
    rw [ite_eq_left (by omega : m-1 ≤ m), ite_eq_left (by omega : m-1 ≤ m-1 ∧ m-1 ≤ 2*m-1),
      show m-1+1=m by omega, last] at e
    simpa [z] using e
  by_cases l : i=m+1
  · have e := h m (by omega)
    unfold coeff at e
    rw [ite_eq_left (by omega : m ≤ m), ite_eq_left (by omega : m-1 ≤ m ∧ m ≤ 2*m-1),
      show m-(m-1)=1 by omega, low 1 (by omega) (by omega)] at e
    simpa [l] using e
  by_cases p : i=m
  · exact p ▸ last
  exact low i (by omega) (by omega)
-- A name-independent route on two binary paddle differences has three values.
def wt (v : Bool) := if v then 1 else 0
theorem balanced (a b c : Bool) (h : wt a + 2 * wt b + wt c = 2) :
    c = a ∧ b = !a := by
  revert h; revert a b c; decide
theorem same_register_fails :
    ∃ a b c d : Bool, (a ^^ b) ≠ (c ^^ d) := by
  exact ⟨false,false,false,true,by decide⟩
-- Physical step D = flight after collision, theta = R after collision.
theorem reversal {X : Type} (C R F : X → X)
    (cr : ∀ x, C (R (C x)) = R x) (fr : ∀ x, F (R (F x)) = R x)
    (rr : ∀ x, R (R x) = x) (x : X) :
    let D := F ∘ C
    let θ := R ∘ C
    θ (θ x) = x ∧ D (θ (D (θ x))) = x ∧ θ (D (θ (D x))) = x := by
  simp only [Function.comp_apply, cr, fr, rr, and_self]
end EchoService
