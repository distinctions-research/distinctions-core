module

public import Std

@[expose] public section

/-!
# A finite twin for an adaptive local experiment

A rule can use the entire controller state and the current public window.
Thus two coupled experiments must agree on their decisions before we can
propagate equality of the cells. The finite implementation really runs
on a ring of w + 2 r T sites. No reversibility assumption is needed.
-/
namespace Distinctions.Observer.RallyTwin

abbrev Offset (r : Nat) := {d : Int // -(r : Int) ≤ d ∧ d ≤ (r : Int)}

structure Protocol (A Q : Type) (r w : Nat) where
  choose : Q → (Fin w → A) → Q
  update : Q → (Offset r → A) → A

variable {A Q : Type} {r w n : Nat}

def wrap (pos : 0 < n) (i : Int) : Fin n :=
  ⟨(i % (n : Int)).toNat, by
    have := Int.emod_lt_of_pos i (show 0 < (n : Int) by omega)
    omega⟩

theorem move (pos : 0 < n) (i d : Int) :
    wrap pos ((wrap pos i).val + d) = wrap pos (i+d) := by
  have he : ((wrap pos i).val : Int) = i % (n : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  rw [he]
  apply Fin.ext
  simp only [wrap, Int.emod_add_emod]

def view (w : Nat) (line : Int → A) (i : Fin w) := line i.val

def liftRing (pos : 0 < n) (margin : Nat) (ring : Fin n → A) (x : Int) :=
  ring (wrap pos (x + margin))

def copy (margin : Nat) (line : Int → A) (i : Fin n) :=
  line ((i.val : Int) - margin)

theorem matching (pos : 0 < n) (m : Nat) (f : Int → A) (x : Int)
    (lo : -(m : Int) ≤ x) (hi : x + m < n) :
    liftRing pos m (copy m f) x = f x := by
  unfold liftRing copy wrap
  simp only [Int.emod_eq_of_lt (by omega : 0 ≤ x + m) hi,
    Int.toNat_of_nonneg (by omega : 0 ≤ x + m), Int.add_sub_cancel]

namespace Protocol

variable (p : Protocol A Q r w)

def step (s : Q × (Int → A)) : Q × (Int → A) :=
  let q := p.choose s.1 (view w s.2)
  (q, fun x => p.update q (fun d => s.2 (x+d.val)))

def ringStep (pos : 0 < n) (m : Nat) (s : Q × (Fin n → A)) : Q × (Fin n → A) :=
  let q := p.choose s.1 (view w (liftRing pos m s.2))
  (q, fun i => p.update q (fun d => s.2 (wrap pos ((i.val : Int)+d.val))))

def run (s : Q × (Int → A)) : Nat → Q × (Int → A)
  | 0 => s
  | t+1 => p.step (run s t)

def circle (pos : 0 < n) (m : Nat) (s : Q × (Fin n → A)) : Nat → Q × (Fin n → A)
  | 0 => s
  | t+1 => p.ringStep pos m (circle pos m s t)

def Agree (pos : 0 < n) (m width pad : Nat)
    (s : Q × (Int → A)) (u : Q × (Fin n → A)) : Prop :=
  s.1 = u.1 ∧ ∀ x : Int, -(pad : Int) ≤ x → x < (width : Int) + pad →
    s.2 x = liftRing pos m u.2 x

theorem see {pos : 0 < n} {m pad : Nat} {s : Q × (Int → A)} {u : Q × (Fin n → A)}
    (h : Agree pos m w pad s u) :
    view w s.2 = view w (liftRing pos m u.2) := by
  funext i
  exact h.2 i.val (by omega) (by omega)

theorem shrink {pos : 0 < n} {m pad : Nat} {s : Q × (Int → A)} {u : Q × (Fin n → A)}
    (h : Agree pos m w (pad+r) s u) :
    Agree pos m w pad (p.step s) (p.ringStep pos m u) := by
  have same : p.choose s.1 (view w s.2) = p.choose u.1 (view w (liftRing pos m u.2)) := by
    rw [h.1, see h]
  refine ⟨same, ?_⟩
  intro x lo hi
  simp only [step, ringStep, same, liftRing, move]
  apply congrArg
  funext d
  have hd := d.property
  have e := h.2 (x+d.val) (by omega) (by omega)
  unfold liftRing at e
  rw [show x+d.val+m = x+m+d.val by omega] at e
  exact e

theorem cone (hw : 0 < w) (T : Nat) (q : Q) (f : Int → A)
    (t : Nat) (ht : t ≤ T) :
    Agree (n := w+2*(T*r)) (by omega) (T*r) w ((T-t)*r)
      (p.run (q,f) t) (p.circle (by omega) (T*r) (q,copy (T*r) f) t) := by
  induction t with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro x lo hi
    simp only [Nat.sub_zero] at lo hi
    exact (matching _ _ _ x lo (by omega)).symm
  | succ t ih =>
    have h := ih (by omega)
    rw [show T-t = T-(t+1)+1 by omega, Nat.succ_mul (T-(t+1)) r] at h
    exact p.shrink h

def diary (s : Q × (Int → A)) (T : Nat) (t : Fin (T+1)) :=
  ((p.run s t.val).1, view w (p.run s t.val).2)

def ringDiary (pos : 0 < n) (m : Nat) (s : Q × (Fin n → A)) (T : Nat) (t : Fin (T+1)) :=
  ((p.circle pos m s t.val).1, view w (liftRing pos m (p.circle pos m s t.val).2))

theorem twin (hw : 0 < w) (T : Nat) (q : Q) (f : Int → A) :
    p.diary (q,f) T = p.ringDiary (n := w+2*(T*r)) (by omega) (T*r)
      (q,copy (T*r) f) T := by
  funext t
  have h := p.cone hw T q f t.val (by omega)
  exact Prod.ext h.1 (see h)

/-- For each shared random tape, exactly one verdict in the pair is right.
    The controller may already hold the tape in its initial state. -/
theorem equal_prior (hw : 0 < w) (T : Nat) (q : Q) (f : Int → A)
    (guess : (Fin (T+1) → Q × (Fin w → A)) → Bool) :
    (if guess (p.diary (q,f) T) then 1 else 0) +
    (if guess (p.ringDiary (n := w+2*(T*r)) (by omega) (T*r)
      (q,copy (T*r) f) T) then 0 else 1) = (1 : Nat) := by
  rw [← p.twin hw T q f]
  split <;> decide

end Protocol
end Distinctions.Observer.RallyTwin
