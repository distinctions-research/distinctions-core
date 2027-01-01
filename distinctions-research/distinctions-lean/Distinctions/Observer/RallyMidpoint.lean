module

public import Distinctions.Observer.RallyInverse

@[expose] public section

/-!
# Copy the middle instead of the launch

Use a margin of max (k*s) (l*r) cells on each side. Rewind the observed
choices through k steps, then let the controller choose freely on the
ring. The controller sees the same history and repeats its choices.
-/
namespace Distinctions.Observer.RallyTwin.Midpoint

variable {A Q : Type} {r s w n : Nat} {p : Protocol A Q r w}

def Same (w a : Nat) (f g : Int → A) : Prop :=
  ∀ x : Int, -(a : Int) ≤ x → x < (w : Int) + a → f x = g x

theorem observe {a : Nat} {f g : Int → A} (h : Same w a f g) : view w f = view w g := by
  funext i
  exact h i.val (by omega) (by omega)

theorem spend {a b : Nat} {f g : Int → A} (u : (Offset r → A) → A)
    (budget : b+r ≤ a) (h : Same w a f g) :
    Same w b (act u f) (act u g) := by
  intro x lo hi
  apply congrArg u
  funext d
  have := d.property
  exact h _ (by omega) (by omega)

def turn (pos : 0 < n) (u : (Offset r → A) → A) (z : Fin n → A) (i : Fin n) : A :=
  u fun d => z (wrap pos ((i.val : Int)+d.val))

theorem roll (pos : 0 < n) (m : Nat) (u : (Offset r → A) → A) (z : Fin n → A) :
    liftRing pos m (turn pos u z) = act u (liftRing pos m z) := by
  funext x
  unfold liftRing turn act
  apply congrArg u
  funext d
  rw [move, show x+m+d.val = x+d.val+m by omega]

def record (w : Nat) (x : Q × (Int → A)) := (x.1, view w x.2)

/-- Any middle ring covering the backward cone can be reached from
a launch producing the same controller decisions through the cut. -/
theorem rewind (inv : LocalInverse p s) (pos : 0 < n) (m : Nat)
    (q : Q) (f : Int → A) (k : Nat) (z : Fin n → A)
    (same : Same w (k*s) (p.run (q,f) k).2 (liftRing pos m z)) :
    ∃ y : Fin n → A,
      (∀ t ≤ k, record w (p.run (q,f) t) = record w (p.run (q,liftRing pos m y) t)) ∧
      (p.run (q,liftRing pos m y) k).2 = liftRing pos m z := by
  induction k generalizing z with
  | zero =>
    refine ⟨z, ?_, rfl⟩
    intro t ht
    have : t = 0 := by omega
    subst t
    exact Prod.ext rfl (observe same)
  | succ k ih =>
    let a := (p.run (q,f) (k+1)).1
    have next : (p.run (q,f) (k+1)).2 = act (p.update a) (p.run (q,f) k).2 := rfl
    have before := spend (inv.back a) (b := k*s) (by rw [Nat.succ_mul]; exact Nat.le_refl _) same
    rw [next, inv.undo, ← roll] at before
    obtain ⟨y, hist, land⟩ := ih _ before
    have choose : (p.run (q,liftRing pos m y) (k+1)).1 = a :=
      congrArg (fun x : Q × (Fin w → A) => p.choose x.1 x.2) (hist k (by omega)).symm
    have arrive : (p.run (q,liftRing pos m y) (k+1)).2 = liftRing pos m z := by
      change act (p.update (p.run (q,liftRing pos m y) (k+1)).1)
        (p.run (q,liftRing pos m y) k).2 = _
      rw [choose, land, roll, inv.redo]
    refine ⟨y, ?_, arrive⟩
    intro t ht
    by_cases old : t ≤ k
    · exact hist t old
    have : t = k+1 := by omega
    subst t
    exact Prod.ext choose.symm (by
      change view w (p.run (q,f) (k+1)).2 = view w (p.run (q,liftRing pos m y) (k+1)).2
      rw [arrive]; exact observe same)

theorem forward (l : Nat) (x y : Q × (Int → A)) (k : Nat)
    (start : (p.run x k).1 = (p.run y k).1)
    (same : Same w (l*r) (p.run x k).2 (p.run y k).2) (i : Nat) (hi : i ≤ l) :
    (p.run x (k+i)).1 = (p.run y (k+i)).1 ∧
    Same w ((l-i)*r) (p.run x (k+i)).2 (p.run y (k+i)).2 := by
  induction i with
  | zero => exact ⟨start, same⟩
  | succ i ih =>
    obtain ⟨ctrl, h⟩ := ih (by omega)
    have decision : (p.run x (k+i+1)).1 = (p.run y (k+i+1)).1 :=
      congrArg (fun z : Q × (Fin w → A) => p.choose z.1 z.2) (Prod.ext ctrl (observe h) :
        record w (p.run x (k+i)) = record w (p.run y (k+i)))
    refine ⟨decision, ?_⟩
    change Same w _ (act (p.update (p.run x (k+i+1)).1) (p.run x (k+i)).2)
      (act (p.update (p.run y (k+i+1)).1) (p.run y (k+i)).2)
    rw [decision]
    exact spend _ (by rw [show l-i = l-(i+1)+1 by omega, Nat.succ_mul]; omega) h

/-- Either half may have length zero. The inverse and forward radii may differ. -/
theorem twin (inv : LocalInverse p s) (hw : 0 < w) (k l : Nat) (q : Q) (f : Int → A)
    (m : Nat) (past : k*s ≤ m) (future : l*r ≤ m) (room : w+2*m ≤ n) :
    ∃ z : Fin n → A, p.diary (q,f) (k+l) =
      p.ringDiary (by omega) m (q,z) (k+l) := by
  have hn : 0 < n := by omega
  let cut : Fin n → A := copy m (p.run (q,f) k).2
  have covers (a : Nat) (ha : a ≤ m) :
      Same w a (p.run (q,f) k).2 (liftRing hn m cut) := by
    intro x lo hi
    exact (matching _ _ _ x (by omega) (by omega)).symm
  obtain ⟨z,hist,land⟩ := rewind inv hn m q f k cut (covers _ past)
  refine ⟨z, ?_⟩
  rw [unroll]
  funext t
  change record w (p.run (q,f) t.val) = record w (p.run (q,liftRing hn m z) t.val)
  by_cases old : t.val ≤ k
  · exact hist _ old
  have start : (p.run (q,f) k).1 = (p.run (q,liftRing hn m z) k).1 :=
    congrArg (fun x : Q × (Fin w → A) => x.1) (hist k (by omega))
  have same : Same w (l*r) (p.run (q,f) k).2 (p.run (q,liftRing hn m z) k).2 := by
    rw [land]
    exact covers _ future
  have h := forward l _ _ k start same (t.val-k) (by omega)
  rw [show k+(t.val-k) = t.val by omega] at h
  exact Prod.ext h.1 (observe h.2)

theorem balanced (inv : LocalInverse p r) (hw : 0 < w) (T : Nat) (q : Q) (f : Int → A) :
    ∃ z : Fin (w+2*(((T+1)/2)*r)) → A, p.diary (q,f) T =
      p.ringDiary (by omega) (((T+1)/2)*r) (q,z) T := by
  have h := twin inv hw (T/2) ((T+1)/2) q f (((T+1)/2)*r)
    (Nat.mul_le_mul_right r (by omega)) (Nat.le_refl _) (Nat.le_refl _)
  rw [show T/2+(T+1)/2 = T by omega] at h
  exact h

end Distinctions.Observer.RallyTwin.Midpoint
