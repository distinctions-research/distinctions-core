module

public import Spacetime.Triangles

/-!
# ReturnHome XIII. A finite reversible relay

One dial per slot, q+1 levels. A scheduled contact rotates both
dials, bypassing the all-zero pair in its cycle. The theorem uses
a deterministic bound on the length of the given successful list.
-/
@[expose] public section
namespace RelayDial
variable {q : ℕ}
abbrev D (q : ℕ) := Fin (q+1)
abbrev Pair (q : ℕ) := D q × D q

def rot (q : ℕ) := Equiv.prodCongr (finRotate (q+1)) (finRotate (q+1))
def step (q : ℕ) : Equiv.Perm (Pair q) :=
  (rot q).trans (Equiv.swap (rot q (0,0)) (0,0))

theorem idle : step q (0,0) = (0,0) := Equiv.swap_apply_left _ _

theorem formula (x : Pair q) :
    step q x = if x = (0,0) then (0,0) else
      if rot q x = (0,0) then rot q (0,0) else rot q x := by
  simp only [step, Equiv.trans_apply, Equiv.swap_apply_def, Equiv.apply_eq_iff_eq]

theorem symmetric (x : Pair q) :
    step q x.swap = (step q x).swap := by
  have a (y : Pair q) : y.swap = (0,0) ↔ y = (0,0) := by
    simp [Prod.ext_iff, and_comm]
  have b : rot q x.swap = (rot q x).swap := rfl
  simp only [formula, b, a]
  split
  · rfl
  · split <;> rfl

theorem inc (x : D q) (h : x.val < q) : ((finRotate (q+1)) x).val = x.val + 1 := by
  rw [finRotate_apply, Fin.val_add_one, ite_eq_right]
  intro he
  rw [he, Fin.val_last] at h
  omega

theorem live (x y : D q) (hx : x.val < q) (hy : y.val < q) (h : x ≠ 0 ∨ y ≠ 0) :
    (step q (x,y)).1.val = x.val + 1 ∧ (step q (x,y)).2.val = y.val + 1 := by
  have z : (x,y) ≠ (0,0) := by simp [Prod.ext_iff]; tauto
  have n : rot q (x,y) ≠ (0,0) := by
    intro he
    have t : ((finRotate (q+1)) x).val = 0 := congrArg (fun v : Pair q => v.1.val) he
    rw [inc x hx] at t
    omega
  rw [formula, ite_eq_right z, ite_eq_right n]
  exact ⟨inc x hx, inc y hy⟩

variable {V : Type} [DecidableEq V]

def touch (e : V × V) (x : V → D q) (i : V) :=
  let out := step q (x e.1,x e.2)
  if i = e.1 then out.1 else if i = e.2 then out.2 else x i

def spread (e : V × V) (p : V → Prop) (i : V) : Prop :=
  if i = e.1 ∨ i = e.2 then p e.1 ∨ p e.2 else p i

def marked (x : V → D q) (i : V) := x i ≠ 0

theorem contact (e : V × V) (x : V → D q) (m : ℕ) (hm : m < q)
    (h : ∀ i, (x i).val ≤ m) :
    (∀ i, (touch e x i).val ≤ m+1) ∧ marked (touch e x) = spread e (marked x) := by
  have localStep : ∀ i, (touch e x i).val ≤ m+1 ∧
      (marked (touch e x) i ↔ spread e (marked x) i) := by
    intro i
    by_cases l : x e.1 ≠ 0 ∨ x e.2 ≠ 0
    · obtain ⟨a,b⟩ := live _ _ (lt_of_le_of_lt (h e.1) hm) (lt_of_le_of_lt (h e.2) hm) l
      have c : (step q (x e.1,x e.2)).1 ≠ 0 := by intro u; rw [u, Fin.val_zero] at a; omega
      have d : (step q (x e.1,x e.2)).2 ≠ 0 := by intro u; rw [u, Fin.val_zero] at b; omega
      by_cases u : i = e.1
      · simp [marked, touch, spread, u, c, l, a, h]
      by_cases v : i = e.2
      · simp [marked, touch, spread, v, d, l, b, h, show e.2 ≠ e.1 by grind]
      simp [marked, touch, spread, u, v, Nat.le_succ_of_le (h i)]
    · push Not at l
      by_cases u : i = e.1
      · simp [marked, touch, spread, u, l.1, l.2, idle]
      by_cases v : i = e.2
      · simp [marked, touch, spread, v, l.1, l.2, idle, show e.2 ≠ e.1 by grind]
      simp [marked, touch, spread, u, v, Nat.le_succ_of_le (h i)]
  exact ⟨fun i => (localStep i).1, funext fun i => propext (localStep i).2⟩

theorem simulate (events : List (V × V)) (x : V → D q) (m : ℕ)
    (h : ∀ i, (x i).val ≤ m) (room : m + events.length ≤ q) :
    marked (events.foldl (fun y e => touch e y) x) =
    events.foldl (fun p e => spread e p) (marked x) := by
  induction events generalizing x m with
  | nil => rfl
  | cons e es ih =>
    simp only [List.length_cons] at room
    obtain ⟨b, t⟩ := contact e x m (by omega) h
    simp only [List.foldl_cons]
    rw [ih _ (m+1) b (by omega), t]

/-- The two-repeat obstruction applies even with hidden state, if the
entire step is involutive and the output is read from that state alone. -/
theorem no_repeat {S : Type} (f : S → S) (inv : Function.Involutive f)
    (lit : S → Prop) (x : S) (dark : ¬ lit x) : ¬ (lit (f x) ∧ lit (f (f x))) := by
  rw [inv x]
  exact fun h => dark h.2

theorem wrap : (step 1 (1,0)).2 ≠ 0 ∧ (step 1 (step 1 (1,0))).2 = 0 := by decide

end RelayDial
