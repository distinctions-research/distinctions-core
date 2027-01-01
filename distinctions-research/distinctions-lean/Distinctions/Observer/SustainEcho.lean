module

public import Std

@[expose] public section

/-!
# A reversible line with transverse witnesses

This file uses unbounded integer coordinates in both directions. It proves
the local gate identities, two-sided inversion, time reflection, and the
horizontal gradient law on *all* configurations. Later theorems refer to
the clear transverse preparation. No assumption about probability is used.
-/
namespace Distinctions.Observer.SustainEcho

structure Quad where
  l : Bool
  r : Bool
  a : Bool
  b : Bool
  deriving DecidableEq

def emit : Quad → Quad
  | ⟨true, true, false, false⟩ => ⟨false, false, true, true⟩
  | ⟨false, false, true, true⟩ => ⟨true, true, false, false⟩
  | q => q

def swap (q : Quad) : Quad := ⟨q.r, q.l, q.b, q.a⟩

def population (q : Quad) : Nat :=
  q.l.toNat + q.r.toNat + q.a.toNat + q.b.toNat

@[simp] theorem emit_twice : ∀ q, emit (emit q) = q := by
  intro ⟨l,r,a,b⟩
  cases l <;> cases r <;> cases a <;> cases b <;> rfl

theorem emit_swap : ∀ q, emit (swap q) = swap (emit q) := by
  intro ⟨l,r,a,b⟩
  cases l <;> cases r <;> cases a <;> cases b <;> rfl

theorem emit_population : ∀ q, population (emit q) = population q := by
  intro ⟨l,r,a,b⟩
  cases l <;> cases r <;> cases a <;> cases b <;> rfl

@[simp] theorem emit_parity : ∀ q, ((emit q).l ^^ (emit q).r) = (q.l ^^ q.r) := by
  intro ⟨l,r,a,b⟩
  cases l <;> cases r <;> cases a <;> cases b <;> rfl

@[ext] structure State where
  s : Int → Bool
  l : Int → Bool
  r : Int → Bool
  a : Int → Int → Bool
  b : Int → Int → Bool

def row (z : State) (x : Int) : Quad := ⟨z.l x, z.r x, z.a x 0, z.b x 0⟩

def C (z : State) : State where
  s := z.s
  l x := (emit (row z x)).l
  r x := (emit (row z x)).r
  a x y := if y = 0 then (emit (row z x)).a else z.a x y
  b x y := if y = 0 then (emit (row z x)).b else z.b x y

def R (z : State) : State where
  s x := !(z.s x)
  l := z.r
  r := z.l
  a := z.b
  b := z.a

def B (z : State) : State where
  s x := z.s x ^^ z.r x ^^ z.l (x+1)
  l x := z.l (x+1)
  r x := z.r (x-1)
  a x y := z.a x (y-1)
  b x y := z.b x (y+1)

@[simp] theorem row_C (z : State) (x : Int) : row (C z) x = emit (row z x) := by
  simp [row, C]

@[simp] theorem row_R (z : State) (x : Int) : row (R z) x = swap (row z x) := rfl

@[simp] theorem C_twice (z : State) : C (C z) = z := by
  ext x
  · rfl
  · change (emit (row (C z) x)).l = _
    rw [row_C, emit_twice]
    rfl
  · change (emit (row (C z) x)).r = _
    rw [row_C, emit_twice]
    rfl
  · rename_i y
    by_cases h : y = 0
    · subst y
      exact congrArg Quad.a (show row (C (C z)) x = row z x by simp)
    · simp [C, h]
  · rename_i y
    by_cases h : y = 0
    · subst y
      exact congrArg Quad.b (show row (C (C z)) x = row z x by simp)
    · simp [C, h]

@[simp] theorem R_twice (z : State) : R (R z) = z := by
  ext <;> simp [R]

theorem RC (z : State) : R (C z) = C (R z) := by
  have eq (x : Int) : row (R (C z)) x = row (C (R z)) x := by simp [emit_swap]
  ext x
  · rfl
  · exact congrArg Quad.l (eq x)
  · exact congrArg Quad.r (eq x)
  · rename_i y
    by_cases h : y = 0
    · subst y
      exact congrArg Quad.a (eq x)
    · simp [C, R, h]
  · rename_i y
    by_cases h : y = 0
    · subst y
      exact congrArg Quad.b (eq x)
    · simp [C, R, h]

private theorem cross_cancel (s r l : Bool) :
    ((!(s ^^ r ^^ l)) ^^ l ^^ r) = (!s) := by
  cases s <;> cases r <;> cases l <;> rfl

@[simp] theorem BRB (z : State) : B (R (B z)) = R z := by
  ext x
  · simp only [B, R, Int.add_sub_cancel, cross_cancel]
  all_goals simp [B, R]

def X (z : State) := C (R z)
def U (z : State) := C (B z)
def back (z : State) := R (B (R (C z)))

@[simp] theorem X_twice (z : State) : X (X z) = z := by simp [X, RC]

@[simp] theorem back_U (z : State) : back (U z) = z := by simp [back, U]

@[simp] theorem U_back (z : State) : U (back z) = z := by simp [back, U]

theorem reflection (z : State) : X (U (X z)) = back z := by
  simp [X, U, back, RC]

theorem second_involution (z : State) : U (X (U (X z))) = z := by
  rw [reflection, U_back]

/-- A deviation from the wall law stays at the very same site. -/
def defect (z : State) (x : Int) : Bool := (z.s (x-1) ^^ z.s x) ^^ (z.l x ^^ z.r x)

theorem defect_C (z : State) (x : Int) : defect (C z) x = defect z x := by
  simp [defect, C, row]

private theorem cancel_bond (a b l r i j : Bool) :
    (((a ^^ i ^^ l) ^^ (b ^^ r ^^ j)) ^^ (j ^^ i)) = ((a ^^ b) ^^ (l ^^ r)) := by
  cases a <;> cases b <;> cases l <;> cases r <;> cases i <;> cases j <;> rfl

theorem defect_B (z : State) (x : Int) : defect (B z) x = defect z x := by
  simp only [defect, B, Int.sub_add_cancel, cancel_bond]

theorem defect_U (z : State) (x : Int) : defect (U z) x = defect z x := by
  rw [U, defect_C, defect_B]

def run (z : State) : Nat → State
  | 0 => z
  | t + 1 => U (run z t)

theorem defect_run (z : State) (x : Int) (t : Nat) :
    defect (run z t) x = defect z x := by
  induction t with
  | zero => rfl
  | succ _ ih => rw [run, defect_U, ih]

/-- The visible cells each contain two microscopic links. -/
def line (sig : Int → Bool) (x : Int) : Bool := sig (x / 2)
def delta (sig : Int → Bool) (x : Int) := line sig (x-1) ^^ line sig x
def flip (sig : Int → Bool) (j : Int) := !(sig j)

def launch (sig w : Int → Bool) : State where
  s := line sig
  l x := delta sig x && !(line w x)
  r x := delta sig x && line w x
  a _ _ := false
  b _ _ := false

theorem launch_odd (sig w : Int → Bool) (j : Int) :
    (launch sig w).l (2*j+1) = false ∧ (launch sig w).r (2*j+1) = false := by
  have d : delta sig (2*j+1) = false := by
    unfold delta line
    rw [show (2*j+1-1)/2 = (2*j+1)/2 by omega]
    simp
  simp [launch, d]

private theorem route (a b w : Bool) :
    (((a ^^ b) && !w) ^^ ((a ^^ b) && w)) = (a ^^ b) := by
  cases a <;> cases b <;> cases w <;> rfl

theorem launch_defect (sig w : Int → Bool) (x : Int) :
    defect (launch sig w) x = false := by
  simp [defect, launch, delta, route]

theorem gradient (sig w : Int → Bool) (x : Int) (t : Nat) :
    let z := run (launch sig w) t
    (z.s (x-1) ^^ z.s x) = (z.l x ^^ z.r x) := by
  have h : defect (run (launch sig w) t) x = false := by
    rw [defect_run, launch_defect]
  exact (show ∀ a b : Bool, (a ^^ b) = false → a = b by decide) _ _ h

private theorem emit_single (a b : Bool) :
    emit ⟨a && !b, a && b, false, false⟩ = ⟨a && !b, a && b, false, false⟩ := by
  cases a <;> cases b <;> rfl

theorem C_launch (sig w : Int → Bool) : C (launch sig w) = launch sig w := by
  ext <;> simp [C, row, launch, emit_single]

theorem X_launch (sig w : Int → Bool) :
    X (launch sig w) = launch (flip sig) (flip w) := by
  unfold X
  rw [← RC, C_launch]
  have diff (x : Int) : delta (flip sig) x = delta sig x := by
    unfold delta line flip
    cases sig ((x-1)/2) <;> cases sig (x/2) <;> rfl
  ext <;> simp [R, launch, diff, line, flip]

/-- The only hypothesis needed to rule out inverse reactions. -/
def Clear (z : State) : Prop :=
  (∀ x y : Int, y < 0 → z.a x y = false) ∧
  (∀ x y : Int, 0 < y → z.b x y = false)

theorem clear_U {z : State} (h : Clear z) : Clear (U z) := by
  constructor
  · intro x y hy
    simp [U, C, B, show y ≠ 0 by omega, h.1 x (y-1) (by omega)]
  · intro x y hy
    simp [U, C, B, show y ≠ 0 by omega, h.2 x (y+1) (by omega)]

theorem clear_run {z : State} (h : Clear z) (t : Nat) : Clear (run z t) := by
  induction t with
  | zero => exact h
  | succ _ ih => exact clear_U ih

theorem clear_launch (sig w : Int → Bool) : Clear (launch sig w) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem pair_gate (l r : Bool) :
    emit ⟨l,r,false,false⟩ = ⟨l && !r, r && !l, l && r, l && r⟩ := by
  cases l <;> cases r <;> rfl

theorem clean_collision {z : State} (h : Clear z) (x : Int) :
    let l := z.l (x+1)
    let r := z.r (x-1)
    row (U z) x = ⟨l && !r, r && !l, l && r, l && r⟩ := by
  rw [U, row_C]
  simp only [row, B, h.1 x (0-1) (by decide), h.2 x (0+1) (by decide), pair_gate]

theorem no_double {z : State} (h : Clear z) (x : Int) :
    ((U z).l x && (U z).r x) = false := by
  change ((row (U z) x).l && (row (U z) x).r) = false
  rw [clean_collision h]
  cases z.l (x+1) <;> cases z.r (x-1) <;> rfl

/-- Both records remain readable at any later finite date. -/
theorem witness {z : State} (h : Clear z) (x : Int) (t age : Nat) :
    let v := run z t
    let w := run z (t + 1 + age)
    let pair := v.l (x+1) && v.r (x-1)
    w.a x ((age : Int)) = pair ∧ w.b x (-((age : Int))) = pair := by
  induction age with
  | zero =>
    have eq := clean_collision (clear_run h t) x
    exact ⟨congrArg Quad.a eq, congrArg Quad.b eq⟩
  | succ age ih =>
    have ha : ((age+1 : Nat) : Int) - 1 = (age : Int) := by omega
    have hb : -(((age+1 : Nat) : Int)) + 1 = -((age : Int)) := by omega
    have na : ((age+1 : Nat) : Int) ≠ 0 := by omega
    have nb : -(((age+1 : Nat) : Int)) ≠ 0 := by omega
    change (U (run z (t + 1 + age))).a x (((age+1 : Nat) : Int)) = _ ∧
      (U (run z (t + 1 + age))).b x (-(((age+1 : Nat) : Int))) = _
    simp only [U, C, if_neg na, if_neg nb, B, ha, hb]
    exact ih

def occupied (z : State) (x : Int) := z.l x || z.r x

theorem staggered (sig w : Int → Bool) (t : Nat) (x : Int)
    (odd : (x - (t : Int)) % 2 = 1) :
    occupied (run (launch sig w) t) x = false := by
  induction t generalizing x with
  | zero =>
    have e := launch_odd sig w (x/2)
    rw [show 2 * (x/2) + 1 = x by omega] at e
    exact (show occupied (launch sig w) x = false by simp [occupied, e])
  | succ t ih =>
    let z := run (launch sig w) t
    have l : z.l (x+1) = false := by
      have e := ih (x+1) (by omega)
      simp [occupied] at e
      exact e.1
    have r : z.r (x-1) = false := by
      have e := ih (x-1) (by omega)
      simp [occupied] at e
      exact e.2
    have hc : Clear z := clear_run (clear_launch sig w) t
    change ((row (U z) x).l || (row (U z) x).r) = false
    rw [clean_collision hc, l, r]
    rfl

theorem no_double_run (sig w : Int → Bool) (t : Nat) (x : Int) :
    let z := run (launch sig w) t
    (z.l x && z.r x) = false := by
  cases t with
  | zero =>
    change ((delta sig x && !(line w x)) && (delta sig x && line w x)) = false
    cases delta sig x <;> cases line w x <;> rfl
  | succ t => exact no_double (clear_run (clear_launch sig w) t) x

theorem wall (sig w : Int → Bool) (t : Nat) (x : Int) :
    let z := run (launch sig w) t
    (z.s (x-1) ^^ z.s x) = occupied z x := by
  dsimp only
  rw [gradient]
  exact (show ∀ l r : Bool, (l && r) = false → (l ^^ r) = (l || r) by decide)
    _ _ (no_double_run sig w t x)

private theorem join_links (a b c p q : Bool)
    (h₁ : (a ^^ b) = p) (h₂ : (b ^^ c) = q) (h : p = false ∨ q = false) :
    (a ^^ c) = (p || q) := by
  subst p
  subst q
  cases a <;> cases b <;> cases c <;> simp_all

/-- A visible disagreement coincides with one surviving charge. -/
theorem visible_wall (sig w : Int → Bool) (t : Nat) (j : Int) :
    let z := run (launch sig w) t
    (z.s (2*j) ^^ z.s (2*j+2)) = (occupied z (2*j+1) || occupied z (2*j+2)) := by
  have h₁ := wall sig w t (2*j+1)
  have h₂ := wall sig w t (2*j+2)
  rw [show 2*j+1-1 = 2*j by omega] at h₁
  rw [show 2*j+2-1 = 2*j+1 by omega] at h₂
  apply join_links _ _ _ _ _ h₁ h₂
  by_cases odd : (2*j+1 - (t : Int)) % 2 = 1
  · exact Or.inl (staggered sig w t _ odd)
  · exact Or.inr (staggered sig w t _ (by omega))

/-- The reader sees the active row and the newest k upper layers only. -/
structure Agree (z z' : State) (k : Nat) : Prop where
  signs : z.s = z'.s
  left : z.l = z'.l
  right : z.r = z'.r
  layers : ∀ x y : Int, 0 ≤ y → y < (k : Int) → z.a x y = z'.a x y

private theorem copies {z : State} (h : Clear z) (x : Int) :
    (U z).b x 0 = (U z).a x 0 := by
  change (row (U z) x).b = (row (U z) x).a
  rw [clean_collision h]

theorem recover_one {z z' : State} (h : Clear z) (h' : Clear z') (k : Nat)
    (obs : Agree (U z) (U z') (k+1)) : Agree z z' k := by
  have eq (x : Int) : row (U z) x = row (U z') x := by
    have up := obs.layers x 0 (by decide) (by omega)
    unfold row
    rw [copies h, copies h', up, obs.left, obs.right]
  have pre (x : Int) : row (B z) x = row (B z') x := by
    have e := congrArg emit (eq x)
    simpa only [U, row_C, emit_twice] using e
  have el : z.l = z'.l := by
    funext x
    simpa only [row, B, Int.sub_add_cancel] using congrArg Quad.l (pre (x-1))
  have er : z.r = z'.r := by
    funext x
    simpa only [row, B, Int.add_sub_cancel] using congrArg Quad.r (pre (x+1))
  refine ⟨?_, el, er, ?_⟩
  · funext x
    have e := congrFun obs.signs x
    simp only [U, C, B, el, er] at e
    exact (show ∀ a b c d : Bool, (a ^^ c ^^ d) = (b ^^ c ^^ d) → a = b by decide)
      _ _ _ _ e
  · intro x y hlo hhi
    have e := obs.layers x (y+1) (by omega) (by omega)
    simpa only [U, C, if_neg (show y+1 ≠ 0 by omega), B, Int.add_sub_cancel] using e

/-- At T+k, k visible witness layers suffice to identify the active row at T. -/
theorem recover {z z' : State} (h : Clear z) (h' : Clear z') (T k : Nat)
    (obs : Agree (run z (T+k)) (run z' (T+k)) k) :
    Agree (run z T) (run z' T) 0 := by
  induction k with
  | zero => exact obs
  | succ k ih => exact ih (recover_one (clear_run h (T+k)) (clear_run h' (T+k)) k obs)

/-- Unused selectors are absent from the initial state. -/
theorem launch_unique (sig w sig' w' : Int → Bool) (t : Nat)
    (obs : Agree (run (launch sig w) t) (run (launch sig' w') t) t) :
    launch sig w = launch sig' w' := by
  have e : Agree (launch sig w) (launch sig' w') 0 :=
    recover (clear_launch sig w) (clear_launch sig' w') 0 t (by simpa using obs)
  exact State.ext e.signs e.left e.right rfl rfl

end Distinctions.Observer.SustainEcho

