module

public import Distinctions.Observer.SustainTripCount

@[expose] public section

/-!
# Moving the counting argument to a simultaneous launch

Place the last turn at column 6d, the wait at column 5d. At column k
and delay t the physical depth is k−2t. Thus the simultaneous launch
uses t = ⌊k/2⌋, with even columns about to visit at depth zero and odd
columns awaiting their first visit at depth one.

Work backwards from a diagonal of states at delay zero. The original
launch is a permutation of this diagonal. The proof needs no random
inputs after launch.
-/

namespace Distinctions.Observer.WitnessTurn.Route.Trip.Cut

local infixl:65 " ⊞ " => add

abbrev Line := ℕ → Four.State
abbrev Config (d : ℕ) := Fin (6*d+1) → Four.State

/-- Only values in the cone 2t ≤ k are used. -/
def past (c : Line) : ℕ → Line
  | 0 => c
  | t+1 => fun k => Four.undo (past c t (k-1)).2 (past c t k)

theorem advance (c : Line) (k t : ℕ) :
    Four.step (past c t (k-1)).2 (past c (t+1) k) = past c t k :=
  (Four.inverse _ _).2

theorem agree {x y : Line} {k : ℕ} (h : ∀ j, j ≤ k → x j = y j)
    (t : ℕ) : past x t k = past y t k := by
  induction t generalizing k with
  | zero => exact h k le_rfl
  | succ t ih =>
    simp only [past]
    rw [ih (k := k-1) (fun j hj => h j (by omega)),ih h]

variable {d : ℕ}

def line (c : Config d) : Line := fun k =>
  if h : k < 6*d+1 then c ⟨k,h⟩ else (0,0)

theorem line_at (c : Config d) (i : Fin (6*d+1)) : line c i.val = c i :=
  dif_pos i.isLt

def launch (c : Config d) : Config d := fun k => past (line c) (k.val/2) k.val

/-- Earlier columns fix all inputs to the current column. A given state at
its first visit then determines its state on the final diagonal. -/
theorem launch_injective : Function.Injective (launch (d := d)) := by
  intro x y h
  have equal (k : ℕ) (hk : k ≤ 6*d) : line x k = line y k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have same (t : ℕ) (ht : t ≤ k/2) : past (line x) t k = past (line y) t k := by
        induction ht using Nat.decreasingInduction with
        | self => exact congrFun h ⟨k,by omega⟩
        | of_succ t ht eq =>
          rw [← advance (line x) k t,← advance (line y) k t,eq]
          rw [agree (x := line x) (y := line y) (k := k-1)
            (fun j hj => ih j (by omega) (by omega)) t]
      exact same 0 (Nat.zero_le _)
  funext i
  rw [← line_at x i, ← line_at y i]
  exact equal i.val (by omega)

noncomputable def sweep (d : ℕ) : Config d ≃ Config d :=
  Equiv.ofBijective launch (Finite.injective_iff_bijective.mp launch_injective)

def watch (c : Config d) : Patch := fun j t => past (line c) t (5*d+j)

/-- The actual patch starting with the given simultaneous cut. -/
noncomputable def run (c : Config d) : Patch := watch ((sweep d).symm c)

theorem run_launch (c : Config d) : run (launch c) = watch c := by
  change watch ((sweep d).symm (sweep d c)) = watch c
  rw [Equiv.symm_apply_apply]

/-- Every physical visit applies the prescribed local rule. -/
theorem evolution (c : Config d) :
    ∃ movie : ℕ → Line,
      (∀ k : Fin (6*d+1), movie (k.val/2) k.val = c k) ∧
      (∀ k t, Four.step (movie t (k-1)).2 (movie (t+1) k) = movie t k) ∧
      ∀ j t, run c j t = movie t (5*d+j) := by
  refine ⟨past (line ((sweep d).symm c)),?_,advance _,fun _ _ => rfl⟩
  exact fun k => congrFun ((sweep d).apply_symm_apply c) k

theorem legal (c : Config d) :
    Wired (watch c) (fun j t => (past (line c) t (5*d+j-1)).2) d := by
  constructor
  · intro j _ t _
    exact advance _ _ _
  · intro j _ t _
    rw [show 5*d+(j+1)-1 = 5*d+j by omega]
    rfl

/-- Prescribe every label in one column. Each extra date needs a new
column on the left. The first public color can be chosen freely. -/
def aim (z : ℕ → Color) : Line
  | 0 => (0,z 0)
  | t+1 => (S (aim z t).1 ⊞ z t,z (t+1))

theorem aimed (z : ℕ → Color) (t : ℕ) : (aim z t).2 = z t := by
  cases t <;> rfl

theorem steer (z : ℕ → Color) (t : ℕ) :
    Four.undo (S (aim z t).1 ⊞ z (t+1)) (aim z t) = aim z (t+1) := by
  rw [aim]
  have f : ∀ a b c : Color, Four.undo (S a ⊞ c) (a,b) = (S a ⊞ b,c) := by decide
  rw [← aimed z t]
  exact f _ _ _

theorem supply (k : ℕ) (z : ℕ → Color) :
    ∃ x : Line, ∀ t, t ≤ k → (past x t k).2 = z t := by
  induction k generalizing z with
  | zero =>
    refine ⟨fun _ => (0,z 0),?_⟩
    intro t ht
    have : t = 0 := by omega
    subst t
    rfl
  | succ k ih =>
    obtain ⟨x,h⟩ := ih (fun t => S (aim z t).1 ⊞ z (t+1))
    let y : Line := fun i => if i ≤ k then x i else aim z 0
    have prev (t : ℕ) : past y t k = past x t k :=
      agree (fun _ le => if_pos le) t
    have right (t : ℕ) (ht : t ≤ k+1) : past y t (k+1) = aim z t := by
      induction t with
      | zero => exact if_neg (by omega)
      | succ t old =>
        simp only [past,Nat.add_sub_cancel]
        rw [prev,h t (by omega),old (by omega)]
        exact steer _ _
    exact ⟨y,fun t ht => (congrArg Prod.snd (right t ht)).trans (aimed z t)⟩


/-- The physical evolution fixes the private labels at the first event
of each column. They can differ from the corresponding patch labels,
but the public readings there are independent of that last input. -/
theorem realize {p : Patch} {u : ℕ → ℕ → Color} (pos : 0 < d) (w : Wired p u d) :
    ∃ c : Config d, ∀ j, j ≤ d → ∀ t, t ≤ 2*d+j → (watch c j t).1 = (p j t).1 := by
  obtain ⟨x,h⟩ := supply (5*d-1) (u 0)
  let c : Config d := fun i => if i.val < 5*d then x i.val else p (i.val-5*d) 0
  have left (t : ℕ) (ht : t < 2*d) : (past (line c) t (5*d-1)).2 = u 0 t := by
    rw [agree (x := line c) (y := x) (k := 5*d-1) ?_ t]
    · exact h t (by omega)
    intro i hi
    rw [line,dif_pos (show i < 6*d+1 by omega)]
    exact if_pos (by dsimp; omega)
  have origin (j : ℕ) (hj : j ≤ d) : watch c j 0 = p j 0 := by
    change line c (5*d+j) = p j 0
    rw [line,dif_pos (show 5*d+j < 6*d+1 by omega)]
    simp only [c,if_neg (show ¬ 5*d+j < 5*d by omega),Nat.add_sub_cancel_left]
  have back (j t : ℕ) (hj : j ≤ d) (ht : t < 2*d+j) :
      p j (t+1) = Four.undo (u j t) (p j t) := by
    rw [← w.next j hj t ht,(Four.inverse _ _).1]
  have past_step (j t : ℕ) : watch c j (t+1) =
      Four.undo (past (line c) t (5*d+j-1)).2 (watch c j t) := by rfl
  have interior (t j : ℕ) (hj : j ≤ d) (ht : t < 2*d+j) :
      watch c j t = p j t := by
    induction t generalizing j with
    | zero => exact origin j hj
    | succ t ih =>
      rw [past_step,ih j hj (by omega),back j t hj (by omega)]
      cases j with
      | zero => rw [Nat.add_zero,left t (by omega)]
      | succ j =>
        rw [show 5*d+(j+1)-1 = 5*d+j by omega,w.link j (by omega) t (by omega)]
        exact congrArg (fun s : Four.State => Four.undo s.2 (p (j+1) t)) (ih j (by omega) (by omega))
  refine ⟨c,?_⟩
  rintro j hj (_|t) ht
  · rw [origin j hj]
  rw [past_step,interior t j hj (by omega),back j t hj (by omega)]
  rfl

end Distinctions.Observer.WitnessTurn.Route.Trip.Cut
