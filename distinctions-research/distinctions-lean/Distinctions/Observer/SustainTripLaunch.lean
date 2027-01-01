module

public import Distinctions.Observer.SustainTripCut

@[expose] public section

/-!
# The physical count

The cone of a final event at depth 6d has 6d+1 columns. Each column
starts with an arbitrary four-valued comparison and four-valued label.
Only the initial cut is randomized. The formulas count these assignments
directly, with no independent resampling of later visits.
-/

namespace Distinctions.Observer.WitnessTurn.Route.Trip.Cut

local infixl:65 " ⊞ " => add

variable {d : ℕ}

/-- Any forward execution of the local rule on the physical cone gives
these readings. No equations outside the cone are required. -/
theorem unique (c : Config d) (movie : ℕ → Line)
    (start : ∀ k : Fin (6*d+1), movie (k.val/2) k.val = c k)
    (local_rule : ∀ k, k ≤ 6*d → ∀ t, 2*(t+1) ≤ k →
      Four.step (movie t (k-1)).2 (movie (t+1) k) = movie t k)
    (j : ℕ) (hj : j ≤ d) (t : ℕ) (ht : t ≤ 2*d+j) :
    run c j t = movie t (5*d+j) := by
  obtain ⟨v,init,step,seen⟩ := evolution c
  have same (n k i : ℕ) (right : k ≤ 6*d) (depth : k = 2*i+n) :
      v i k = movie i k := by
    induction n using Nat.strong_induction_on generalizing k i with
    | h n ih =>
      by_cases top : i = k/2
      · subst i
        exact (init ⟨k,by omega⟩).trans (start ⟨k,by omega⟩).symm
      rw [← step k i, ← local_rule k right i (by omega),
        ih (n-1) (by omega) (k-1) i (by omega) (by omega),
        ih (n-2) (by omega) k (i+1) right (by omega)]
  exact (seen j t).trans (same (5*d+j-2*t) _ _ (by omega) (by omega))

def combine (p q : Four.State) : Four.State := (p.1 ⊞ q.1,p.2 ⊞ q.2)

def flip (y x : Config d) : Config d := fun k => combine (x k) (y k)

theorem twice (y : Config d) : Function.Involutive (flip y) := by
  have f : ∀ a b : Color, a ⊞ b ⊞ b = a := by decide
  intro x
  funext k
  simp only [flip,combine,f,Prod.mk.eta]

theorem undo_add (a b : Color) (p q : Four.State) :
    Four.undo (a ⊞ b) (combine p q) = combine (Four.undo a p) (Four.undo b q) := by
  have eq : Four.step (a ⊞ b) (combine (Four.undo a p) (Four.undo b q)) =
      combine p q := by
    unfold combine
    rw [step_add,(Four.inverse _ _).2,(Four.inverse _ _).2]
  exact (congrArg (Four.undo (a ⊞ b)) eq.symm).trans (Four.inverse _ _).1

theorem past_add (y x : Config d) (t k : ℕ) :
    past (line (flip y x)) t k =
      combine (past (line x) t k) (past (line y) t k) := by
  induction t generalizing k with
  | zero =>
    simp only [past,line]
    split <;> rfl
  | succ t ih =>
    simp only [past,ih]
    exact undo_add _ _ _ _

theorem launch_add (y x : Config d) :
    launch (flip y x) = flip (launch y) (launch x) :=
  funext fun k => past_add y x (k.val/2) k.val

theorem run_add (y x : Config d) : run (flip y x) = perturb (run x) (run y) := by
  obtain ⟨a,rfl⟩ := (sweep d).surjective y
  obtain ⟨b,rfl⟩ := (sweep d).surjective x
  change run (flip (launch a) (launch b)) = perturb (run (launch b)) (run (launch a))
  rw [← launch_add,run_launch,run_launch,run_launch]
  exact funext fun j => funext fun t => past_add a b t (5*d+j)

theorem flag_add (y x : Config d) (s : Slot d) :
    record run d (flip y x) s = (record run d x s ^^ record run d y s) := by
  have par : ∀ a b : Color, turns (a ⊞ b) = (turns a ^^ turns b) := by decide
  unfold record
  rw [run_add]
  rcases s with t|j|j <;> exact par _ _

theorem law (c : Config d) : Law (flags (run c)) d := (legal _).law

theorem all_commands (d : ℕ) (pos : 0 < d) :
    Function.Surjective (fun c : Config d => record run d c) := by
  intro r
  obtain ⟨x,rfl⟩ := available d r
  obtain ⟨_,w⟩ := x.property.1
  obtain ⟨c,h⟩ := realize pos w
  refine ⟨launch c,?_⟩
  simp only [read,record,population,run_launch]
  funext s
  rcases s with t|j|⟨j,nz⟩ <;>
    simp only [atSlot,flags] <;> rw [h _ (by omega) _ (by omega)]

abbrev Trips (d : ℕ) := OnRoute (fun c : Config d => run c) d

noncomputable instance (d : ℕ) : Fintype (Trips d) := by
  classical
  exact Fintype.ofFinite _

theorem positive (d : ℕ) (pos : 0 < d) : 0 < Fintype.card (Trips d) := by
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp (Trip.positive d pos)
  obtain ⟨x,h⟩ := all_commands d pos (read q.val)
  exact Fintype.card_pos_iff.mpr ⟨⟨x,(same (law x) (actual q.val) q.property).mp h⟩⟩

theorem factor (d : ℕ) (pos : 0 < d) : Nonempty (Config d ≃ Tape d × Trips d) := by
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp (positive d pos)
  exact partition run law flip twice flag_add (all_commands d pos) q

/-- The exact route probability under independent uniform four-letter
states on the simultaneous launch is 2^−(4d+1−⌈d/3⌉). -/
theorem frequency (d : ℕ) (pos : 0 < d) :
    Fintype.card (Config d) = 2^(4*d+1 - (d+2)/3) * Fintype.card (Trips d) := by
  obtain ⟨f⟩ := factor d pos
  rw [Fintype.card_congr f,Fintype.card_prod]
  unfold Tape
  rw [Fintype.card_fun,Fintype.card_bool,slots]

theorem total (d : ℕ) : Fintype.card (Config d) = 16^(6*d+1) := by
  unfold Config Four.State Color
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

end Distinctions.Observer.WitnessTurn.Route.Trip.Cut
