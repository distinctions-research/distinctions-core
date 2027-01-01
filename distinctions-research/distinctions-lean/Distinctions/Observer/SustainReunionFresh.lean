module

public import Distinctions.Observer.SustainTripLaunch

@[expose] public section

/-!
# Fresh choices on the first 3d visits of the next trip

We take one cut spanning two consecutive trips. The first window begins
at the initial depth. A perturbation of this same cut keeps the entire
first window fixed and assigns arbitrary colors at the early encounters
of the second. At each date one new control sets a reading in whichever
column is being tested. The intervening updates are permutations of
this control.
-/

namespace Distinctions.Observer.Reunion.Fresh

open WitnessTurn WitnessTurn.Route WitnessTurn.Route.Trip.Cut

abbrev Supply (d : ℕ) := Config (2*d)
abbrev Log (d : ℕ) := Fin (3*d) → Bool

variable {d : ℕ}

/-- The second wait is at physical column 11d. Its first arrival is at
age 2d, and its departure at age zero. The proposed first 3d readings
are indexed here by decreasing age. -/
def site (d t : ℕ) := t - 2*d

noncomputable def old (c : Supply d) : Patch := fun j t => run c (d+j) (3*d+t)

noncomputable def early (c : Supply d) : Log d := fun t =>
  flags (run c) (d+site d t.val) t.val

/-- One layer, starting from the past and updating from the left. -/
def layer (r : Line) (u : Color) : Line
  | 0 => Four.step u (r 0)
  | j+1 => Four.step (layer r u j).2 (r (j+1))

theorem layer_injective (r : Line) (j : ℕ) :
    Function.Injective (fun u => (layer r u j).2) := by
  have step (p : Four.State) : Function.Injective (fun u => (Four.step u p).2) := by
    have cancel : ∀ x y z : Color, add x y = add x z → y = z := by decide
    exact fun _ _ e => cancel (add p.1 p.2) _ _ e
  induction j with
  | zero => exact step _
  | succ j ih => exact (step _).comp ih

theorem color_injective (r : Line) (j : ℕ) :
    Function.Injective (fun u => (layer r u j).1) := by
  have step (p : Four.State) : Function.Injective (fun u => (Four.step u p).1) := by
    have cancel : ∀ x y z : Color, add x y = add x z → y = z := by decide
    intro a b h
    have c := cancel (S p.1) _ _ h
    have e := congrArg S c
    rw [swap_twice,swap_twice] at e
    exact cancel (add p.1 p.2) _ _ e
  cases j with
  | zero => exact step _
  | succ j => exact (step _).comp (layer_injective r j)

/-- Prescribe the first 3d comparison colors. All columns remain blank
at older dates, including the whole shared returning slope. -/
theorem paint (d : ℕ) (y : Fin (3*d) → Color) :
    ∃ (p : Patch) (u : ℕ → Color),
      (∀ t, p 0 t = Four.step (u t) (p 0 (t+1))) ∧
      (∀ j t, p (j+1) t = Four.step (p j t).2 (p (j+1) (t+1))) ∧
      (∀ j t, 3*d ≤ t → p j t = (0,0)) ∧
      ∀ t : Fin (3*d), (p (site d t.val) t.val).1 = y t := by
  choose pick hit using fun (r : Line) (j : ℕ) =>
    (Finite.injective_iff_bijective.mp (color_injective r j)).surjective
  let build : ℕ → Line := Nat.rec (fun _ => (0,0)) (fun n r =>
    if h : n < 3*d then layer r (pick r (site d (3*d-(n+1))) (y ⟨3*d-(n+1),by omega⟩))
    else r)
  let p : Patch := fun j t => build (3*d-t) j
  let u : ℕ → Color := fun t =>
    if h : t < 3*d then pick (build (3*d-(t+1))) (site d t) (y ⟨t,h⟩) else 0
  have zero (j t : ℕ) (le : 3*d ≤ t) : p j t = (0,0) := by
    unfold p
    rw [Nat.sub_eq_zero_of_le le]
    rfl
  have first (t : ℕ) (lt : t < 3*d) : build (3*d-t) = layer (build (3*d-(t+1))) (u t) := by
    rw [show 3*d-t = 3*d-(t+1)+1 by omega]
    unfold u
    rw [dif_pos lt]
    change (if h : 3*d-(t+1) < 3*d then _ else _) = _
    rw [dif_pos (by omega)]
    simp only [show 3*d-(3*d-(t+1)+1) = t by omega]
    rfl
  refine ⟨p,u,?_,?_,zero,?_⟩
  · intro t
    by_cases lt : t < 3*d
    · unfold p
      rw [first t lt]
      rfl
    rw [zero _ _ (by omega),zero _ _ (by omega)]
    unfold u
    rw [dif_neg lt]
    rfl
  · intro j t
    by_cases lt : t < 3*d
    · unfold p
      rw [first t lt]
      rfl
    rw [zero _ _ (by omega),zero _ _ (by omega),zero _ _ (by omega)]
    rfl
  · intro t
    unfold p
    rw [first t.val t.isLt]
    unfold u
    rw [dif_pos t.isLt]
    exact hit _ _ _

/-- Supply the required input stream by genuine left columns and set the
final diagonal to the prescribed states on all columns of the route. -/
theorem embed (pos : 0 < d) {p : Patch} {u : ℕ → Color}
    (first : ∀ t, p 0 t = Four.step (u t) (p 0 (t+1)))
    (next : ∀ j t, p (j+1) t = Four.step (p j t).2 (p (j+1) (t+1))) :
    ∃ c : Supply d, ∀ t, t ≤ 6*d → ∀ j, j ≤ d → run c (d+j) t = p j t := by
  obtain ⟨x,h⟩ := supply (11*d-1) u
  let c : Supply d := fun i => if i.val < 11*d then x i.val else p (i.val-11*d) 0
  have left (t : ℕ) (ht : t ≤ 6*d) : (past (line c) t (11*d-1)).2 = u t := by
    rw [agree (x := line c) (y := x) (k := 11*d-1) ?_ t]
    · exact h t (by omega)
    intro i hi
    rw [line,dif_pos (show i < 6*(2*d)+1 by omega)]
    exact if_pos (by dsimp; omega)
  refine ⟨launch c,?_⟩
  rw [run_launch]
  intro t ht j hj
  unfold watch
  rw [show 5*(2*d)+(d+j) = 11*d+j by omega]
  induction t generalizing j with
  | zero =>
    change line c (11*d+j) = p j 0
    rw [line,dif_pos (show 11*d+j < 6*(2*d)+1 by omega)]
    simp only [c,if_neg (show ¬ 11*d+j < 11*d by omega),Nat.add_sub_cancel_left]
  | succ t ih =>
    simp only [past]
    rw [ih (by omega) j hj]
    cases j with
    | zero =>
      rw [Nat.add_zero,left t (by omega),first t,(Four.inverse _ _).1]
    | succ j =>
      rw [show 11*d+(j+1)-1 = 11*d+j by omega,ih (by omega) j (by omega),
        next j t,(Four.inverse _ _).1]

theorem fresh_colors (pos : 0 < d) (r : Fin (3*d) → Color) :
    ∃ c : Supply d,
      (∀ j, j ≤ d → ∀ t, t ≤ 2*d+j → old c j t = (0,0)) ∧
      ∀ t : Fin (3*d), (run c (d+site d t.val) t.val).1 = r t := by
  obtain ⟨p,u,a,b,z,y⟩ := paint d r
  obtain ⟨c,h⟩ := embed pos a b
  refine ⟨c,?_,?_⟩
  · intro j hj t ht
    exact (h _ (by omega) j hj).trans (z _ _ (by omega))
  · intro t
    rw [h _ (by omega) _ (by unfold site; omega),y]

end Distinctions.Observer.Reunion.Fresh
