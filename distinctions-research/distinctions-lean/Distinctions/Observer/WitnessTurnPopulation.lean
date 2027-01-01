module

public import Distinctions.Observer.WitnessTurnRoute
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Uniform counting on the wired trapezoid

A sample point records two colors per site and date. Controls witness
legality. Multiple control extensions give the same sample point.
Outside the trapezoid we always write zeros. No measure on a larger
initial cut enters this count.
-/

namespace Distinctions.Observer.WitnessTurn.Route

local infixl:65 " ⊞ " => add

def Ω (d : ℕ) := {p : Patch // (∃ u, Wired p u d) ∧
    ∀ j t, (d < j ∨ 2*d+j < t) → p j t = (0,0)}

def population (d : ℕ) (x : Ω d) : Patch := x.val

variable {d : ℕ} {p v : Patch} {u a : ℕ → ℕ → Color}

instance (d : ℕ) : Finite (Ω d) := by
  let view : Ω d → (Fin (d+1) → Fin (3*d+1) → Four.State) :=
    fun x j t => population d x j.val t.val
  apply Finite.of_injective view
  intro x y h
  apply Subtype.ext
  funext j t
  by_cases outside : d < j ∨ 2*d+j < t
  · exact (x.property.2 _ _ outside).trans (y.property.2 _ _ outside).symm
  · exact congrFun (congrFun h ⟨j,by omega⟩) ⟨t,by omega⟩

noncomputable instance (d : ℕ) : Fintype (Ω d) := Fintype.ofFinite _

noncomputable instance (d : ℕ) : Fintype (OnRoute (population d) d) := by
  classical
  exact Fintype.ofFinite _

def trim (d : ℕ) (p : Patch) : Patch := fun j t =>
  if d < j ∨ 2*d+j < t then (0,0) else p j t

theorem inside (p : Patch) {j t : ℕ} (hj : j ≤ d) (ht : t ≤ 2*d+j) :
    trim d p j t = p j t := if_neg (by omega)

theorem Wired.trimmed (w : Wired p u d) : Wired (trim d p) u d := by
  constructor
  · intro j hj t ht
    rw [inside p hj ht, inside p hj ht.le]
    exact w.next j hj t ht
  · intro j hj t ht
    rw [inside p hj.le ht.le]
    exact w.link j hj t ht

def point (w : Wired p u d) : Ω d :=
  ⟨trim d p, ⟨u,w.trimmed⟩, fun _ _ h => if_pos h⟩

theorem Invisible.trimmed (i : Invisible v d) : Invisible (trim d v) d := by
  constructor
  · intro t ht
    unfold flags
    rw [inside v (Nat.zero_le d) ht]
    exact i.wait t ht
  · intro j hj
    unfold flags
    rw [inside v hj le_rfl]
    exact i.out j hj
  · intro j hj
    unfold flags
    rw [inside v hj (Nat.zero_le _)]
    exact i.back j hj

theorem trim_word (p : Patch) (d : ℕ) : word (trim d p) d = word p d := by
  unfold word
  rw [inside p le_rfl le_rfl, inside p (t := 2*d) (Nat.zero_le d) le_rfl,
    inside p (Nat.zero_le d) (Nat.zero_le _), inside p le_rfl (Nat.zero_le _)]

/-- Each step respects componentwise XOR, including the incoming control. -/
theorem step_add (u a : Color) (p v : Four.State) :
    Four.step (u ⊞ a) (p.1 ⊞ v.1,p.2 ⊞ v.2) =
    ((Four.step u p).1 ⊞ (Four.step a v).1, (Four.step u p).2 ⊞ (Four.step a v).2) := by
  have med : ∀ x y z r : Color, (x ⊞ y) ⊞ (z ⊞ r) = (x ⊞ z) ⊞ (y ⊞ r) := by decide
  have z : Four.write (u ⊞ a) (p.1 ⊞ v.1) (p.2 ⊞ v.2) =
      Four.write u p.1 p.2 ⊞ Four.write a v.1 v.2 := by
    unfold Four.write
    rw [med p.1 v.1, med]
  unfold Four.step
  dsimp only
  rw [z, swap_add, swap_add, med]

theorem Wired.combine (w : Wired p u d) (s : Wired v a d) :
    Wired (perturb p v) (fun j t => u j t ⊞ a j t) d := by
  constructor
  · intro j hj t ht
    unfold perturb
    rw [step_add, w.next j hj t ht, s.next j hj t ht]
  · intro j hj t ht
    rw [w.link j hj t ht, s.link j hj t ht]
    rfl

/-- Addition within the finite population never needs a choice of controls. -/
def shift (y x : Ω d) : Ω d := by
  refine ⟨perturb x.val y.val, ?_, ?_⟩
  · obtain ⟨u,w⟩ := x.property.1
    obtain ⟨a,s⟩ := y.property.1
    exact ⟨_,w.combine s⟩
  · intro j t h
    unfold perturb
    rw [x.property.2 j t h, y.property.2 j t h]
    rfl

theorem shift_twice (y : Ω d) : Function.Involutive (shift y) := by
  have cancel : ∀ x y : Color, x ⊞ y ⊞ y = x := by decide
  intro x
  apply Subtype.ext
  change perturb (perturb x.val y.val) y.val = x.val
  funext j t
  simp only [perturb, cancel, Prod.mk.eta]

/-- Exactly half of all qualifying wired patches restore the word whenever
a single invisible wired patch changes the word by 11. -/
theorem population_half (w : Wired v u d) (i : Invisible v d) (b : word v d = 3) :
    2 * Fintype.card {x // restored (population d) d x} =
      Fintype.card (OnRoute (population d) d) := by
  apply half (population d) d _ (trim d v) i.trimmed ((trim_word v d).trans b)
    (shift (point w)) (shift_twice _) (fun _ => rfl)
  intro x
  obtain ⟨_,h⟩ := x.property.1
  exact h.law

/-- One legal run through the first three turns suffices for conditioning. -/
theorem population_positive (w : Wired p u d) (q : Qualifies (flags p) d) :
    0 < Fintype.card (OnRoute (population d) d) := by
  apply Fintype.card_pos_iff.mpr
  refine ⟨⟨point w, ?_⟩⟩
  change Qualifies (flags (trim d p)) d
  have same (j t : ℕ) (hj : j ≤ d) (ht : t ≤ 2*d+j) :
      flags (trim d p) j t = flags p j t := by
    unfold flags
    rw [inside p hj ht]
  exact ⟨q.pos, (same d _ le_rfl le_rfl).trans q.launch,
    (same 0 _ (Nat.zero_le _) le_rfl).trans q.left,
    (same 0 _ (Nat.zero_le _) (Nat.zero_le _)).trans q.depart,
    fun t a b => (same 0 t (Nat.zero_le _) b.le).trans (q.wait t a b),
    fun j a b => (same j _ b.le le_rfl).trans (q.out j a b),
    fun j a b => (same j _ b.le (Nat.zero_le _)).trans (q.back j a b)⟩

end Distinctions.Observer.WitnessTurn.Route
