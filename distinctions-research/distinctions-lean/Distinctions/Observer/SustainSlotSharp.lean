module

public import Distinctions.Observer.SustainSlotBias

@[expose] public section

/-!
# Sharpness and a surviving pair

A trivial phase defeats interchange extraction on that cut. If the same
pair type has trivial phase everywhere, the two marks on each gap of
the other type have a fixed sum.
-/

namespace Distinctions.Observer.SustainSlot

variable {n : ℕ} {K A : Type*} [Field K] [Ring A]

theorem off_pair_left (k : Cut n) (b : Bool) :
    swapPair k (!b) (k.left,b) = (k.left,b) := by
  have ne : orient k.left b ≠ orient k.left (!b) := by
    unfold orient
    split <;> cases b <;> decide
  exact if_neg ne

theorem off_pair_right (k : Cut n) (b : Bool) :
    swapPair k (!b) (k.right,!b) = (k.right,!b) := by
  have ne : orient k.left b ≠ orient k.left (!b) := by
    unfold orient
    split <;> cases b <;> decide
  have eq : stripe (k.right,!b) = orient k.left b := by
    rw [← turn_left k b, turn_stripe]
    rfl
  rw [swapPair, eq, if_neg ne]

theorem other_left {k u : Cut n} (h : k ≠ u) (b : Bool) :
    swapPair u b (k.left,b) = (k.left,b) := by
  have ne : k.left ≠ u.left := by
    intro e
    apply h
    cases k with
    | mk a c x =>
      cases u with
      | mk a' c' y =>
        change a = a' at e
        subst a'
        have eq : c = c' := Fin.ext (x.trans y.symm)
        subst c'
        rfl
  by_cases eq : k.left = u.right
  · rw [eq]
    simpa using off_pair_right u (!b)
  rw [swapPair]
  split
  · exact turn_elsewhere u ne eq
  · rfl

theorem other_right {k u : Cut n} (h : k ≠ u) (b : Bool) :
    swapPair u b (k.right,!b) = (k.right,!b) := by
  have ne : k.right ≠ u.right := by
    intro e
    apply h
    cases k with
    | mk a c x =>
      cases u with
      | mk a' c' y =>
        change c = c' at e
        subst c'
        have eq : a = a' := Fin.ext (by omega)
        subst a'
        rfl
  by_cases eq : k.right = u.left
  · rw [eq]
    simpa using off_pair_left u (!b)
  rw [swapPair]
  split
  · exact turn_elsewhere u eq ne
  · rfl

variable [Algebra K A]

theorem trivial_phase (H F : A) : Commute H (factor (1 : K) F) := by
  change H * _ = _ * H
  rw [factor, sub_self, zero_smul, add_zero, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

namespace Line

variable (L : Line n K A)

theorem fixed_if_trivial (k : Cut n) (b : Bool) (idle : L.phase k (!b) = 1)
    {H : A} (activePair : Commute H (L.gate k b)) :
    Commute H (L.passage k) := by
  unfold passage crossing
  cases b
  · change L.phase k true = 1 at idle
    rw [idle]
    exact (trivial_phase _ _).mul_right (preserves_factor activePair _)
  · change L.phase k false = 1 at idle
    rw [idle]
    exact (preserves_factor activePair _).mul_right (trivial_phase _ _)

/-- A mark in a pair with phase one cannot commute with simultaneous interchange
if its two positions are distinguishable. -/
theorem extraction_fails (inj : Function.Injective L.mark) (k : Cut n) (b : Bool)
    (idle : L.phase k b = 1) :
    ∃ H, Commute H (L.passage k) ∧ ¬ Commute H (L.gate k true * L.gate k false) := by
  let v : Slot n := (k.left,b)
  have quiet : Commute (L.mark v) (L.gate k (!b)) := by
    have h := L.moves k (!b) (k.left,b)
    rw [off_pair_left] at h
    exact h.symm
  refine ⟨L.mark v,L.fixed_if_trivial k (!b) (by rwa [Bool.not_not]) quiet,fun com => ?_⟩
  have eq := com.eq.trans (L.both_move k v)
  have e := congrArg (fun x => x * (L.gate k true * L.gate k false)) eq
  simp only [mul_assoc _ (L.gate k true * L.gate k false) _, L.both_square, mul_one] at e
  have moved := inj e
  rw [show v = (k.left,b) from rfl, turn_left] at moved
  have same : k.left = k.right := congrArg Prod.fst moved
  have := k.adjacent
  omega

variable [CharZero K]

theorem extraction_iff (inj : Function.Injective L.mark) (k : Cut n) :
    (∀ H, Commute H (L.passage k) → Commute H (L.gate k true * L.gate k false)) ↔
      ∀ b, L.phase k b ≠ 1 := by
  constructor
  · intro all b idle
    obtain ⟨H, fixed, no⟩ := L.extraction_fails inj k b idle
    exact no (all H fixed)
  · intro active H fixed
    exact interchange (L.square k _) (L.square k _) (L.disjoint k) (L.nonzero k _)
      (L.nonzero k _) (active _) (active _) fixed

/-- A gap and the side of its left endpoint select two marks. -/
def pairSum (k : Cut n) (b : Bool) : A := L.mark (k.left,b) + L.mark (k.right,!b)

omit [CharZero K] in
theorem fixed_pair (b : Bool) (idle : ∀ u, L.phase u (!b) = 1) (k : Cut n) :
    L.Fixed (L.pairSum k b) := by
  intro u
  apply L.fixed_if_trivial u b (idle u)
  apply Commute.symm
  change L.gate u b * _ = _ * L.gate u b
  rw [pairSum, mul_add, L.moves, L.moves, add_mul]
  by_cases e : k = u
  · subst u
    rw [swapPair_left, swapPair_right, add_comm]
  · rw [other_left e, other_right e]

end Line
end Distinctions.Observer.SustainSlot
