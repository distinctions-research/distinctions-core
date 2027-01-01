module

public import Distinctions.Observer.SustainTripLaunch
public import Distinctions.Observer.WitnessTurnResult

@[expose] public section

/-!
# A return test on the same cut that selected the trip

The two entries of a job can themselves carry an arbitrary reference.
For the test take the unnormalised Bell vector |00⟩ + |11⟩. Its overlap
with the final vector has absolute value two on exact restoration and
zero on failure. All coefficients of this particular test are integers.
-/

namespace Distinctions.Observer.WitnessTurn.Route.Trip.Cut

local infixl:65 " ⊞ " => add

variable {d : ℕ}

theorem final_turn (q : Trips d) : turns (run q.val d 0).1 = true :=
  fourth (law q.val) q.property

/-- Change only the initial cut. Every qualifying trip stays on the same
itinerary under the change, and the word changes by 11. -/
theorem toggle (d : ℕ) (pos : 0 < d) (off : ¬ Dyadic d) :
    ∃ c : Config d, Invisible (run c) d ∧ word (run c) d = 3 := by
  obtain ⟨v,_,w,i,b⟩ := toggle_exists d pos off
  obtain ⟨c,h⟩ := realize pos w
  refine ⟨launch c,?_⟩
  rw [run_launch]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro t ht
    unfold flags
    rw [h 0 (Nat.zero_le _) t ht]
    exact i.wait t ht
  · intro j hj
    unfold flags
    rw [h j hj _ le_rfl]
    exact i.out j hj
  · intro j hj
    unfold flags
    rw [h j hj _ (Nat.zero_le _)]
    exact i.back j hj
  · unfold word
    rw [h d le_rfl _ le_rfl,h 0 (Nat.zero_le _) (2*d) le_rfl,
      h 0 (Nat.zero_le _) 0 (Nat.zero_le _),h d le_rfl 0 (Nat.zero_le _)]
    exact b

abbrev Returns (d : ℕ) := {q : Trips d // restored run d q}

theorem split (d : ℕ) (pos : 0 < d) (off : ¬ Dyadic d) :
    2 * Fintype.card (Returns d) = Fintype.card (Trips d) := by
  obtain ⟨c,i,b⟩ := toggle d pos off
  exact half run d law _ i b (flip c) (twice c) (run_add c)

theorem closes (on : Dyadic d) (q : Trips d) : restored run d q := by
  obtain ⟨n,e⟩ := on
  exact Echo.zero_word (legal ((sweep d).symm q.val)) n e

section Reference

variable {V : Type} [InvolutiveNeg V]

noncomputable def output (q : Trips d) (x : V × V) :=
  let p := run q.val
  Echo.imprint (p d 0).1 (Echo.imprint (p 0 0).1
    (Echo.imprint (p 0 (2*d)).1 (Echo.imprint (p d (2*d+d)).1 x)))

/-- The same four encounters act either as a global sign or as the
signed exchange of the amplitudes. -/
theorem action (q : Trips d) (x : V × V) :
    (restored run d q ∧ (output q x = x ∨ output q x = -x)) ∨
    (¬restored run d q ∧ (output q x = (x.2,-x.1) ∨ output q x = (-x.2,x.1))) := by
  have rule (a b c z : Color) (ha : turns a) (hb : turns b)
      (hc : turns c) (hz : turns z) :
      let y := Echo.imprint z (Echo.imprint c (Echo.imprint b (Echo.imprint a x)))
      ((a ⊞ b) ⊞ (c ⊞ z) = 0 ∧ (y = x ∨ y = -x)) ∨
      ((a ⊞ b) ⊞ (c ⊞ z) ≠ 0 ∧ (y = (x.2,-x.1) ∨ y = (-x.2,x.1))) := by
    have one : ∀ t, turns t → t = 1 ∨ t = 2 := by decide
    rcases x with ⟨u,v⟩
    rcases one a ha with rfl|rfl <;> rcases one b hb with rfl|rfl <;>
      rcases one c hc with rfl|rfl <;> rcases one z hz with rfl|rfl
    all_goals
      simp [Echo.imprint,show (1:Color) ⊞ 1 = 0 from rfl, show (2:Color) ⊞ 2 = 0 from rfl,
        show (1:Color) ⊞ 2 = 3 from rfl, show (2:Color) ⊞ 1 = 3 from rfl,
        show (3:Color) ⊞ 3 = 0 from rfl, show (0:Color) ⊞ 0 = 0 from rfl,
        show (0:Color) ⊞ 3 = 3 from rfl, show (3:Color) ⊞ 0 = 3 from rfl]
  exact rule _ _ _ _ q.property.launch q.property.left q.property.depart (final_turn q)

theorem exact_job (on : Dyadic d) (q : Trips d) (x : V × V) :
    output q x = x ∨ output q x = -x :=
  ((action q x).resolve_right (fun h => h.1 (closes on q))).2

end Reference

abbrev Vector := (ℤ × ℤ) × (ℤ × ℤ)
def bell : Vector := ((1,0),(0,1))

def overlap (x : Vector) : ℤ := x.1.1 + x.2.2

theorem reference (q : Trips d) :
    (restored run d q ∧ (overlap (output q bell) = 2 ∨ overlap (output q bell) = -2)) ∨
    (¬restored run d q ∧ overlap (output q bell) = 0) := by
  rcases action q bell with ⟨a,h|h⟩|⟨a,h|h⟩
  · exact Or.inl ⟨a,Or.inl (by rw [h]; rfl)⟩
  · exact Or.inl ⟨a,Or.inr (by rw [h]; rfl)⟩
  · exact Or.inr ⟨a,by rw [h]; rfl⟩
  · exact Or.inr ⟨a,by rw [h]; rfl⟩

theorem passes_iff (q : Trips d) :
    overlap (output q bell) ≠ 0 ↔ restored run d q := by
  rcases reference q with ⟨a,h|h⟩|⟨a,h⟩ <;> simp [a,h]

/-- All counts use a single finite sample, the independent assignments at
the first cut. The route is selected by the first three turns and straights. -/
theorem experiment (d : ℕ) (pos : 0 < d) :
    0 < Fintype.card (Trips d) ∧
    16^(6*d+1) = 2^(4*d+1-(d+2)/3) * Fintype.card (Trips d) ∧
    (∀ q : Trips d, turns (run q.val d 0).1 = true) ∧
    (∀ q : Trips d, overlap (output q bell) ≠ 0 ↔ restored run d q) ∧
    (Dyadic d → ∀ q : Trips d, restored run d q) ∧
    (¬ Dyadic d → 2 * Fintype.card (Returns d) = Fintype.card (Trips d)) :=
  ⟨positive d pos,(total d).symm.trans (frequency d pos),final_turn,passes_iff,closes,split d pos⟩

end Distinctions.Observer.WitnessTurn.Route.Trip.Cut
