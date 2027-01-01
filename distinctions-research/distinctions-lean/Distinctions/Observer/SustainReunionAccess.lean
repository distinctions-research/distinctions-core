module

public import Distinctions.Observer.SustainReunionRate
public import Distinctions.Observer.SustainReunionRank

@[expose] public section

/-!
# The audience at the last interior comparison

Fix a response family for the binary equations and one early passing
pattern per mask. Count all first qualifications against each of the
two verdicts received on the prescribed route. Neither the fresh-prefix
count nor the rank formula assumes the pulses are detectable locally.
-/

namespace Distinctions.Observer.Reunion.Decision

open WitnessTurn.Route Fresh

variable {d : ℕ} (E : Mask d → Field) (laws : ∀ m, Response (E m) (pack m) d)

def ticket (d : ℕ) (b : Bool) : Bits d := fun i => if i.val.val = 1 then b else false

/- Exactly those masks reaching the decision and producing this verdict. -/
include laws in
theorem arrived (span : 2 ≤ d) (m : Mask d) (b : Bool) :
    inspect (E m) = ticket d b ↔
      (∀ j, j < d-1 → E m j 0 = false) ∧ E m (d-1) 0 = b := by
  constructor
  · intro eq
    constructor
    · intro j hj
      refine order (laws m).toPrefix (d-2) (by omega) ?_ j (by omega)
      intro i pos le nz
      have h := congrFun eq ⟨⟨d-i,by omega⟩,nz⟩
      simpa only [inspect,ticket,show d-(d-i) = i by omega,
        if_neg (show d-i ≠ 1 by omega)] using h
    · exact congrFun eq ⟨⟨1,by omega⟩,by change 1 % 3 ≠ (0:ℕ); decide⟩
  · rintro ⟨prior,last⟩
    funext i
    obtain ⟨i,nz⟩ := i
    simp only [inspect,ticket]
    split
    · next h => rw [h,last]
    exact prior _ (by omega)

abbrev Reached (E : Mask d → Field) (target : Mask d → Log d) (b : Bool) :=
  (m : Fiber E (ticket d b)) × Pass d (target m.val)

/- A fixed target may depend arbitrarily on the omitted pulses. -/
include laws in
theorem per_verdict (span : 2 ≤ d) (target : Mask d → Log d) (b : Bool) :
    Fintype.card (Mask d × Attempts d) =
      2^(3*d + (d-(d+2)/3)) * Fintype.card (Reached E target b) := by
  have pos : 0 < d := by omega
  let z : Log d := fun _ => false
  have same (r : Log d) : Fintype.card (Pass d r) = Fintype.card (Pass d z) :=
    Nat.eq_of_mul_eq_mul_left (show 0 < 2^(3*d) by exact Nat.pow_pos (by decide))
      ((access d pos r).symm.trans (access d pos z))
  unfold Reached
  rw [Fintype.card_prod,rank E laws (ticket d b),access d pos z,pow_add,Fintype.card_sigma]
  simp only [same,Finset.sum_const,Finset.card_univ]
  change _ = 2^(3*d) * 2^(d-(d+2)/3) * (Fintype.card (Fiber E (ticket d b)) * Fintype.card (Pass d z))
  ac_rfl

include laws in
theorem fair (span : 2 ≤ d) (target : Mask d → Log d) :
    Fintype.card (Reached E target false) = Fintype.card (Reached E target true) :=
  Nat.eq_of_mul_eq_mul_left (show 0 < 2^(3*d + (d-(d+2)/3)) by exact Nat.pow_pos (by decide))
    ((per_verdict E laws span target false).symm.trans (per_verdict E laws span target true))

/- Assuming the interval signature tests, the two equal audiences
separate the two possible parities of the original omissions. -/
include laws in
theorem reads_failure (span : 2 ≤ d) (scale : ∃ n : ℕ, d = 2^n)
    (tests : ∀ m, Tests d (fun j => E m j 0) (pack m))
    (target : Mask d → Log d) (b : Bool) (x : Reached E target b) :
    parity (pack x.1.val) (d-1) = b := by
  have h := (arrived E laws span x.1.val b).mp x.1.property
  exact (verdict (tests _) ((laws _).quiet 0 (by omega)) scale).symm.trans h.2

end Distinctions.Observer.Reunion.Decision
