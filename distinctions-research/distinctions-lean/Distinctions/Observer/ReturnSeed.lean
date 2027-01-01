module

public import Distinctions.Observer.ReturnWord
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Overlapping questions are still independent

Keep the first three letters of an encounter word. Each four-letter
parity then determines exactly one more letter. In these coordinates
a prepared bank can treat all the test parities as independent coins.
-/

noncomputable section
namespace Distinctions.Observer.ReturnPath

variable {K : ℕ}

def coordinates (x : Word K) : (Fin 3 → Bool) × (Fin K → Bool) :=
  (fun j => x ⟨j.val, by omega⟩, fun i => challenge i x)

theorem recover : Function.Injective (coordinates (K := K)) := by
  intro x y eq
  have seed := congrArg Prod.fst eq
  have par := congrArg Prod.snd eq
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases small : j.val < 3
    · exact congrFun seed ⟨j.val,small⟩
    let i : Fin K := ⟨j.val-3,by omega⟩
    have step : challenge i x = challenge i y := congrFun par i
    have last : slot i 3 = j := by
      apply Fin.ext
      change j.val - 3 + 3 = j.val
      omega
    have lt (a : Fin 4) (ha : a.val < 3) : slot i a < j := by
      change j.val - 3 + a.val < j.val
      omega
    unfold challenge past future at step
    rw [last, ih _ (lt 0 (by decide)), ih _ (lt 1 (by decide)),
      ih _ (lt 2 (by decide))] at step
    simpa using step

theorem bijective (K : ℕ) : Function.Bijective (coordinates (K := K)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨recover, ?_⟩
  simp [Word,Fintype.card_prod,Fintype.card_fun,pow_add,mul_comm]

/-- The reversible four-contact cell. Its middle value is the report. -/
def bank (x : Word K) (a : Fin K → Bool) (i : Fin K) := a i ^^ past i x

theorem ending (x : Word K) (a : Fin K → Bool) (i : Fin K) :
    (bank x a i ^^ future i x) = (a i ^^ challenge i x) := by
  simp [bank,challenge,Bool.xor_assoc]

theorem valid_bank (x : Word K) (a : Fin K → Bool)
    (support : ∀ i, challenge i x = false → a i = false) (i : Fin K) :
    bank x a i = past i x ∨ bank x a i = future i x := by
  have h := support i
  unfold bank
  unfold challenge at h
  revert h
  cases a i <;> cases past i x <;> cases future i x <;> decide

end Distinctions.Observer.ReturnPath
