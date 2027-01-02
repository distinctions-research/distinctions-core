module

public import Spacetime.C16Exchange

@[expose] public section

namespace Distinctions.Recursion.C16.Exchange

/- Section 25B. S represents ALL other scalar output information, not necessarily
   finite. Fix ancillary input, including arbitrary scalar program values. -/
theorem reversal_with_arbitrary_scalar_memory {P S : Type*}
    (spare : Spare P) (r : P → P → P) (s : P → P → S)
    (anon : Anonymous r)
    (scalar : ∀ (f : Equiv.Perm P) (p q : P), s (f p) (f q) = s p q)
    (inj : ∀ q : P, Function.Injective (fun p => (r p q, s p q)))
    (p q : P) : r p q = p := by
  classical
  rcases supported spare anon p q with h | h
  · exact h
  by_cases hp : p = q
  · exact h.trans hp.symm
  obtain ⟨z, hz, hq, _⟩ := spare p q q
  have h₁ := scalar (Equiv.swap p z) p q
  have h₂ := anon (Equiv.swap p z) p q
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hp) hq.symm] at h₁
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hp) hq.symm, h,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hp) hq.symm] at h₂
  exact False.elim (hz (inj q (Prod.ext (h₂.trans h.symm) h₁)))

#print axioms reversal_with_arbitrary_scalar_memory
end Distinctions.Recursion.C16.Exchange
