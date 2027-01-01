module

public import Extensions.Communication
public import Extensions.Translates

@[expose] public section

/-! Two-sided finite bound for translation-invariant broadcast tasks.
The cost is measured in message alphabet size. Translation preserves
indistinguishability for both observations and requests. -/
namespace Distinctions.MessageRate
open Communication Finset

variable {X I O Y M : Type} [Fintype X] [DecidableEq X]
variable (V : I → X → O) (D : I → X → Y)

/-- Every code pays the ordinary counting lower bound. -/
theorem lower [Fintype M] (E : X → M) [Nonempty Y]
    (valid : Decodes V D E) (c : ℕ)
    (bound : ∀ f : Finset X, Compatible V D f → f.card ≤ c) :
    Fintype.card X ≤ Fintype.card M * c := by
  classical
  let cell := fun m => univ.filter (fun x => E x = m)
  rw [← card_univ]
  apply count_success E univ cell c
  · exact fun x _ => mem_filter.mpr ⟨mem_univ _,rfl⟩
  · intro m
    apply bound
    have h := (fiber_criterion ..).mp valid m
    simpa [cell] using h

/-- For 2^s inputs, any compatible S of size at least 2^s/k gives a code
with at most (s+1)k messages. -/
theorem upper [Nonempty Y] (S : Finset X) (valid : Compatible V D S)
    (T : X → X ≃ X)
    (view : ∀ x y i r, V i x = V i y → V i (T x r) = V i (T y r))
    (ans : ∀ x y i r, D i (T x r) = D i (T y r) → D i x = D i y)
    (s k : ℕ) (size : Fintype.card X = 2^s) (ratio : Fintype.card X ≤ k*S.card) :
    ∃ E : X → Fin (k*(s+1)), Decodes V D E := by
  obtain ⟨f,hf⟩ := Translates.short_cover S T s k size ratio
  apply Communication.cover (fun i => {x | T x (f i) ∈ S}) _ hf
  intro m x hx y hy i he
  exact ans x y i (f m) (valid _ hx _ hy i (view x y i (f m) he))

end Distinctions.MessageRate
