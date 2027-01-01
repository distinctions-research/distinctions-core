module

public import Distinctions.Observer.ReturnEchoDecode
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# Turning the schedule into reversible local gates

On a fixed value of the visible controls, the prior register and the
next register together with its outgoing packet distinguish exactly
the same inputs. The resulting bijection of reachable states extends
to a permutation of the entire finite register, including states with
a nonblank incoming packet.
-/

namespace Distinctions.Observer.ReturnEcho

/-- Equality of the two induced partitions is the complete obstruction
to changing one finite readout to another by a permutation. -/
theorem reversible {X Y : Type*} [Finite Y] (f g : X → Y)
    (same : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ p : Equiv.Perm Y, ∀ x, p (f x) = g x := by
  classical
  let rep : Set.range f → X := fun z => z.property.choose
  have atRep (z : Set.range f) : f (rep z) = z.val := z.property.choose_spec
  let lift := fun z => g (rep z)
  have inj : Function.Injective lift := by
    intro u v h
    apply Subtype.ext
    rw [← atRep u,← atRep v]
    exact (same _ _).mpr h
  let e := Equiv.ofInjective lift inj
  refine ⟨e.extendSubtype,fun x => ?_⟩
  have hx : f x ∈ Set.range f := ⟨x,rfl⟩
  rw [e.extendSubtype_apply_of_mem _ hx]
  exact (same _ _).mp (atRep ⟨f x,hx⟩)

open Finset
variable {ι : Type*} [DecidableEq ι]

/-- Encode the contents of an occupied set in a fixed-width register.
Out-of-capacity calls are disallowed by the circuit theorem. -/
noncomputable def encode (S : Finset ι) (m : ℕ) (x : ι → Bool) : Bits m :=
  if S = ∅ then fun _ => false else
  if h : S.card ≤ m then
    let e := (Function.Embedding.nonempty_of_card_le
      (α := ↥S → Bool) (β := Bits m) (by
        simp only [Bits,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Fintype.card_bool]
        exact Nat.pow_le_pow_right (by decide) h)).some
    e (fun i => x i)
  else fun _ => false

theorem encode_eq {S : Finset ι} {m : ℕ} (fits : S.card ≤ m) (x y : ι → Bool) :
    encode S m x = encode S m y ↔ ∀ i ∈ S, x i = y i := by
  by_cases hS : S = ∅
  · simp [hS,encode]
  simp only [encode, if_neg hS, dif_pos fits, EmbeddingLike.apply_eq_iff_eq]
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun i => h i i.property⟩

/-- Gate synthesis given an exact account of which unobserved records
must cross the step. The gate depends only on the specified controls. -/
theorem gate {A B O V : Finset ι} {m q : ℕ}
    (ha : A.card ≤ m) (hb : B.card ≤ m) (ho : O.card ≤ q)
    (flow : ∀ i ∉ V, i ∈ A ↔ i ∈ B ∨ i ∈ O)
    (v : ↥V → Bool) :
    ∃ p : Equiv.Perm (Bits m × Bits q), ∀ x : ι → Bool,
      (∀ i : ↥V, x i = v i) →
      p (encode A m x, fun _ => false) = (encode B m x, encode O q x) := by
  let W := {x : ι → Bool // ∀ i : ↥V, x i = v i}
  let f : W → Bits m × Bits q := fun x => (encode A m x.val, fun _ => false)
  let g : W → Bits m × Bits q := fun x => (encode B m x.val, encode O q x.val)
  have same : ∀ x y, f x = f y ↔ g x = g y := by
    intro x y
    have shared (i : ι) (hi : i ∈ V) : x.val i = y.val i :=
      (x.property ⟨i,hi⟩).trans (y.property ⟨i,hi⟩).symm
    simp only [f,g,Prod.mk.injEq, and_true, encode_eq ha,encode_eq hb,encode_eq ho]
    constructor
    · intro eq
      have both : ∀ i, i ∈ B ∨ i ∈ O → x.val i = y.val i := by
        intro i hi
        by_cases hv : i ∈ V
        · exact shared i hv
        exact eq i ((flow i hv).mpr hi)
      exact ⟨fun i h => both i (Or.inl h),fun i h => both i (Or.inr h)⟩
    · rintro ⟨b,o⟩ i hi
      by_cases hv : i ∈ V
      · exact shared i hv
      exact ((flow i hv).mp hi).elim (b i) (o i)
  obtain ⟨p,hp⟩ := reversible f g same
  exact ⟨p,fun x h => hp ⟨x,h⟩⟩

end Distinctions.Observer.ReturnEcho
