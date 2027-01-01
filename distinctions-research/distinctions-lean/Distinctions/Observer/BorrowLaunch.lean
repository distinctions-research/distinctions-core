module

public import Distinctions.Observer.BorrowService

@[expose] public section

/-!
# One reversible launch on the residual and the marks

Keep the two possible residual values as explicit coordinates.
The launcher is a single unitary on the full space. Both launch
branches must leave this coordinate at zero, including when the
initial state is a superposition of both.
-/

noncomputable section
namespace Distinctions.Observer.Borrow

open Module
open scoped InnerProductSpace ComplexConjugate

variable {S E : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Wire (E : Type*) := PiLp 2 (fun _ : Bool => E)

def slotMap (b : Bool) : E →ₗ[ℂ] Wire E where
  toFun x := (WithLp.equiv 2 (Bool → E)).symm (fun i => if i = b then x else 0)
  map_add' x y := by
    ext i
    change (if i = b then x + y else 0) = (if i = b then x else 0) + (if i = b then y else 0)
    split <;> simp
  map_smul' z x := by
    ext i
    change (if i = b then z • x else 0) = z • (if i = b then x else 0)
    split <;> simp

theorem slotMap_apply (b i : Bool) (x : E) : slotMap b x i = if i = b then x else 0 := rfl

def slot (b : Bool) : E →ₗᵢ[ℂ] Wire E := (slotMap b).isometryOfInner (by
  intro x y
  cases b <;> simp [PiLp.inner_apply,Fintype.sum_bool,slotMap_apply])

theorem slot_apply (b i : Bool) (x : E) : slot b x i = if i = b then x else 0 := rfl

theorem separate (x y : E) : ⟪slot false x, slot true y⟫_ℂ = 0 := by
  simp [PiLp.inner_apply,Fintype.sum_bool,slot_apply]

/-- An unchanged flight determines the emitted state uniquely as
the inverse image of the required output under the order-dependent
receiver. This removes the write maps from the specification. -/
def Machine (J : E ≃ₗᵢ[ℂ] E) (A : S ≃ₗᵢ[ℂ] S) (B : S →ₗᵢ[ℂ] E) : Prop :=
  ∃ (L : Wire E ≃ₗᵢ[ℂ] Wire E) (R T : E ≃ₗᵢ[ℂ] E),
    (∀ x, L (slot false (B x)) = slot false (R.symm (B x))) ∧
    (∀ x, L (slot true (B x)) = slot false (T.symm (B x))) ∧
    (∀ x, T (J (R.symm (B x))) = B (A x)) ∧ (∀ x, R (J (T.symm (B x))) = B (A x))

theorem launch [FiniteDimensional ℂ E] (B V W : S →ₗᵢ[ℂ] E)
    (ho : ∀ x y, ⟪V x, W y⟫_ℂ = 0) :
    ∃ L : Wire E ≃ₗᵢ[ℂ] Wire E, (∀ x, L (slot false (B x)) = slot false (V x)) ∧
      (∀ x, L (slot true (B x)) = slot false (W x)) := by
  obtain ⟨F,hf⟩ := coherent ((slot false).comp B) ((slot true).comp B)
    (fun x y => separate (B x) (B y))
  obtain ⟨G,hg⟩ := coherent V W ho
  obtain ⟨L,hl⟩ := complete F ((slot false).comp G)
  refine ⟨L,?_,?_⟩
  · intro x
    simpa [hf,hg,slot_apply] using hl (slot false x)
  · intro x
    simpa [hf,hg,slot_apply] using hl (slot true x)

theorem reversible [FiniteDimensional ℂ E] (J : E ≃ₗᵢ[ℂ] E) (A : S ≃ₗᵢ[ℂ] S)
    (B : S →ₗᵢ[ℂ] E) : Machine J A B ↔ Service J A B := by
  constructor
  · rintro ⟨L,R,T,hl,hr,hv,hw⟩
    refine ⟨R.symm.toLinearIsometry.comp B,T.symm.toLinearIsometry.comp B,R,T,?_,
      fun x => R.apply_symm_apply _,fun x => T.apply_symm_apply _,hv,hw⟩
    intro x y
    have h := L.inner_map_map (slot false (B x)) (slot true (B y))
    rw [hl,hr,LinearIsometry.inner_map_map,separate] at h
    exact h
  · rintro ⟨V,W,R,T,ho,hl,hr,hv,hw⟩
    obtain ⟨L,first,second⟩ := launch B V W ho
    have hV (x) : R.symm (B x) = V x := by rw [← hl,R.symm_apply_apply]
    have hW (x) : T.symm (B x) = W x := by rw [← hr,T.symm_apply_apply]
    exact ⟨L,R,T,fun x => by rw [hV,first],fun x => by rw [hW,second],
      fun x => by rw [hV,hv],fun x => by rw [hW,hw]⟩

end Distinctions.Observer.Borrow
