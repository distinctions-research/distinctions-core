module

public import Distinctions.Observer.ReturnCarrierSelection

@[expose] public section

/-!
# A binary readout suffices

All three exchange generators preserve the subspace with exactly one
excitation. On that subspace a deterministic yes on one port leaves
only a single possible output word. Invertibility makes its scalar nonzero.
-/

noncomputable section
namespace Distinctions.Observer.ReturnCarrier
open Complex Real Port

def Port.bit : Port → Word → Bool
  | f, w => w.1
  | s, w => w.2.1
  | t, w => w.2.2

def single (w : Word) : Prop := w = first ∨ w = second ∨ w = third
instance (w : Word) : Decidable (single w) := by unfold single; infer_instance

/-- Mask all but the one-excitation sector. -/
def mask : Gate where
  toFun v w := if single w then v w else 0
  map_add' u v := by
    funext w
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' c v := by
    funext w
    simp only [Pi.smul_apply, RingHom.id_apply]
    split <;> simp
  cont := by
    apply continuous_pi
    intro w
    by_cases h : single w
    · simp only [h, if_true]
      exact continuous_apply w
    · simp only [if_neg h]
      exact continuous_const

theorem mask_symmetric : SymmetricTest mask := by
  refine ⟨?_,?_,?_⟩ <;> unfold Commute SemiconjBy <;> ext v ⟨a,b,c⟩ <;>
    cases a <;> cases b <;> cases c <;> rfl

theorem mask_fixed (i : Port) : mask i.light = i.light := by
  funext ⟨a,b,c⟩
  cases i <;> cases a <;> cases b <;> cases c <;> rfl

def Lit (v : State) (j : Port) : Prop := ∀ w : Word, j.bit w = false → v w = 0

theorem column (l h r x y : ℝ) (i j : Port)
    (yes : Lit (contact l h r x y i.light) j) :
    ∃ z : ℂ, z ≠ 0 ∧ contact l h r x y i.light = z • j.light := by
  let U := contact l h r x y
  have inj : Function.Injective U :=
    ((pulse_injective A l).comp (pulse_injective (angles h x y) 1)).comp (pulse_injective A r)
  have live : U i.light ≠ 0 := by
    intro gone
    have e := inj (show U i.light = U 0 by rw [gone, map_zero])
    have a := congrFun e i.word
    simp [Port.light] at a
  have conserved : mask (U i.light) = U i.light := by
    rw [← ContinuousLinearMap.mul_apply, (respects l h r x y _ mask_symmetric).eq,
      ContinuousLinearMap.mul_apply, mask_fixed]
  have eq : U i.light = U i.light j.word • j.light := by
    funext w
    by_cases same : w = j.word
    · simp [same, Port.light]
    have zero : U i.light w = 0 := by
      by_cases inside : single w
      · apply yes
        rcases inside with rfl | rfl | rfl <;> cases j <;>
          first | rfl | exact False.elim (same rfl)
      · have e := congrFun conserved w
        change (if single w then U i.light w else 0) = _ at e
        exact (if_neg inside).symm.trans e |>.symm
    simp [zero, Port.light, same]
  refine ⟨U i.light j.word, ?_, eq⟩
  intro vanishes
  rw [vanishes, zero_smul] at eq
  exact live eq

end Distinctions.Observer.ReturnCarrier
