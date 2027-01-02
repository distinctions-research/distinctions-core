module

public import Spacetime.ExactTransfer
public import Spacetime.MutualContexts
public import Spacetime.ClosedContexts
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# The response of a bit moved between contexts

A bit can be on either rail. Its companion need not be reset. Test the
same transfer with an idle probe at two settings and both values of
the bit. The common background is fixed within each group of four tests
but may differ between banks and between different groups.

The proof uses exact whole-bank transfer. No physical implementation of
the trials, access to independent probes or universal field law follows.
-/

@[expose] public section
noncomputable section
namespace Payload
open Matrix
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Block (ι : Type) := Matrix ι ι ℂ

/-- An isometry commutes with the generator and sends all of the first
bank into the second. Cross terms need not be the same in different trials. -/
def Arrival (A B : Block ι) :=
  ∃ C D V W T : Block ι,
    (fromBlocks 0 W V T)ᴴ * fromBlocks 0 W V T = 1 ∧
    fromBlocks A C D B * fromBlocks 0 W V T =
      fromBlocks 0 W V T * fromBlocks A C D B

theorem second {A B : Block ι} (h : Arrival A B) :
    trace (A^2) = trace (B^2) := by
  obtain ⟨_, _, _, _, _, hu, hc⟩ := h
  obtain ⟨ht, hv, _⟩ := ExactTransfer.complete_swap hu
  rw [ht] at hc
  exact ExactTransfer.power_trace_eq (ExactTransfer.intertwine hc) hv 2

def Test (A A' B : Block ι) :=
  ∃ C D, Arrival C D ∧ Arrival (C+A) (D+A') ∧
    Arrival (C+B) (D+B) ∧ Arrival (C+A+B) (D+A'+B)

theorem cross (C A B : Block ι) :
    trace ((C+A+B)^2) - trace ((C+A)^2) - trace ((C+B)^2) + trace (C^2) =
    2 * trace (A*B) := by
  simp only [pow_two, add_mul, mul_add, trace_add, trace_mul_comm B A]
  ring

theorem response {A A' B : Block ι} (h : Test A A' B) :
    trace (A*B) = trace (A'*B) := by
  obtain ⟨C,D,h₀,h₁,h₂,h₃⟩ := h
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  rw [← cross C, ← cross D A', second h₀, second h₁, second h₂, second h₃]

def Live (A A' : Block ι) := Test A A' A ∧ Test A A' A'

theorem identified {A A' : Block ι} (ha : A.IsHermitian) (ha' : A'.IsHermitian)
    (h : Live A A') : A = A' := by
  apply sub_eq_zero.mp
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [conjTranspose_sub, ha.eq, ha'.eq, sub_mul, mul_sub, mul_sub, trace_sub, trace_sub,
    trace_sub, response h.1, response h.2, sub_self]

/-- Equal compressions admit an explicit unitary exchange with no cross terms. -/
theorem swap (A : Block ι) : Arrival A A := by
  refine ⟨0, 0, 1, 1, 0, ?_, ?_⟩
  · rw [fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [fromBlocks_one]
  · simp [fromBlocks_multiply]

theorem same (A B : Block ι) : Test A A B :=
  ⟨0, 0, swap _, swap _, swap _, swap _⟩

/-- One difference probe suffices if it can be prepared. -/
theorem difference_iff {A A' : Block ι} (ha : A.IsHermitian) (ha' : A'.IsHermitian) :
    Test A A' (A-A') ↔ A = A' := by
  constructor
  · intro t
    apply sub_eq_zero.mp
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [conjTranspose_sub, ha.eq, ha'.eq, sub_mul, trace_sub, response t, sub_self]
  · rintro rfl
    exact same _ _

theorem live_iff {A A' : Block ι} (ha : A.IsHermitian) (ha' : A'.IsHermitian) :
    Live A A' ↔ A = A' := by
  refine ⟨identified ha ha', ?_⟩
  rintro rfl
  exact ⟨same _ _, same _ _⟩

section
open MutualContext
theorem mutual_uniform (f : Nat → Block ι) (hh : ∀ i, (f i).IsHermitian)
    (trials : ∀ (r : Fin 6) (neg : Bool) (mask : Fin 64) (w : Fin 6),
      Live (f (contextId (letters r false) neg mask (src r w.val) (mate (src r w.val))))
        (f (contextId (letters r true) neg mask w.val (src r (mate w.val))))) :
    ∀ i : Fin 52, f i.val = f 0 :=
  every_context f fun r neg mask w => identified (hh _) (hh _) (trials r neg mask w)
end

section
open ClosedContext
theorem closed_uniform (f : Nat → Block ι) (hh : ∀ i, (f i).IsHermitian)
    (trials : ∀ (r : Fin 6) (neg : Bool) (mask : Fin 64) (w : Fin 6),
      Live (f (contextId (letters r false) neg mask (src r w.val) (mate (src r w.val))))
        (f (contextId (letters r true) neg mask w.val (src r (mate w.val))))) :
    ∀ i : Fin 52, f i.val = f 0 :=
  every_context f fun r neg mask w => identified (hh _) (hh _) (trials r neg mask w)
end

end Payload
