module

public import Distinctions.Observer.ReturnCarrierPorts

@[expose] public section

/-!
# Two observations of one moving contact

If the same ordered transfer is seen at two offsets, subtracting the
two input-output laws also gives a law for the reflected input. This
replaces analytic continuation for the selection of the two ports.
-/

noncomputable section
namespace Distinctions.Observer.ReturnCarrier
open Complex Real

inductive Port | f | s | t
  deriving DecidableEq

open Port

def Port.word : Port → Word
  | f => first
  | s => second
  | t => third

def Port.light (i : Port) : State := fun w => if w = i.word then 1 else 0

def Port.next : Port → Port
  | f => s
  | s => f
  | t => t

theorem flip_light (i : Port) : A i.light = i.next.light := by
  funext ⟨a,b,c⟩
  cases i <;> cases a <;> cases b <;> cases c <;> rfl

theorem equal_illumination (i : Port) : K i.light = f.light + s.light + t.light := by
  funext ⟨a,b,c⟩
  rw [symmetrize]
  cases i <;> cases a <;> cases b <;> cases c <;>
    norm_num [Port.light, Port.word, first, second, third]

theorem shift_partner {U : Gate} {x y : State} {d : ℝ}
    (gap : Real.sin d ≠ 0)
    (firstRead : U x = y)
    (otherRead : U (pulse A (-d) x) = pulse A (-d) y) :
    U (A x) = A y := by
  rw [turn swap_twice] at otherRead
  let c := (Real.cos d : ℂ)
  let b := (Real.sin d : ℂ) * I
  change U (c • x + b • A x) = c • y + b • A y at otherRead
  rw [map_add, map_smul, map_smul, firstRead] at otherRead
  exact smul_right_injective State (mul_ne_zero (ofReal_ne_zero.mpr gap) I_ne_zero)
    (add_left_cancel otherRead)

/-- Every observed transfer has a unique common scalar: it is read
from the uniform sum of the three one-excitation inputs. -/
theorem same_scalar {U : Gate} (comm : Commute K U) (i j : Port)
    {z : ℂ} (test : U i.light = z • j.light) :
    U (f.light + s.light + t.light) = z • (f.light + s.light + t.light) := by
  conv_lhs => rw [← equal_illumination i, ← ContinuousLinearMap.mul_apply, comm.symm.eq,
    ContinuousLinearMap.mul_apply, test, map_smul, equal_illumination]

/-- It suffices to observe one ordered transfer at two offsets. The
interaction must commute with K and have no kernel. The phases of
the two measured columns need not be specified in advance. -/
theorem two_offsets {U : Gate} (comm : Commute K U) (inj : Function.Injective U)
    (i j : Port) (diff : i ≠ j) {d : ℝ} (gap : Real.sin d ≠ 0)
    {z w : ℂ} (live : z ≠ 0) (read : U i.light = z • j.light)
    (again : pulse A d (U (pulse A (-d) i.light)) = w • j.light) :
    j = i.next ∧ w = z ∧ ∀ k : Port, U k.light = z • k.next.light := by
  let S := f.light + s.light + t.light
  have scalar : U S = z • S := same_scalar comm i j read
  have undo : pulse A (-d) (pulse A d (U (pulse A (-d) i.light))) = U (pulse A (-d) i.light) := by
    rw [← ContinuousLinearMap.mul_apply, pulse_undo]; rfl
  rw [again, map_smul] at undo
  have p : Commute K (pulse A (-d)) := (withA.smul_right _).exp_right ℂ
  have eq : w = z := by
    have e := congrArg K undo
    rw [map_smul, ← ContinuousLinearMap.mul_apply, p.eq, ContinuousLinearMap.mul_apply,
      equal_illumination, ← ContinuousLinearMap.mul_apply, comm.eq,
      ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply K _ i.light, p.eq,
      ContinuousLinearMap.mul_apply, equal_illumination] at e
    have fixed (V : Gate) (c : ℂ) (vh : V S = c • S) :
        V (pulse A (-d) S) = c • pulse A (-d) S := by
      rw [turn swap_twice]
      have inv : A S = S := by
        unfold S
        rw [map_add, map_add, flip_light, flip_light, flip_light]
        change s.light + f.light + t.light = _
        rw [add_comm s.light]
      let a := (Real.cos d : ℂ)
      let b := (Real.sin d : ℂ) * I
      change V (a • S + b • A S) = c • (a • S + b • A S)
      rw [inv, map_add, map_smul, map_smul, vh]
      module
    change w • pulse A (-d) S = U (pulse A (-d) S) at e
    rw [fixed U z scalar] at e
    have e' := congrArg (fun v : State => pulse A d v) e
    dsimp only at e'
    rw [map_smul, map_smul, ← ContinuousLinearMap.mul_apply, ← pulse_add, add_neg_cancel,
      pulse_zero] at e'
    have h := congrFun e' first
    change w * (1+0+0) = z * (1+0+0) at h
    simpa using h
  subst w
  have next : U i.next.light = z • j.next.light := by
    have other := shift_partner gap read (by rw [map_smul]; exact undo.symm)
    rw [flip_light, map_smul, flip_light] at other
    exact other
  have chosen : j = i.next := by
    have fixed : i.next = i ↔ j.next = j := by
      constructor
      · intro hi
        rw [hi, read] at next
        have e := smul_right_injective State live next
        cases j <;> first | rfl | simpa [Port.light,Port.word,Port.next,first,second] using congrFun e first
      · intro hj
        rw [hj, ← read] at next
        have e := inj next
        cases i <;> first | rfl | simpa [Port.light,Port.word,Port.next,first,second] using congrFun e first
    cases i <;> cases j <;> simp_all only [Port.next, ne_eq, not_true_eq_false,
      not_false_eq_true, reduceCtorEq, false_iff, true_iff]
  subst j
  refine ⟨rfl,rfl,?_⟩
  have pair : U f.light = z • s.light ∧ U s.light = z • f.light := by
    cases i
    · exact ⟨read,next⟩
    · exact ⟨next,read⟩
    · exact (diff rfl).elim
  unfold S at scalar
  rw [map_add, map_add, pair.1, pair.2, smul_add, smul_add, add_comm (z • s.light)] at scalar
  rintro (_|_|_)
  · exact pair.1
  · exact pair.2
  · exact add_left_cancel scalar

end Distinctions.Observer.ReturnCarrier
