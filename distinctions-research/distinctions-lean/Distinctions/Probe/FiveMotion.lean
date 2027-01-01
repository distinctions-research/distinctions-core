module

public import Distinctions.Probe.FiveReturn
public import Distinctions.Probe.Quartic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# A reversible quartic probe of exact insertion rank five

Coordinates are a blank, an unused spectator and two equally sized
classes of labels. The generator J pairs the blank with the distinguished
even label, the spectator with the distinguished odd label, and every
remaining even label with its odd counterpart. Histories may be arbitrary
energy-preserving linear equivalences, before and after the insertion.
-/

noncomputable section
namespace Distinctions.Probe.Five
open Quartic Real Filter Topology

abbrev State (I : Type) := (ℝ × ℝ) × (I → ℝ) × (I → ℝ)
abbrev Move (I : Type) := State I ≃ₗ[ℝ] State I

variable {I : Type} [Zero I] [DecidableEq I]

def blank : State I := ((1,0),0,0)

def J : State I →ₗ[ℝ] State I where
  toFun z := ((-z.2.1 0, -z.2.2 0),
    fun i => if i = 0 then z.1.1 else -z.2.2 i,
    fun i => if i = 0 then z.1.2 else z.2.1 i)
  map_add' x y := by
    ext <;> simp [neg_add, add_comm] <;> split <;> simp [add_comm]
  map_smul' a x := by
    ext <;> simp

theorem J_sq (z : State I) : J (J z) = -z := by
  ext <;> simp [J] <;> split <;> simp_all

def spin (t : ℝ) (z : State I) := cos t • z + sin t • J z

theorem spin_add (t u : ℝ) (z : State I) : spin (t+u) z = spin t (spin u z) := by
  simp only [spin, cos_add, sin_add, map_add, map_smul, J_sq, add_smul,
    sub_smul, smul_add, smul_neg, smul_smul]
  abel

@[simp] theorem spin_zero (z : State I) : spin 0 z = z := by simp [spin]

def turn (t : ℝ) : Move I where
  toFun := spin t
  invFun := spin (-t)
  left_inv z := by rw [← spin_add, neg_add_cancel, spin_zero]
  right_inv z := by rw [← spin_add, add_neg_cancel, spin_zero]
  map_add' x y := by simp only [spin, map_add, smul_add]; abel
  map_smul' a x := by
    simp only [spin, map_smul, RingHom.id_apply, smul_add, smul_smul]
    rw [mul_comm (cos t), mul_comm (sin t)]

theorem turn_add (t u : ℝ) : (turn (t+u) : Move I) = turn t * turn u :=
  LinearEquiv.ext (spin_add t u)

theorem turn_zpow (θ : ℝ) (j : ℤ) : (turn θ : Move I)^j = turn (j * θ) := by
  induction j using Int.induction_on with
  | hz => rw [zpow_zero, Int.cast_zero, zero_mul]; exact LinearEquiv.ext (fun z => (spin_zero z).symm)
  | hp n ih => rw [zpow_add, ih, zpow_one, Int.cast_add, Int.cast_one, add_mul, one_mul, turn_add]
  | hn n ih =>
    rw [zpow_sub_one, ih, Int.cast_sub, Int.cast_one, sub_mul, one_mul,
      sub_eq_add_neg, turn_add]
    congr 1
    exact LinearEquiv.ext (fun _ => rfl)

theorem turn_blank (t : ℝ) :
    turn t (blank : State I) = ((cos t,0), atLabel 0 (sin t), 0) := by
  change spin _ _ = _
  ext <;> simp [spin, blank, J, atLabel, mul_ite]

variable [Fintype I]

def normSq (z : State I) :=
  z.1.1^2 + z.1.2^2 + energy z.2.1 + energy z.2.2

private theorem split_norm (z : State I) :
    normSq z = (z.1.1^2 + z.2.1 0^2) + (z.1.2^2 + z.2.2 0^2) +
      ∑ i ∈ Finset.univ.erase 0, (z.2.1 i^2 + z.2.2 i^2) := by
  have he (x : I → ℝ) := Finset.add_sum_erase Finset.univ
    (fun i => x i ^ 2) (Finset.mem_univ 0)
  rw [normSq, energy, energy, ← he z.2.1, ← he z.2.2, Finset.sum_add_distrib]
  ring

private theorem plane (t x y : ℝ) :
    (cos t*x + sin t*(-y))^2 + (cos t*y + sin t*x)^2 = x^2 + y^2 := by
  linear_combination (x^2 + y^2) * Real.cos_sq_add_sin_sq t

theorem turn_norm (t : ℝ) (z : State I) : normSq (turn t z) = normSq z := by
  change normSq (spin t z) = _
  rw [split_norm, split_norm]
  have hp (i : I) (hi : i ∈ Finset.univ.erase (0:I)) :
      (spin t z).2.1 i ^ 2 + (spin t z).2.2 i ^ 2 = z.2.1 i ^ 2 + z.2.2 i ^ 2 := by
    simpa [spin, J, (Finset.mem_erase.mp hi).1] using plane t (z.2.1 i) (z.2.2 i)
  rw [Finset.sum_congr rfl hp]
  simp [spin, J, plane, ← mul_neg]

abbrev History (I : Type) [Fintype I] :=
  {W : Move I // ∀ z, normSq (W z) = normSq z}

def rotation (t : ℝ) : History I := ⟨turn t, turn_norm t⟩

omit [Zero I] [DecidableEq I] in
@[simp] theorem blank_norm : normSq (blank : State I) = 1 := by
  simp [blank, normSq, energy]

def readout (K : I → I → ℝ) (z : State I) := click K z.2.1 z.2.2

omit [Zero I] [DecidableEq I] in
theorem readout_bounds {K : I → I → ℝ} (h : ∀ i j, |K i j| ≤ 1)
    (z : State I) (hz : normSq z = 1) :
    0 ≤ readout K z ∧ readout K z ≤ 1/2 := by
  apply click_bounds h
  unfold normSq at hz
  nlinarith only [hz, sq_nonneg z.1.1, sq_nonneg z.1.2]

theorem one_pulse (K : I → I → ℝ) (t : ℝ) :
    readout K (turn t blank) = (sin t)^4/2 := by
  rw [turn_blank, readout]
  exact single _ _ _


variable {Y : Type}

/-- Arbitrary histories w,h and joint readout label y. For binary
outcomes Y may include the sign as well as the question. -/
abbrev Context (I Y : Type) [Fintype I] := History I × History I × Y

def endpoint (θ : ℝ) (j : ℤ) (w h : History I) :=
  w.val (((turn θ : Move I)^j) (h.val blank))

theorem endpoint_norm (θ : ℝ) (j : ℤ) (w h : History I) :
    normSq (endpoint θ j w h) = 1 := by
  rw [endpoint, w.property, turn_zpow, turn_norm, h.property, blank_norm]

def profiles (K : Y → I → I → ℝ) (θ : ℝ) (j : ℤ) (c : Context I Y) :=
  readout (K c.2.2) (endpoint θ j c.1 c.2.1)

theorem profiles_quartic (K : Y → I → I → ℝ) (θ : ℝ) : QuarticRows θ (profiles K θ) := by
  let A (c : Context I Y) := c.1.val (c.2.1.val blank)
  let B (c : Context I Y) := c.1.val (J (c.2.1.val blank))
  refine ⟨fun c => coefficients (K c.2.2) (A c).2.1 (B c).2.1 (A c).2.2 (B c).2.2, ?_⟩
  intro j c
  rw [profiles, endpoint, turn_zpow, ← click_expansion]
  change readout _ (c.1.val (spin _ _)) = _
  simp only [spin, map_add, map_smul, readout]
  congr 1 <;> funext i <;> simp [line, A, B, mul_comm]

/-- The exact five-pattern threshold holds for all remote kernels,
since every single pulse is seen with half the total probability. -/
theorem profiles_rank (K : Y → I → I → ℝ) (y : Y) {θ : ℝ} (hθ : Aperiodic θ) :
    Module.finrank ℝ (patterns (profiles K θ)) = 5 := by
  let ctxt (j : Index) : Context I Y := (rotation (-(j.val * θ)), rotation 0, y)
  let test : (Context I Y → ℝ) →ₗ[ℝ] (Index → ℝ) := {
    toFun := fun f j => 2 * f (ctxt j)
    map_add' := by intros; ext; simp [mul_add]
    map_smul' := by intros; ext; simp [mul_left_comm] }
  apply exact_rank (profiles_quartic K θ) hθ.separated test
  intro i j
  change 2 * readout (K y) (turn (-(j.val * θ))
    (((turn θ : Move I)^((i.val : ℕ) : ℤ)) (spin 0 blank))) = _
  rw [spin_zero, turn_zpow, Int.cast_natCast, ← LinearEquiv.mul_apply, ← turn_add,
    one_pulse, add_comm, ← sub_eq_add_neg]
  ring

end Distinctions.Probe.Five
