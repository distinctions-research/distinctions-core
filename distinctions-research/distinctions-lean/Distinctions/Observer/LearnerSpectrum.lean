module

public import Distinctions.Observer.LearnerReversal
public import Distinctions.Observer.PhaseFilter
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# A time-independent Hamiltonian for the collision

Take a full period of the permutation. Fourier averaging around the
period gives its mutually orthogonal energy sectors, including any
degeneracies. Interpolating each sector solves the Schrödinger equation
and at unit time acts as the specified collision. The interpolation
does not impose locality or a bound on synthesis complexity.
-/

noncomputable section
namespace Distinctions.Observer.LearnerGate.Spectrum

open Finset
open PhaseFilter (phase)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : Module.End ℂ E} {L : ℕ}

def part (U : Module.End ℂ E) (L i : ℕ) : Module.End ℂ E :=
  (L : ℂ)⁻¹ • ∑ j ∈ range L, (phase L i • U) ^ j

def energy (L i : ℕ) : ℝ := i * (2 * Real.pi / L)

def H (U : Module.End ℂ E) (L : ℕ) : Module.End ℂ E :=
  ∑ i ∈ range L, (energy L i : ℂ) • part U L i

def flow (U : Module.End ℂ E) (L : ℕ) (t : ℝ) (v : E) : E :=
  ∑ i ∈ range L, Complex.exp (-Complex.I * energy L i * t) • part U L i v

theorem resolution (U : Module.End ℂ E) (hp : 0 < L) (v : E) :
    ∑ i ∈ range L, part U L i v = v := by
  simp only [part,LinearMap.smul_apply,LinearMap.sum_apply,smul_pow]
  rw [← smul_sum,sum_comm,sum_eq_single_of_mem 0 (mem_range.mpr hp)]
  · simp [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hp.ne' : (L : ℂ) ≠ 0)]
  · intro j hj hj'
    rw [← sum_smul,PhaseFilter.cancel (Nat.pos_of_ne_zero hj') (mem_range.mp hj),zero_smul]

theorem cycle_phase (hp : 0 < L) (i : ℕ) : phase L i ^ L = 1 := by
  rw [phase,← pow_mul,Nat.mul_comm i L,pow_mul,← Complex.exp_nat_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne'),Complex.exp_two_pi_mul_I,one_pow]

theorem distinct {i j : ℕ} (hi : i < L) (hj : j < L) (he : phase L i = phase L j) : i = j := by
  have h {a b : ℕ} (hb : b < L) (ha : a < b) (e : phase L a = phase L b) : False := by
    have hc := PhaseFilter.cancel (show 0 < b-a by omega) (show b-a < L by omega)
    have hu : phase L (b-a) = 1 := by
      rw [phase, pow_sub₀ _ (Complex.exp_ne_zero _) ha.le]
      unfold phase at e
      rw [e,mul_inv_cancel₀ (by simp)]
    have hq (k : ℕ) : phase L k ^ (b-a) = 1 := by
      rw [phase,← pow_mul,Nat.mul_comm k (b-a),pow_mul]
      exact (congrArg (· ^ k) hu).trans (one_pow _)
    simp [hq,show L ≠ 0 by omega] at hc
  rcases lt_trichotomy i j with hlt|heq|hgt
  · exact (h hj hlt he).elim
  · exact heq
  · exact (h hi hgt he.symm).elim

theorem fixed (hp : 0 < L) (hu : U ^ L = 1) (i : ℕ) (x : E) :
    phase L i • U (part U L i x) = part U L i x := by
  let T := phase L i • U
  have h : T ^ L = 1 := by simp [T,smul_pow,cycle_phase hp,hu]
  have hg := mul_geom_sum T L
  rw [h,sub_self,sub_mul,one_mul,sub_eq_zero] at hg
  change T (part _ _ _ x) = _
  suffices T * part U L i = part U L i from DFunLike.congr_fun this x
  rw [part,mul_smul_comm,hg]

theorem eigen (hp : 0 < L) (hu : U ^ L = 1) (i : ℕ) (x : E) :
    U (part U L i x) = (phase L i)⁻¹ • part U L i x := by
  have hn : phase L i ≠ 0 := by simp [phase]
  exact (inv_smul_eq_iff₀ hn).2 (fixed hp hu i x).symm |>.symm

theorem for_other {i j : ℕ} (hp : 0 < L) (hu : U ^ L = 1)
    (hi : i < L) (hj : j < L) (hij : i ≠ j) (x : E) :
    part U L i (part U L j x) = 0 := by
  let T := phase L i • U
  have h : T ^ L = 1 := by simp [T,smul_pow,cycle_phase hp,hu]
  have hg := geom_sum_mul T L
  rw [h,sub_self,mul_sub,mul_one,sub_eq_zero] at hg
  have ha (y : E) : phase L i • part U L i (U y) = part U L i y := by
    rw [← map_smul]
    change part U L i (T y) = _
    suffices part U L i * T = part U L i from DFunLike.congr_fun this y
    rw [part,smul_mul_assoc,hg]
  have hb := congrArg (part U L i) (fixed hp hu j x)
  rw [map_smul] at hb
  have hn : phase L i - phase L j ≠ 0 :=
    sub_ne_zero.mpr fun e => hij (distinct hi hj e)
  have hz : (phase L i - phase L j) • part U L i (U (part U L j x)) = 0 := by
    rw [sub_smul,ha,hb,sub_self]
  rw [← hb,(smul_eq_zero.mp hz).resolve_left hn,smul_zero]

theorem energy_on_part (hp : 0 < L) (hu : U ^ L = 1) {j : ℕ} (hj : j < L) (x : E) :
    H U L (part U L j x) = (energy L j : ℂ) • part U L j x := by
  have hi := resolution U hp (part U L j x)
  rw [sum_eq_single_of_mem j (mem_range.mpr hj)
    (fun i h he => for_other hp hu (mem_range.mp h) hj he x)] at hi
  simp only [H, LinearMap.sum_apply,LinearMap.smul_apply]
  rw [sum_eq_single_of_mem j (mem_range.mpr hj),hi]
  intro i h he
  rw [for_other hp hu (mem_range.mp h) hj he,smul_zero]

theorem projector (hp : 0 < L) (hu : U ^ L = 1)
    (hs : ∀ x y, ⟪U x,U y⟫_ℂ = ⟪x,y⟫_ℂ) (i : ℕ) :
    LinearMap.IsSymmetric (part U L i) := by
  let T := phase L i • U
  have ht (x y : E) : ⟪T x,T y⟫_ℂ = ⟪x,y⟫_ℂ := by
    simp only [T,LinearMap.smul_apply,inner_smul_left,inner_smul_right,hs]
    rw [← mul_assoc,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,PhaseFilter.unit_phase hp]
    simp
  have ha (x y : E) : ⟪part U L i x,part U L i y⟫_ℂ = ⟪x,part U L i y⟫_ℂ := by
    let z := part U L i y
    have hz : T z = z := fixed hp hu i y
    have hj (j : ℕ) : ⟪(T ^ j) x,z⟫_ℂ = ⟪x,z⟫_ℂ := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ',Module.End.mul_apply,← ih]
        exact (congrArg (fun w => ⟪T ((T ^ j) x), w⟫_ℂ) hz.symm).trans (ht _ _)
    change ⟪((L : ℂ)⁻¹ • ∑ j ∈ range L,T ^ j : Module.End ℂ E) x,z⟫_ℂ = _
    rw [LinearMap.smul_apply,inner_smul_left,LinearMap.sum_apply,sum_inner]
    simp only [hj,map_inv₀,map_natCast,sum_const,card_range,nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hp.ne')]
  intro x y
  rw [← ha x y,← inner_conj_symm,← ha y x,inner_conj_symm]

theorem hermitian (hp : 0 < L) (hu : U ^ L = 1)
    (hs : ∀ x y, ⟪U x,U y⟫_ℂ = ⟪x,y⟫_ℂ) : LinearMap.IsSymmetric (H U L) := by
  intro x y
  simp only [H,LinearMap.sum_apply,LinearMap.smul_apply,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  exact sum_congr rfl fun i _ => congrArg (_ * ·) (projector hp hu hs i x y)

theorem initial (U : Module.End ℂ E) (hp : 0 < L) (x : E) : flow U L 0 x = x := by
  simpa [flow] using resolution U hp x

theorem collision (hp : 0 < L) (hu : U ^ L = 1) (x : E) :
    flow U L 1 x = U x := by
  have he (i : ℕ) : Complex.exp (-Complex.I * energy L i * (↑(1:ℝ) : ℂ)) = (phase L i)⁻¹ := by
    simp only [energy,phase,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,
      Complex.ofReal_one,Complex.ofReal_ofNat,mul_one,← Complex.exp_nat_mul,← Complex.exp_neg]
    congr 1
    ring
  simp only [flow,he,← eigen hp hu,← map_sum,resolution U hp]

theorem schrodinger [InnerProductSpace ℝ E] (hp : 0 < L) (hu : U ^ L = 1)
    (x : E) (t : ℝ) :
    HasDerivAt (fun s => flow U L s x) (-Complex.I • H U L (flow U L t x)) t := by
  simp only [flow,map_sum,map_smul,smul_sum]
  apply HasDerivAt.sum
  intro i hi
  rw [energy_on_part hp hu (mem_range.mp hi)]
  have hd := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
    (-Complex.I * energy L i)).cexp).smul_const (part U L i x)
  convert hd using 1
  simp only [smul_smul,Complex.ofRealCLM_apply,Complex.ofReal_one]
  congr 1
  ring

theorem energy_of_fixed (hp : 0 < L) (hu : U ^ L = 1) {j : ℕ} (hj : j < L)
    (v : E) (hv : phase L j • U v = v) : H U L v = (energy L j : ℂ) • v := by
  have ha (k : ℕ) : ((phase L j • U) ^ k) v = v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',Module.End.mul_apply,ih]; exact hv
  have hb : part U L j v = v := by
    simp only [part,LinearMap.smul_apply,LinearMap.sum_apply,ha,sum_const,card_range]
    rw [← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hp.ne')]
  simpa only [hb] using energy_on_part hp hu hj v

def evolution (U : Module.End ℂ E) (L : ℕ) (t : ℝ) : Module.End ℂ E :=
  ∑ i ∈ range L, Complex.exp (-Complex.I * energy L i * t) • part U L i

theorem evolution_apply (U : Module.End ℂ E) (L : ℕ) (t : ℝ) (x : E) :
    evolution U L t x = flow U L t x := by
  simp only [evolution,LinearMap.sum_apply,LinearMap.smul_apply,flow]

theorem flow_on_part (hp : 0 < L) (hu : U ^ L = 1) {j : ℕ} (hj : j < L) (t : ℝ) (x : E) :
    flow U L t (part U L j x) = Complex.exp (-Complex.I * energy L j * t) • part U L j x := by
  have hi := resolution U hp (part U L j x)
  rw [sum_eq_single_of_mem j (mem_range.mpr hj)
    (fun i h he => for_other hp hu (mem_range.mp h) hj he x)] at hi
  rw [flow,sum_eq_single_of_mem j (mem_range.mpr hj),hi]
  intro i h he
  rw [for_other hp hu (mem_range.mp h) hj he,smul_zero]

theorem compose (hp : 0 < L) (hu : U ^ L = 1) (t s : ℝ) (x : E) :
    flow U L t (flow U L s x) = flow U L (s+t) x := by
  rw [← evolution_apply,flow, map_sum,flow]
  apply sum_congr rfl
  intro i hi
  rw [map_smul,evolution_apply,flow_on_part hp hu (mem_range.mp hi),
    smul_smul,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem adjoint (hp : 0 < L) (hu : U ^ L = 1)
    (hs : ∀ x y, ⟪U x,U y⟫_ℂ = ⟪x,y⟫_ℂ) (t : ℝ) (x y : E) :
    ⟪flow U L t x,y⟫_ℂ = ⟪x,flow U L (-t) y⟫_ℂ := by
  simp only [flow,sum_inner,inner_sum,inner_smul_left,inner_smul_right]
  apply sum_congr rfl
  intro i _
  rw [projector hp hu hs i x y,← Complex.exp_conj,map_mul,map_mul,map_neg,Complex.conj_I,
    Complex.conj_ofReal,Complex.conj_ofReal,Complex.ofReal_neg,neg_neg,neg_mul,neg_mul,mul_neg,
    neg_neg]

theorem unitary_flow (hp : 0 < L) (hu : U ^ L = 1)
    (hs : ∀ x y, ⟪U x,U y⟫_ℂ = ⟪x,y⟫_ℂ) (t : ℝ) (x y : E) :
    ⟪flow U L t x,flow U L t y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [adjoint hp hu hs,compose hp hu,add_neg_cancel,initial U hp]

section Physical

local instance basis (n : ℕ) : Fintype (Tape n) := Fintype.ofFinite _
variable {n : ℕ}

abbrev step (W : Equiv.Perm (Wires n)) : Module.End ℂ (Waves n) :=
  (run W).toLinearEquiv.toLinearMap

def period (W : Equiv.Perm (Wires n)) := orderOf (reversible W).symm

theorem positive (W : Equiv.Perm (Wires n)) : 0 < period W := orderOf_pos _

theorem periodic (W : Equiv.Perm (Wires n)) : step W ^ period W = 1 := by
  have h (k : ℕ) (x : Waves n) (i : Double n) :
      (step W ^ k) x i = x (((reversible W).symm ^ k) i) := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ,Equiv.Perm.mul_apply]
      exact ih _
  apply LinearMap.ext
  intro x
  ext i
  rw [h,period,pow_orderOf_eq_one]
  rfl

theorem time_sector (W : Equiv.Perm (Wires n)) (i : ℕ) (x : Waves n) :
    let v := reverseTime (part (step W) (period W) i x)
    phase (period W) i • step W v = v := by
  let y := part (step W) (period W) i x
  let z := phase (period W) i
  change z • run W (reverseTime y) = reverseTime y
  have hz : z * star z = 1 := by
    change z * starRingEnd ℂ z = 1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq, PhaseFilter.unit_phase (positive W)]
    simp
  have hy : z • run W y = y := fixed (positive W) (periodic W) i x
  have hb : (run W).symm y = z • y := by
    apply (run W).injective
    rw [LinearIsometryEquiv.apply_symm_apply,map_smul,hy]
  have hc := microreversible W y
  rw [hb] at hc
  rw [← reverse_involution (run W (reverseTime y)),hc]
  ext j
  change z * star (z * y (J n j)) = star (y (J n j))
  rw [star_mul,mul_comm _ (star z),← mul_assoc,hz,one_mul]


theorem reverse_sum {α : Type*} (S : Finset α) (v : α → Waves n) :
    reverseTime (∑ i ∈ S, v i) = ∑ i ∈ S, reverseTime (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    ext i
    exact star_zero _
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,← ih]
    simpa using reverse_antilinear 1 (v i) (∑ j ∈ s, v j)

theorem reverse_scalar (a : ℂ) (v : Waves n) :
    reverseTime (a • v) = star a • reverseTime v := by
  ext i
  change star (a * v (J n i)) = star a * star (v (J n i))
  rw [star_mul,mul_comm]

/-- The time-independent generator itself commutes with the antiunitary. -/
theorem invariant (W : Equiv.Perm (Wires n)) (x : Waves n) :
    H (step W) (period W) (reverseTime x) =
      reverseTime (H (step W) (period W) x) := by
  rw [← resolution (step W) (positive W) x,reverse_sum,map_sum,map_sum,reverse_sum]
  apply sum_congr rfl
  intro i hi
  rw [energy_of_fixed (positive W) (periodic W) (mem_range.mp hi) _ (time_sector W i x),
    energy_on_part (positive W) (periodic W) (mem_range.mp hi),reverse_scalar]
  rw [Complex.star_def,Complex.conj_ofReal]

/-- With ℏ = 1 and collision time 1, the full doubled hardware
has one fixed symmetric generator for every initial state. -/
theorem realization (W : Equiv.Perm (Wires n)) :
    ∃ A : Module.End ℂ (Waves n), LinearMap.IsSymmetric A ∧
      (∀ x, A (reverseTime x) = reverseTime (A x)) ∧
      ∀ x, ∃ ψ : ℝ → Waves n, ψ 0 = x ∧ ψ 1 = run W x ∧
        ∀ t, HasDerivAt ψ (-Complex.I • A (ψ t)) t := by
  have hp := positive W
  have hu := periodic W
  refine ⟨H (step W) (period W), hermitian hp hu ((run W).inner_map_map),
    invariant W, fun x => ⟨fun t => flow (step W) (period W) t x,
      initial _ hp _,collision hp hu x, schrodinger hp hu x⟩⟩

end Physical
end Distinctions.Observer.LearnerGate.Spectrum
