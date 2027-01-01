module

public import Distinctions.Observer.TransferBound

@[expose] public section

/-!
# The missing middle contact

The writer returns to a sixteen-dimensional legal space. In those
coordinates its square is the product of two reflections, up to a
common phase. The negative projectors have ranks two and six.
A uniform purification tests the squared modulus of normalized trace.
-/

noncomputable section
namespace Distinctions.Observer.WriterOmission

open Matrix Finset Module Transfer PartnerChange
open scoped Matrix

abbrev Window := Fin 16
abbrev Op := Box Window

variable {E D : Op}

def reflect (E : Op) : Op := 1 - (E + E)

def fidelity (U : Op) : ℝ := ‖U.trace / 16‖ ^ 2

theorem projector_trace (he : Sharp E) : E.trace = (E.rank : ℂ) := by
  have h := mass_trace E
  rw [he.adjoint,he.twice] at h
  have t := rank_projector he.twice
  rw [← h,Complex.ofReal_re] at t
  rw [← h,← t,Complex.ofReal_natCast]

theorem mixed (he : Sharp E) (hd : Sharp D) :
    (E*D).trace = (mass (D*E) : ℂ) := by
  rw [mass_trace,conjTranspose_mul,he.adjoint,hd.adjoint,← Matrix.mul_assoc,
    Matrix.mul_assoc E D D,hd.twice,trace_mul_comm (E*D) E,← Matrix.mul_assoc,he.twice]

theorem budget (he : Sharp E) (hd : Sharp D) :
    mass (D*E) + mass ((1-D)*E) = (E.rank : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,← mixed he hd,← mixed he hd.other,← trace_add,
    ← Matrix.mul_add,add_sub_cancel,Matrix.mul_one,projector_trace he,Complex.ofReal_natCast]

theorem mass_zero (M : Op) : mass M = 0 ↔ M = 0 := by
  constructor
  · intro h
    ext i j
    unfold mass at h
    have hi := (sum_eq_zero_iff_of_nonneg
      (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))).mp h i (mem_univ i)
    have hj := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi j (mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  · rintro rfl
    simp [mass]

theorem trace_formula (he : Sharp E) (hd : Sharp D) (re : E.rank = 2) (rd : D.rank = 6) :
    (reflect E * reflect D).trace = (4:ℂ) * mass (D*E) := by
  simp only [reflect,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_add,
    Matrix.add_mul,trace_sub,trace_add,trace_one,projector_trace he,projector_trace hd,
    re,rd,Fintype.card_fin,mixed he hd]
  norm_num
  ring

theorem normalized (he : Sharp E) (hd : Sharp D) (re : E.rank = 2) (rd : D.rank = 6) :
    fidelity (reflect E * reflect D) = (mass (D*E))^2 / 16 := by
  rw [fidelity,trace_formula he hd re rd,norm_div,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,div_pow,mul_pow,sq_abs]
  norm_num
  ring

theorem protect (he : Sharp E) (hd : Sharp D) (re : E.rank = 2) (rd : D.rank = 6) :
    fidelity (reflect E * reflect D) ≤ 1/4 ∧
    (fidelity (reflect E * reflect D) = 1/4 ↔ D*E = E) := by
  have hb := budget he hd
  rw [re] at hb
  norm_num at hb
  have h0 : 0 ≤ mass (D*E) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h1 : 0 ≤ mass ((1-D)*E) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hi : mass (D*E) ≤ 2 := by linarith
  have eq : D*E = E ↔ mass ((1-D)*E) = 0 := by
    rw [mass_zero,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero,eq_comm]
  rw [normalized he hd re rd,eq]
  refine ⟨by nlinarith,?_,?_⟩ <;> intro h <;> nlinarith

theorem commute (he : Sharp E) (hd : Sharp D) (h : D*E = E) :
    Commute (reflect E) (reflect D) := by
  have heq : E*D = E := by
    have eq := congrArg Matrix.conjTranspose h
    rwa [conjTranspose_mul,he.adjoint,hd.adjoint] at eq
  change reflect E * reflect D = reflect D * reflect E
  simp only [reflect,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_add,
    Matrix.add_mul,h,heq]
  abel

theorem phase (U : Op) (z : ℂ) (hz : ‖z‖ = 1) : fidelity (z • U) = fidelity U := by
  rw [fidelity,fidelity,trace_smul,smul_eq_mul,mul_div_assoc,norm_mul,hz,one_mul]

/-- Commuting projectors leave only three possible test scores. -/
theorem discrete (he : Sharp E) (hd : Sharp D) (re : E.rank = 2) (rd : D.rank = 6)
    (hc : D*E = E*D) :
    let F := fidelity (reflect E * reflect D)
    F = 0 ∨ F = 1/16 ∨ F = 1/4 := by
  have hp : Sharp (D*E) := by
    constructor
    · rw [conjTranspose_mul,he.adjoint,hd.adjoint,← hc]
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc E D E,← hc,Matrix.mul_assoc D E E,he.twice,
        ← Matrix.mul_assoc,hd.twice]
  have h := mixed he hd
  rw [← hc,projector_trace hp] at h
  have hx : mass (D*E) = ((D*E).rank : ℝ) := by
    simpa using (congrArg Complex.re h).symm
  have hl : (D*E).rank ≤ 2 := (rank_mul_le_right _ _).trans re.le
  dsimp only
  rw [normalized he hd re rd,hx]
  interval_cases (D*E).rank <;> norm_num

/-- A common branch phase cancels from the retention score. -/
theorem omission {U : Op} {z : ℂ} (hz : ‖z‖ = 1) (hu : U = z • (reflect E * reflect D))
    (he : Sharp E) (hd : Sharp D) (re : E.rank = 2) (rd : D.rank = 6) :
    fidelity U ≤ 1/4 ∧ (fidelity U = 1/4 ↔ D*E = E) ∧
      (fidelity U = 1/4 → Commute (reflect E) (reflect D)) := by
  rw [hu,phase _ z hz]
  obtain ⟨hb,hi⟩ := protect he hd re rd
  exact ⟨hb,hi,fun h => commute he hd (hi.mp h)⟩

end Distinctions.Observer.WriterOmission
