module

public import Distinctions.Observer.RefillAddress

@[expose] public section

/-!
# How well can an unrecorded port preserve the old job?

Use the entanglement fidelity of the maximally mixed state on the
two-dimensional singlet code. Each trace is over the ambient three
coordinates, with the code projection inside the trace. The four
contacts are equally likely. The decoder may have any finite number
of Kraus operators. It can meet the bound by preparing the normalized
trine vector for the observed coordinate.
-/

noncomputable section
namespace Distinctions.Observer.Refill

open Matrix Finset

def planeProj : Box := Matrix.of fun k l => vertex k l

def kick (i : Port) := diagonal (sign i)

theorem projection (x : Vec) (k : Slot) :
    (planeProj *ᵥ x) k = x k - (∑ l, x l) / 3 := by
  simp [planeProj,mulVec,dotProduct,vertex,sub_mul,ite_mul,sum_sub_distrib,← mul_sum]
  ring

theorem projected (x : Vec) : Plane (planeProj *ᵥ x) := by
  simp [Plane,projection,sum_sub_distrib,Slot]
  ring

theorem fixed {x : Vec} (hx : Plane x) : planeProj *ᵥ x = x := by
  funext k
  rw [projection,show ∑ i, x i = 0 from hx]
  simp

theorem projection_trace : planeProj.trace = 2 := by
  norm_num [planeProj,trace,vertex,Fin.sum_univ_succ]

theorem projection_self : planeProjᴴ = planeProj := by
  ext i j
  simp [planeProj,vertex,eq_comm,apply_ite star]

theorem projection_square : planeProj * planeProj = planeProj := by
  ext i j
  have h := fixed (vertex_plane j)
  have f (k : Slot) : planeProj k j = vertex j k := by simp [planeProj,vertex,eq_comm]
  simp only [mul_apply,f]
  exact congrFun h i

theorem kicks (i : Port) (x : Vec) : kick i *ᵥ x = emit i x := by
  funext k
  simp [kick,emit,mulVec,dotProduct,diagonal_apply,ite_mul]

theorem norm_sum {I : Type} [Fintype I] (x : I → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i, ‖x i‖^2 := by
  simp only [dotProduct,Pi.star_apply,Complex.re_sum,Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

def column (M : Box) (k : Slot) : Vec := fun l => M l k

def amplitude (M : Box) (k : Slot) := star (vertex k) ⬝ᵥ column M k

@[simp] theorem real_vertex (k l : Slot) : star (vertex k l) = vertex k l := by
  simp [vertex,apply_ite star]

theorem full_trace (M : Box) (i : Port) :
    (M * kick i * planeProj).trace = ∑ k, sign i k * amplitude M k := by
  simp only [kick,trace,diag_apply,mul_diagonal,mul_apply,diagonal_apply,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true,planeProj,of_apply,
    amplitude,dotProduct,column,Pi.star_apply,real_vertex,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  simp
  ring

theorem parseval (a : Vec) :
    ∑ i : Port, ‖∑ k, sign i k * a k‖^2 = 4 * ∑ k, ‖a k‖^2 := by
  let y : Port → ℂ := fun i => ∑ k, sign i k * a k
  have he : star y ⬝ᵥ y = 4 * (star a ⬝ᵥ a) := by
    simp only [y,dotProduct,Pi.star_apply,star_sum,StarMul.star_mul,star_sign,
      sum_mul_sum]
    rw [sum_comm,Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    rw [sum_comm]
    have f (l : Slot) (i : Port) : star (a k) * sign i k * (sign i l * a l) =
        sign i k * sign i l * (star (a k) * a l) := by ring
    simp only [f,← sum_mul,columns,ite_mul,zero_mul]
    simp
  change ∑ i, ‖y i‖^2 = _
  rw [← norm_sum,he,← norm_sum]
  simp

variable {L : Type} [Fintype L]

def Complete (B : L → Box) : Prop := ∑ l, (B l)ᴴ * B l = 1

/-- One factor of four averages the ports. The other is the
square of the dimension of the job. -/
def fidelity (B : L → Box) : ℝ :=
  (∑ l, ∑ i, ‖(B l * kick i * planeProj).trace‖^2) / 16

theorem uniform (B : L → Box) :
    fidelity B = (∑ k, ∑ l, ‖amplitude (B l) k‖^2) / 4 := by
  unfold fidelity
  simp only [full_trace,parseval,← mul_sum]
  rw [Finset.sum_comm]
  ring

theorem mass {B : L → Box} (h : Complete B) (k : Slot) :
    ∑ l, ∑ j, ‖column (B l) k j‖^2 = 1 := by
  have he : ∑ l, star (column (B l) k) ⬝ᵥ column (B l) k = 1 := by
    have g := congrArg (fun M : Box => M k k) h
    simpa only [Matrix.sum_apply,mul_apply,conjTranspose_apply,dotProduct,
      Pi.star_apply,column,Matrix.one_apply_eq] using g
  simp_rw [← norm_sum]
  rw [← Complex.re_sum,he]
  simp

theorem single (M : Box) (k : Slot) :
    ‖amplitude M k‖^2 ≤ 2/3 * ∑ j, ‖column M k j‖^2 := by
  have h := PartnerChange.cs (star (vertex k)) (column M k)
  simp only [Pi.star_apply,norm_star,← norm_sum,trine,if_true] at h
  norm_num at h
  simpa only [amplitude,dotProduct,Pi.star_apply,real_vertex,← norm_sum] using h

theorem upper {B : L → Box} (h : Complete B) : fidelity B ≤ 1/2 := by
  have f (k : Slot) : ∑ l, ‖amplitude (B l) k‖^2 ≤ 2/3 := by
    refine le_trans (sum_le_sum fun l _ => single (B l) k) ?_
    rw [← mul_sum,mass h,mul_one]
  rw [uniform]
  have z := sum_le_sum (s := univ) (fun k _ => f k)
  norm_num [Slot] at z
  linarith

/-- Send coordinate k to the normalized projection of that same
coordinate into the singlet plane. -/
def prepare (k : Slot) : Box := Matrix.of fun j i =>
  if k = i then (Real.sqrt (3/2) : ℂ) * vertex k j else 0

theorem prepare_column (k i : Slot) :
    column (prepare k) i =
      if k = i then (Real.sqrt (3/2) : ℂ) • vertex k else 0 := by
  funext j
  by_cases h : k = i <;> simp [column,h,prepare]

theorem prepared : Complete prepare := by
  unfold Complete
  ext i j
  rw [Matrix.sum_apply,one_apply]
  have h (k : Slot) :
      ((prepare k)ᴴ * prepare k) i j =
        star (column (prepare k) i) ⬝ᵥ column (prepare k) j := by rfl
  simp_rw [h,prepare_column]
  by_cases e : i = j
  · subst j
    rw [sum_eq_single i]
    · simp only [if_true,star_smul,smul_dotProduct,dotProduct_smul,trine,smul_eq_mul]
      have he : (Real.sqrt (3/2) : ℂ)^2 = 3/2 := by
        norm_cast
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      rw [Complex.star_def,Complex.conj_ofReal,← mul_assoc,← sq,he]
      norm_num
    · intro k _ hki
      simp [hki]
    · simp
  · rw [if_neg e]
    apply sum_eq_zero
    intro k _
    by_cases he : k = i
    · subst k; simp [e]
    · simp [he]

theorem prepared_score : fidelity prepare = 1/2 := by
  rw [uniform]
  have g (k : Slot) : ∑ i, ‖amplitude (prepare i) k‖^2 = 2/3 := by
    rw [sum_eq_single k]
    · rw [amplitude,prepare_column,if_pos rfl,dotProduct_smul,trine,if_pos rfl,
        smul_eq_mul,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
        Real.sq_sqrt (by norm_num)]
      norm_num
    · intro i _ h
      simp [amplitude,prepare_column,h]
    · simp
  simp_rw [g]
  norm_num [Slot]

theorem optimum_fidelity :
    IsGreatest {v : ℝ | ∃ (J : Type) (_ : Fintype J) (B : J → Box),
      Complete B ∧ v = fidelity B} (1/2) := by
  constructor
  · exact ⟨Slot,inferInstance,prepare,prepared,prepared_score.symm⟩
  · rintro v ⟨J,_,B,h,rfl⟩
    exact upper h

end Distinctions.Observer.Refill
