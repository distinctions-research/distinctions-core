module

public import Distinctions.Observer.FirstCornerFocus
public import Distinctions.Observer.PartnerChange

@[expose] public section

/-!
# Aligning the singular vectors

The squared mass outside one entry controls the projection of
each leading singular vector away from its word. Only after that
projection do we choose a phase. This keeps the estimate linear in
the error amplitude.
-/

noncomputable section
namespace Distinctions.Observer.FirstCorner

open Matrix Finset

abbrev Ket := Word → ℂ

def weight (u : Ket) : ℝ := ∑ i, ‖u i‖^2

def leak (u : Ket) (a : Word) : ℝ := ∑ i ∈ univ.erase a, ‖u i‖^2

def line (a : Word) (z : ℂ) : Ket := fun i => if i = a then z else 0

theorem split (u : Ket) (a : Word) : leak u a + ‖u a‖^2 = weight u :=
  sum_erase_add _ _ (mem_univ a)

theorem phase (x : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ x = (‖x‖ : ℂ) * z := by
  by_cases hx : x = 0
  · exact ⟨1,norm_one,by simp [hx]⟩
  have h : (‖x‖ : ℂ) ≠ 0 := by simp [hx]
  refine ⟨x / ‖x‖,?_,(mul_div_cancel₀ x h).symm⟩
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.mpr hx)

theorem phased {u : Ket} (hu : weight u = 1) (a : Word) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ weight (u - line a z) ≤ 2 * leak u a := by
  obtain ⟨z,hz,h⟩ := phase (u a)
  have hs := split u a
  rw [hu] at hs
  have hn : 0 ≤ leak u a := sum_nonneg fun _ _ => sq_nonneg _
  have hu' : ‖u a‖ ≤ 1 := by nlinarith
  have he : ‖u a - z‖ = 1 - ‖u a‖ := by
    have h' : u a - z = ((‖u a‖-1 : ℝ) : ℂ) * z := by
      push_cast
      rw [sub_mul,one_mul,← h]
    rw [h',norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hu'),neg_sub]
  have hl : leak (u - line a z) a = leak u a := by
    apply sum_congr rfl
    intro i hi
    simp [line,(mem_erase.mp hi).1]
  refine ⟨z,hz,?_⟩
  rw [← split _ a,hl,Pi.sub_apply,show line a z a = z by simp [line],he]
  nlinarith [mul_nonneg (norm_nonneg (u a)) (sub_nonneg.mpr hu')]

theorem projection {M : Box} {s : ℝ} {u v : Ket}
    (h : M *ᵥ v = (s : ℂ) • u) (hv : weight v = 1) (a b : Word) :
    s^2 * leak u a ≤ mass M - ‖M a b‖^2 := by
  rw [le_sub_iff_add_le]
  unfold mass leak
  rw [Finset.mul_sum,← sum_erase_add _ (fun i => ∑ j, ‖M i j‖^2) (mem_univ a)]
  refine add_le_add (sum_le_sum ?_) (single_le_sum (f := fun j => ‖M a j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ b))
  intro i _
  have hc := PartnerChange.cs (M i) v
  change ‖(M *ᵥ v) i‖^2 ≤ (∑ j, ‖M i j‖^2) * weight v at hc
  rw [h,hv,mul_one,Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs] at hc
  exact hc

/-- Closeness in Euclidean norm with the phase determined by the
dominant component. -/
def Near (d : ℝ) (u : Ket) (a : Word) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ Real.sqrt (weight (u - line a z)) ≤ 4*d

theorem close {M : Box} {s d : ℝ} {u v : Ket} {a b : Word}
    (hs : 1/2 ≤ s) (hd : 0 ≤ d) (hu : weight u = 1) (hv : weight v = 1)
    (h : M *ᵥ v = (s : ℂ) • u) (hb : mass M - ‖M a b‖^2 ≤ 2*d^2) :
    Near d u a := by
  obtain ⟨z,hz,he⟩ := phased hu a
  refine ⟨z,hz,(Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)⟩
  have hl : 0 ≤ leak u a := sum_nonneg fun _ _ => sq_nonneg _
  have ht : 1/4 ≤ s^2 := by nlinarith
  linarith only [he,mul_le_mul_of_nonneg_right ht hl,(projection h hv a b).trans hb]

theorem mass_adjoint (M : Box) : mass Mᴴ = mass M := by
  unfold mass
  rw [sum_comm]
  simp [conjTranspose_apply]

/-- No lower bound on the full matrix mass or smallness threshold is
needed once a singular value of at least one half is given. -/
theorem align {M : Box} {s d e : ℝ} {u v : Ket}
    (hn : M*M = 0) (he : 0 ≤ e) (hd : 0 ≤ d) (hd' : d^2 = 224*e)
    (ht : Probes M (2*Real.sqrt e)) (hs : 1/2 ≤ s)
    (hu : weight u = 1) (hv : weight v = 1)
    (h₁ : M *ᵥ v = (s : ℂ) • u) (h₀ : Mᴴ *ᵥ u = (s : ℂ) • v) :
    ∃ a b, Opposite a b ∧ Near d u a ∧ Near d v b := by
  obtain ⟨a,b,ho,hb⟩ := focus hn
  have h : mass M - ‖M a b‖^2 ≤ 2*d^2 := by linarith [visible he ht]
  refine ⟨a,b,ho,close hs hd hu hv h₁ h,close hs hd hv hu h₀ (b := a) ?_⟩
  simpa [mass_adjoint,conjTranspose_apply] using h

end Distinctions.Observer.FirstCorner
