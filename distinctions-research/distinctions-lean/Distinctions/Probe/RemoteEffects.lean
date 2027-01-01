module

public import Distinctions.Probe.Comparison

@[expose] public section

/-!
# Positive outcome operators on the comparison space

Each resolved kernel is dominated by the common aggregate. A linear
map realizing its matrix coefficients is automatically a positive
contraction commuting with every translation, and summing the maps over
one remote setting gives the identity.
-/

noncomputable section
namespace Distinctions.Probe.ProbeKernels
open Comparison Comparison.Cyclic
variable {G Y Ω : Type} [Group G] [Fintype Ω] (P : ProbeKernels G Y Ω) (y₀ : Y)

def Invariant := ∀ y w a i j, P.K y w (a*i) (a*j) = P.K y w i j

theorem sum_kernel (hl : P.Invariant) (y : Y) (i j : G) :
    P.response y₀ (i⁻¹*j) = ∑ w, P.K y w i j := by
  rw [P.response_independent y₀ y]
  exact Finset.sum_congr rfl fun w _ => by simpa using hl y w i⁻¹ i j

theorem remainder_positive (hl : P.Invariant) (y : Y) (w : Ω)
    (ι : Type) [Fintype ι] (g : ι → G) :
    Positive (fun i j => P.response y₀ ((g i)⁻¹ * g j) - P.K y w (g i) (g j)) := by
  classical
  have he (i j : ι) : P.response y₀ ((g i)⁻¹*g j) - P.K y w (g i) (g j) =
      ∑ b ∈ Finset.univ.erase w, P.K y b (g i) (g j) := by
    rw [P.sum_kernel y₀ hl y, ← Finset.sum_erase_eq_sub (Finset.mem_univ w)]
  constructor
  · intro i j
    rw [he,he]
    exact Finset.sum_congr rfl fun b _ => (P.resolved_positive y b g).symm i j
  intro x
  simp only [he,Finset.mul_sum]
  simp_rw [show ∀ i, (∑ j, ∑ b ∈ Finset.univ.erase w, x i * x j * P.K y b (g i) (g j)) =
    ∑ b ∈ Finset.univ.erase w, ∑ j, x i * x j * P.K y b (g i) (g j) from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun b _ => (P.resolved_positive y b g).test x

variable {f : G → ℝ} (h : PositiveKernel f) {k : G → G → ℝ}
  (B : space f →ₗ[ℝ] space f)
  (hb : ∀ i j, eval f i (B (v f j)) = k i j)

include hb

theorem commuting (hl : ∀ a i j, k (a*i) (a*j) = k i j) (a : G) (x : space f) :
    B (act f a x) = act f a (B x) := by
  obtain ⟨ι,_,g,c,rfl⟩ := expansion f x
  simp only [map_sum,map_smul,act_v]
  refine Finset.sum_congr rfl fun i _ => congrArg (c i • ·) ?_
  apply Subtype.ext
  funext j
  change eval f j (B (v f (a*g i))) = eval f (a⁻¹*j) (B (v f (g i)))
  rw [hb,hb, ← hl a (a⁻¹*j),mul_inv_cancel_left]

include h

theorem hermitian (hs : ∀ i j, k i j = k j i) (x y : space f) :
    row h (B x) y = row h x (B y) := by
  rw [symmetric h x]
  obtain ⟨ι,_,g,c,rfl⟩ := expansion f x
  obtain ⟨κ,_,l,d,rfl⟩ := expansion f y
  simp only [map_sum,map_smul,row_v,hb,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs]
  ring

theorem effect_nonneg (hp : ∀ (ι : Type) [Fintype ι] (g : ι → G),
    Positive (fun i j => k (g i) (g j))) (x : space f) : 0 ≤ row h x (B x) := by
  rw [symmetric h x]
  obtain ⟨ι,_,g,c,rfl⟩ := expansion f x
  simp only [map_sum,map_smul,row_v,hb,smul_eq_mul,Finset.mul_sum]
  exact ((hp ι g).test c).trans_eq
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

omit h hb in
theorem total (hl : P.Invariant) (y : Y)
    (J : Ω → space (P.response y₀) →ₗ[ℝ] space (P.response y₀))
    (hj : ∀ b i j, eval _ i (J b (v _ j)) = P.K y b i j)
    (x : space (P.response y₀)) : ∑ b, J b x = x := by
  obtain ⟨ι,_,g,c,rfl⟩ := expansion _ x
  simp only [map_sum,map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.smul_sum]
  apply congrArg (c i • ·)
  apply Subtype.ext
  funext a
  change eval _ a (∑ b, J b (v _ (g i))) = P.response y₀ (a⁻¹*g i)
  rw [map_sum,P.sum_kernel y₀ hl y]
  exact Finset.sum_congr rfl fun b _ => hj b _ _

end Distinctions.Probe.ProbeKernels
