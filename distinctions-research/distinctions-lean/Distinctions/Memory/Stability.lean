module

public import Distinctions.Memory.Gauge

@[expose] public section

/-! # Stability from the two imperfect blank tests (§37)

The exposure modulus is expressed by an implication at a given tolerance.
Compactness proves it can be made arbitrarily small. The explicit bound
does not require selecting a maximizing joint state or taking limits.
-/
noncomputable section
namespace Distinctions.Memory

variable {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] {K : Body V} {H : Body J}

def Covers (K : Body V) (m : V) (κ : ℝ) :=
  ∀ y ∈ K.K, ∃ w ∈ K.K, mix κ y w = m

theorem cover_error {κ p ε : ℝ} {r s : V} (hκ : 0 < κ) (hk : κ ≤ 1)
    (hm : Covers K (mix p r s) κ) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (e : V →ₗ[ℝ] ℝ) (he : ∀ x ∈ K.K, e x ≤ 1)
    (hr : 1-e r ≤ ε) (hs : 1-e s ≤ ε) (y : V) (hy : y ∈ K.K) :
    1-e y ≤ ε/κ := by
  obtain ⟨w,hw,h⟩ := hm y hy
  have hh := congrArg e h
  simp only [mix,map_add,map_smul,smul_eq_mul] at hh
  rw [le_div_iff₀ hκ]
  linarith only [hh,mul_le_mul_of_nonneg_left hr hp.1,
    mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hp.2),
    mul_le_mul_of_nonneg_left (he _ hw) (sub_nonneg.mpr hk)]

namespace Pair
variable (D : Pair K H) {b : V} {f : V →ₗ[ℝ] ℝ}

def Modulus (D : Pair K H) (b : V) (f : V →ₗ[ℝ] ℝ) (η δ : ℝ) :=
  ∀ z ∈ H.K, 1-f (D.right z) ≤ η → ‖z-D.prod (D.left z) b‖ ≤ δ

theorem small_modulus [FiniteDimensional ℝ J] (hc : IsCompact H.K)
    (hb : K.Pure b) (he : ∀ x ∈ K.K, f x ≤ 1)
    (hex : ∀ x ∈ K.K, f x = 1 → x = b)
    {δ : ℝ} (hd : 0 < δ) : ∃ η > 0, D.Modulus b f η δ := by
  let L : J →ₗ[ℝ] J := LinearMap.id - (D.prod.flip b).comp D.left
  let F := H.K ∩ {z | δ ≤ ‖L z‖}
  have hF : IsCompact F := hc.inter_right
    (isClosed_le continuous_const L.continuous_of_finiteDimensional.norm)
  by_cases hn : F.Nonempty
  · obtain ⟨z,⟨hz,hz'⟩,hm⟩ := hF.exists_isMaxOn hn
      (f.comp D.right).continuous_of_finiteDimensional.continuousOn
    have hl : f (D.right z) < 1 := by
      apply lt_of_le_of_ne (he _ (D.right_mem hz))
      intro heq
      have he' := hex _ (D.right_mem hz) heq
      have h0 : L z = 0 := by
        change z-D.prod (D.left z) b = 0
        apply sub_eq_zero.mpr
        exact (D.factor hz (by rw [he']; exact hb)).trans (by rw [he'])
      change δ ≤ ‖L z‖ at hz'
      rw [h0,norm_zero] at hz'
      exact (not_le.mpr hd) hz'
    refine ⟨(1-f (D.right z))/2,by linarith,?_⟩
    intro w hw hew
    by_contra! h
    have hmax : f (D.right w) ≤ f (D.right z) := hm (show w ∈ F from ⟨hw,h.le⟩)
    linarith
  · exact ⟨1,by norm_num,fun w hw _ => le_of_not_gt fun h => hn ⟨w,hw,h.le⟩⟩

variable (U : Gate H)

theorem approximate_round_trip (hK : Gauge K) (hH : Gauge H) (hb : b ∈ K.K)
    {η δ : ℝ} (hm : D.Modulus b f η δ)
    (ht : ∀ y ∈ K.K, 1-f (D.returned U b y) ≤ η)
    (y : V) (hy : y ∈ K.K) :
    ‖D.forward U b (D.backward U b y) - y‖ ≤ δ := by
  let z := U.U.symm (D.prod b y)
  let w := D.prod (D.left z) b
  have hz : z ∈ H.K := U.back (D.valid hb hy)
  have hw : w ∈ H.K := D.valid (D.left_mem hz) hb
  have hh : ‖z-w‖ ≤ δ := hm _ hz (ht y hy)
  let T := D.right.comp U.U.toLinearMap
  have he : T z = y := by
    change D.right (U.U (U.U.symm (D.prod b y))) = y
    rw [U.U.apply_symm_apply,D.snd hb hy]
  have hu := hH.contract hK T (fun _ h => D.right_mem (U.fwd h))
    (show H.u (z-w) = 0 by rw [map_sub,H.normed hz,H.normed hw,sub_self])
  rw [map_sub,he,norm_sub_rev] at hu
  exact hu.trans hh

/-- Imperfect transfer for a fixed circuit. The hidden input distinction
is controlled by an observed output radius and the exposed-blank modulus. -/
theorem stability [FiniteDimensional ℝ V]
    (hK : Gauge K) (hH : Gauge H) (hb : b ∈ K.K)
    {κ p ε δ α : ℝ} {r s x y a : V} (hκ : 0 < κ) (hk : κ ≤ 1)
    (hm : Covers K (mix p r s) κ) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ z ∈ K.K, f z ≤ 1)
    (hr : 1-f (D.returned U b r) ≤ ε) (hs : 1-f (D.returned U b s) ≤ ε)
    (hmod : D.Modulus b f (ε/κ) δ) (hδ : 2*δ < 1)
    (hx : x ∈ K.K) (hy : y ∈ K.K)
    (h₁ : ‖D.forward U b x-a‖ ≤ α) (h₂ : ‖D.forward U b y-a‖ ≤ α) :
    ‖x-y‖ ≤ 2*α/(1-2*δ) := by
  have hh := cover_error hκ hk hm hp (f.comp (D.returned U b))
    (fun z hz => he _ (D.right_mem (U.back (D.valid hb hz)))) hr hs
  exact hK.hidden (fun _ hz => D.backward_mem U hb hz) hδ
    (D.approximate_round_trip U hK hH hb hmod hh) hx hy h₁ h₂

end Pair
end Distinctions.Memory
