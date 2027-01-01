module

public import Distinctions.Memory.Stability
public import Distinctions.Memory.Registration

@[expose] public section

/-! # A uniform support constant and a two-message transfer theorem

What a Memory Must Do §§8, 36–37. Instead of introducing a radius in the
affine hull, pick a basis of preparations. Compactness bounds all positive
coordinates and full support dominates every basis preparation.
-/
noncomputable section
namespace Distinctions.Memory
variable {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [AddCommGroup J] [Module ℝ J] {K : Body V} {H : Body J}

namespace Body
variable {x y m : V}

theorem Positive.add (hx : K.Positive x) (hy : K.Positive y) : K.Positive (x+y) := by
  obtain ⟨p,hp,s,hs,rfl⟩ := hx
  obtain ⟨q,hq,t,ht,rfl⟩ := hy
  rcases (add_nonneg hp hq).eq_or_lt with h|h
  · exact ⟨0,le_rfl,s,hs,by rw [show p=0 by linarith,show q=0 by linarith]; simp⟩
  refine ⟨p+q,h.le,_,K.convex hs ht (div_nonneg hp h.le) (div_nonneg hq h.le)
    (by rw [← add_div,div_self h.ne']),?_⟩
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne']

theorem Positive.scale (hx : K.Positive x) {a : ℝ} (ha : 0 ≤ a) : K.Positive (a • x) := by
  obtain ⟨p,hp,y,hy,rfl⟩ := hx
  exact ⟨_,mul_nonneg ha hp,y,hy,(smul_smul _ _ _)⟩

theorem Full.dominates (hm : K.Full m) (hx : x ∈ K.K) :
    ∃ c : ℝ, 0 < c ∧ K.Positive (c • m - x) := by
  obtain ⟨y,hy,p,hp,hq,he⟩ := hm.2 _ hx
  refine ⟨p⁻¹,by positivity,p⁻¹*(1-p),by have := sub_pos.mpr hq; positivity,y,hy,?_⟩
  rw [← he,mix,smul_add,inv_smul_smul₀ hp.ne',smul_smul,add_sub_cancel_left]

variable [FiniteDimensional ℝ V]
open Module

theorem Full.uniform (hm : K.Full m) (hc : IsCompact K.K) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ Covers K m κ := by
  classical
  obtain ⟨s,hsub,hsp,hli⟩ := exists_linearIndependent ℝ K.K
  let b : Basis s ℝ V := Basis.mk hli (by rw [Subtype.range_coe,hsp,K.spans])
  letI : Fintype s := FiniteDimensional.fintypeBasisIndex b
  have hb (i : s) : b i ∈ K.K := by simpa [b] using hsub i.property
  choose c hp hd using fun i => hm.dominates (hb i)
  have upper (i : s) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K.K, b.repr z i ≤ M := by
    obtain ⟨z,_,hz⟩ := hc.exists_isMaxOn ⟨m,hm.1⟩
      (b.coord i).continuous_of_finiteDimensional.continuousOn
    exact ⟨max 0 (b.coord i z),le_max_left _ _,fun _ h => (hz h).trans (le_max_right _ _)⟩
  choose M hM hu using upper

  let R := 2 + ∑ i, M i * c i
  have hN : 0 ≤ ∑ i, M i * c i := Finset.sum_nonneg fun i _ => mul_nonneg (hM i) (hp i).le
  have hR : 1 < R := by unfold R; linarith
  have hR' : 0 < R := by linarith
  refine ⟨R⁻¹, by positivity, inv_lt_one_of_one_lt₀ hR, ?_⟩
  intro z hz
  have hi (i : s) : K.Positive ((M i*c i) • m - (b.repr z i) • b i) := by
    have h0 : K.Positive ((M i - b.repr z i) • b i) := ⟨_, sub_nonneg.mpr (hu i _ hz), _,hb i,rfl⟩
    have h := ((hd i).scale (hM i)).add h0
    rw [smul_sub,smul_smul,sub_smul] at h
    convert h using 1
    abel
  have hsum := Finset.sum_induction (s:=Finset.univ) (fun i => (M i*c i) • m - b.repr z i • b i)
    K.Positive (fun _ _ ha hb => ha.add hb) ⟨0, le_rfl,m,hm.1,(zero_smul _ _).symm⟩ (fun i _ => hi i)
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, b.sum_repr] at hsum
  have h2 : K.Positive ((2:ℝ) • m) := ⟨2,by norm_num,m,hm.1,rfl⟩
  have H : K.Positive (R • m - z) := by
    unfold R
    rw [add_smul,add_sub_assoc]
    exact h2.add hsum
  obtain ⟨a,_,w,hw,he⟩ := H
  have ha := congrArg K.u he
  simp only [map_sub,map_smul,K.normed hm.1,K.normed hz,K.normed hw,smul_eq_mul,mul_one] at ha
  refine ⟨w,hw,?_⟩
  have hn : 1-R⁻¹ = R⁻¹*a := by rw [←ha]; field_simp
  rw [mix,hn, ← smul_smul,←he, ← smul_add, add_sub_cancel,inv_smul_smul₀ hR'.ne']

end Body

namespace Access
variable {D : Pair K H} (A : Access D)

/-- Calibration on a pair distinguishable by an available test suffices. -/
theorem automatic_transfer [FiniteDimensional ℝ V] (C W : Gate H) {b x y r s : V}
    (hb : K.Pure b) (hx : x ∈ K.K) (hy : y ∈ K.K) (hr : r ∈ K.K) (hs : s ∈ K.K)
    {e : V →ₗ[ℝ] ℝ} (he : A.binary e) (her : e r = 1) (hes : e s = 0)
    (h₀ : C.U (D.prod x b) = W.U (D.prod b r))
    (h₁ : C.U (D.prod y b) = W.U (D.prod b s)) :
    let G := C.undoAfter W
    D.forward G b ∘ₗ D.backward G b = LinearMap.id ∧
    D.backward G b ∘ₗ D.forward G b = LinearMap.id ∧
    ∀ z, G.U (D.prod z b) = D.prod b (D.forward G b z) :=
  D.two_answers C W hb hx hy
    (A.full_pair hr hs he her hes (p:=1/2) (by norm_num) (by norm_num)) h₀ h₁

end Access
end Distinctions.Memory
