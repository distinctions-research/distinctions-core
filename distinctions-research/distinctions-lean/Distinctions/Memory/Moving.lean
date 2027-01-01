module

public import Distinctions.Memory.Geometry

@[expose] public section

/-!
# Every boundary preparation moves at nonzero speed

Stationarity of a single sharp probability would contradict its two
calibrations. The resulting nonzero velocity exponentiates inside the
small-step closure. Transport its base point by conjugation.
-/
noncomputable section
namespace Distinctions.Memory
open Branch Module NormedSpace Set
variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H}

theorem Reader.endpoints (R : Reader D) {x y : V} (hx : x ∈ K.K) (hy : y ∈ K.K)
    (hr : R.pointer x = R.r) (hs : R.pointer y = R.s) : ¬K.Full x ∧ ¬K.Full y := by
  have hne : R.pointer x ≠ R.pointer y := by
    rw [hr,hs]
    intro h
    exact one_ne_zero (R.hit.symm.trans ((congrArg R.test h).trans R.miss))
  exact ⟨fun hm => hne (hm.constant R.pointer (fun _ hv => R.pointer_mem hv)
    (by rw [hr]; exact R.yes) hy).symm,
    fun hm => hne (hm.constant R.pointer (fun _ hv => R.pointer_mem hv)
    (by rw [hs]; exact R.no) hx)⟩

namespace Registration
variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ J] (P : Registration D)

theorem moves_somewhere (hd : 2 ≤ finrank ℝ K.Dir) {x : V} (hx : x ∈ K.K ∧ ¬K.Full x) :
    ∃ (z : V) (a : Op V), (z ∈ K.K ∧ ¬K.Full z) ∧ a z ≠ 0 ∧
      ∀ t : ℝ, exp ℝ (t • a) ∈ P.attainable := by
  letI := P.controls.compact P.pairCompact
  obtain ⟨m,hm⟩ := P.two.anchor.1
  obtain ⟨T,_,ht,y,hy,hs⟩ := P.access.cover _ hx.1 hx.2
  let f := LinearMap.toContinuousLinearMap T.effect
  by_contra hn
  have h : Registry.Stationary P.access P.controls.controls f := by
    intro R hR z hz hr hpartner C F B h₀ hp hf hb
    rw [P.controls.range_controls] at hp
    obtain ⟨w,hw,he⟩ := hpartner
    let a := deriv (P.localStep R C) 0
    have ha : a z = R.velocity z B F := by
      have h' := (P.localStep_diff R hf hb).hasDerivAt.clm_apply (hasDerivAt_const (0:ℝ) z)
      simp only [map_zero,add_zero] at h'
      exact h'.unique (R.circuit_deriv P.wiring hz hr h₀ hf hb)
    have heq : a z = 0 := by
      by_contra hne
      exact hn ⟨z,a,⟨hz,(R.endpoints hz hw hr he).1⟩,hne,P.generated hR h₀ hp hf hb⟩
    rw [← ha,heq,map_zero]
  have hxy := P.registry.boundary_constant P.compact hm hd f.analyticAt h hx
    ⟨hy,(T.endpoints hx.1 hy ht hs).2⟩
  change T.test (T.pointer x) = T.test (T.pointer y) at hxy
  rw [ht,hs,T.hit,T.miss] at hxy
  exact one_ne_zero hxy

theorem moves (hd : 2 ≤ finrank ℝ K.Dir) {x : V} (hx : x ∈ K.K ∧ ¬K.Full x) :
    ∃ (c : ℝ → Op V) (w : V), Continuous c ∧ c 0 = 1 ∧ (∀ t, c t ∈ P.attainable) ∧
      (∀ s t, c (s+t) = c s * c t) ∧ w ≠ 0 ∧ HasDerivAt (fun t => c t x) w 0 ∧
      ∀ t, c t x ∈ K.K ∧ ¬ K.Full (c t x) := by
  letI := FiniteDimensional.complete ℝ V
  obtain ⟨z,a,hz,hne,ha⟩ := P.moves_somewhere hd hx
  obtain ⟨g,hg⟩ := P.transitive_small P.motions hd hx hz
  let U := P.motions.op g
  let B := P.motions.op g⁻¹
  have hu : U*B = 1 := by rw [← P.motions.act,mul_inv_cancel,P.motions.unit]
  have hb : B*U = 1 := by rw [← P.motions.act,inv_mul_cancel,P.motions.unit]
  let c (t : ℝ) := B * exp ℝ (t • a) * U
  have hc : Continuous c :=
    (continuous_const.mul (exp_continuous.comp (continuous_id.smul continuous_const))).mul
      continuous_const
  have h₀ : c 0 = 1 := by simp [c,hb]
  have hm (t : ℝ) : c t ∈ P.attainable :=
    P.attainable_channels.mul _ (P.attainable_channels.mul _ (P.motions.valid g⁻¹) _ (ha t))
      _ (P.motions.valid g)
  have hp (s t : ℝ) : c (s+t) = c s * c t := by
    unfold c
    rw [add_smul,exp_add_of_commute (((Commute.refl a).smul_left s).smul_right t)]
    simp only [mul_assoc,show ∀ b : Op V, U * (B * b) = b from
      fun b => by rw [← mul_assoc,hu,one_mul]]
  refine ⟨c,B (a z),hc,h₀,hm,hp,?_,?_,?_⟩
  · intro he
    have h' := congrArg U he
    rw [map_zero] at h'
    exact hne ((P.motions.inverse g (a z)).symm.trans h')
  · have ht : HasDerivAt (fun t : ℝ => exp ℝ (t • a)) a 0 := by
      simpa using hasDerivAt_exp_smul_const a (0:ℝ)
    have hv := ht.clm_apply (hasDerivAt_const (0:ℝ) (U x))
    simp only [map_zero,add_zero] at hv
    rw [← hg]
    exact B.hasFDerivAt.comp_hasDerivAt 0 hv
  intro t
  obtain ⟨k,hk⟩ := P.motions.lifts c h₀
    (fun s => ⟨hm s,by rw [← hp,add_neg_cancel,h₀]⟩) hc t
  obtain ⟨Q⟩ := P.ball
  obtain ⟨v,hv,_⟩ := Q.represents (K.normed hx.1)
  have hv' := (Q.sphere v).mp (show Q.state v ∈ K.K ∧ ¬K.Full (Q.state v) by rwa [hv])
  let W := P.motions.gate K P.attainable_channels.valid k
  rw [← hk,← hv]
  change W.U (Q.state v) ∈ K.K ∧ ¬K.Full (W.U (Q.state v))
  rw [← Q.equivariant]
  exact (Q.sphere _).mpr (((Q.rotation W).norm_map v).trans hv')

end Registration
end Distinctions.Memory
