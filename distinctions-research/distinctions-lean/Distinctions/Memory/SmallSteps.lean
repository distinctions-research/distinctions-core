module

public import Distinctions.Memory.Operational

@[expose] public section

/-!
# Arbitrarily small adjustments still generate a transitive group

Fix a tolerance d. Keep just circuits whose variable pair gate and
its inverse are within d of their calibrated counterparts, and whose
whole local action is within d of identity. Take the operator closure
of all finite products. Even the intersection of those monoids over
all d > 0 contains a compact connected transitive group.
-/
noncomputable section
namespace Distinctions.Memory.Registration
open Set Branch Module Filter Topology NormedSpace

variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H} (P : Registration D)

def smallSteps (d : ℝ) : Set (Op V) :=
  {a | dist a 1 < d ∧ ∃ R, P.access.available R ∧ ∃ W, P.controls.allowed W ∧
    dist (Reader.point W) (Reader.point R.gate) < d ∧
    a = LinearMap.toContinuousLinearMap (R.circuit P.wiring W)}

def smallWords (d : ℝ) : Submonoid (Op V) where
  carrier := {a | ∃ l : List (Op V), (∀ b ∈ l, b ∈ P.smallSteps d) ∧ l.prod = a}
  one_mem' := ⟨[],by simp,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨l,hl,rfl⟩ ⟨k,hk,rfl⟩
    refine ⟨l++k,fun b hb => ?_,List.prod_append⟩
    exact (List.mem_append.mp hb).elim (hl b) (hk b)

def attainable : Set (Op V) := ⋂ d > (0:ℝ), closure (P.smallWords d : Set (Op V))

theorem attainable_iff (a : Op V) :
    a ∈ P.attainable ↔ ∀ d > (0:ℝ), a ∈ closure (P.smallWords d : Set (Op V)) := by
  simp only [attainable, mem_iInter]

theorem attainable_channels : Channels K P.attainable := by
  refine ⟨isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_closure,
    (P.attainable_iff _).mpr fun d _ => subset_closure (P.smallWords d).one_mem, ?_, ?_⟩
  · intro a ha b hb
    exact (P.attainable_iff _).mpr fun d hd =>
      (P.smallWords d).topologicalClosure.mul_mem ((P.attainable_iff a).mp ha d hd)
        ((P.attainable_iff b).mp hb d hd)
  intro a ha
  apply P.channels.valid a
  refine closure_mono ?_ ((P.attainable_iff a).mp ha 1 zero_lt_one)
  rintro b ⟨l,hl,hb⟩
  refine ⟨l,fun c hc => ?_,hb⟩
  obtain ⟨_,R,hR,W,hW,_,h⟩ := hl c hc
  exact ⟨R,hR,W,hW,h⟩

def localStep (R : Reader D) (C : ℝ → Gate H) (t : ℝ) :=
  LinearMap.toContinuousLinearMap (R.circuit P.wiring (C t))

variable {R : Reader D} {C : ℝ → Gate H} {F B : Op J}

theorem localStep_zero (h₀ : C 0 = R.gate) : P.localStep R C 0 = 1 := by
  rw [localStep,h₀,R.circuit_self]
  rfl

theorem localStep_diff (R : Reader D) (hf : HasDerivAt (Reader.moving C) F 0)
    (hb : HasDerivAt (Reader.undo C) B 0) :
    DifferentiableAt ℝ (P.localStep R C) 0 :=
  Flow.operator_diff _ (R.circuit_diff P.wiring hf hb)

theorem generated (hR : P.access.available R) (h₀ : C 0 = R.gate)
    (hp : ∀ t, P.controls.allowed (C t)) (hf : HasDerivAt (Reader.moving C) F 0)
    (hb : HasDerivAt (Reader.undo C) B 0) (t : ℝ) :
    exp ℝ (t • deriv (P.localStep R C) 0) ∈ P.attainable := by
  letI := FiniteDimensional.complete ℝ V
  rw [attainable_iff]
  intro d hd
  have hL := P.localStep_diff R hf hb
  have hi := P.localStep_zero h₀
  have h : Tendsto (fun n : ℕ => t / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ha : Tendsto (P.localStep R C) (𝓝 0) (𝓝 1) := hi ▸ hL.continuousAt.tendsto
  have hg : Tendsto (fun u => Reader.point (C u)) (𝓝 0) (𝓝 (Reader.point R.gate)) := by
    rw [← h₀]
    exact hf.continuousAt.tendsto.prodMk_nhds hb.continuousAt.tendsto
  apply isClosed_closure.mem_of_tendsto (Flow.powers hi hL.hasDerivAt t)
  filter_upwards [(ha.comp h).eventually (Metric.ball_mem_nhds _ hd),
    (hg.comp h).eventually (Metric.ball_mem_nhds _ hd)] with n hn hn'
  apply subset_closure
  apply (P.smallWords d).pow_mem
  refine ⟨[P.localStep R C (t/n)], ?_, List.prod_singleton⟩
  intro a hat
  obtain rfl := List.mem_singleton.mp hat
  exact ⟨hn,R,hR,_,hp _,hn',rfl⟩

theorem tangent_curve (M : LocalGroup P.attainable)
    (hR : P.access.available R) {x : V} (hx : x ∈ K.K) (hr : R.pointer x = R.r)
    (h₀ : C 0 = R.gate) (hp : ∀ t, P.controls.allowed (C t))
    (hf : HasDerivAt (Reader.moving C) F 0) (hb : HasDerivAt (Reader.undo C) B 0) :
    ∃ c : ℝ → V, c 0 = x ∧ (∀ t, ∃ g : M.G, c t = M.op g x) ∧
      HasDerivAt c (R.velocity x B F) 0 := by
  letI := FiniteDimensional.complete ℝ V
  let a := deriv (P.localStep R C) 0
  have ha : a x = R.velocity x B F := by
    have h := (P.localStep_diff R hf hb).hasDerivAt.clm_apply (hasDerivAt_const (0:ℝ) x)
    simp only [map_zero,add_zero] at h
    exact h.unique (R.circuit_deriv P.wiring hx hr h₀ hf hb)
  let c := fun t : ℝ => exp ℝ (t • a)
  have hl : ∀ t, c t ∈ range M.op := by
    apply M.lifts c (by simp [c])
    · intro t
      refine ⟨P.generated hR h₀ hp hf hb t,?_⟩
      unfold c
      rw [neg_smul,← exp_add_of_commute (Commute.refl _).neg_right,add_neg_cancel,exp_zero]
    exact exp_continuous.comp (continuous_id.smul continuous_const)
  have ht : HasDerivAt c a 0 := by simpa [c] using hasDerivAt_exp_smul_const a (0:ℝ)
  refine ⟨fun t => c t x,by simp [c],fun t => ?_,?_⟩
  · obtain ⟨g,hg⟩ := hl t
    exact ⟨g,by rw [hg]⟩
  · simpa only [map_zero,add_zero,ha] using ht.clm_apply (hasDerivAt_const (0:ℝ) x)

end Distinctions.Memory.Registration
