module

public import Distinctions.Memory.Onset

@[expose] public section

/-!
# A trace forces loss of purity on both ports

The selected linear branch and its positive complement suffice for the
first port. The second port uses the existing factorization lemma.
Neither a swap gate nor a second spectator hypothesis is needed.
-/

noncomputable section
namespace Distinctions.Memory.Registration
open Filter Topology Module Branch

variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H} (P : Registration D) {S : Set (Op J)}

omit [FiniteDimensional ℝ V] in
/-- If the left marginal is pure, this readout cannot distinguish a joint
state from the product of its marginals. -/
theorem pure_left_zero_gap {R : Reader D} (hR : P.access.available R)
    {z : J} (hz : z ∈ H.K) (hp : K.Pure (D.left z)) :
    R.retain (z - D.prod (D.left z) (D.right z)) = 0 := by
  obtain ⟨p,hp₀,a,ha,ea⟩ := R.positive z hz
  obtain ⟨q,hq₀,b,hb,eb⟩ := P.residual R hR z hz
  change D.left z - R.retain z = q • b at eb
  have hsum : p • a + q • b = D.left z := by
    rw [← ea, ← eb, add_sub_cancel]
  have hm := congrArg K.u hsum
  rw [map_add, map_smul, map_smul, K.normed ha, K.normed hb, K.normed hp.1,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hm
  have hq : 1 - p = q := by linarith
  have hmix : mix p a b = D.left z := by rwa [mix, hq]
  have hmass := R.mass z hz
  rw [ea, map_smul, K.normed ha, smul_eq_mul, mul_one] at hmass
  rw [map_sub, R.on_product _ hp.1 _ (D.right_mem hz), ea, ← hmass,
    hp.branch ha hb hp₀ (by linarith) hmix, sub_self]

/-- An allowed continuous one-parameter group takes a fixed product of
pure inputs to a state with both marginals impure at every sufficiently
small nonzero time. -/
theorem trace_motion (h : P.Spectator S) (hd : 2 ≤ finrank ℝ K.Dir)
    {R : Reader D} (hR : P.access.available R) {x y : V} (hx : x ∈ K.K) (hy : y ∈ K.K)
    (hr : R.pointer x = R.r) (hs : R.pointer y = R.s)
    (ht : D.left (R.run x) ≠ D.left (R.run y)) :
    ∃ F : ℝ → P.controls.Carrier, Continuous F ∧ F 0 = 1 ∧
      (∀ s t, F (s+t) = F s * F t) ∧
      K.Pure (D.left (R.run x)) ∧ K.Pure R.r ∧
      let z := fun t => (F t).val.U (D.prod (D.left (R.run x)) R.r)
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), ¬ K.Pure (D.left (z t)) ∧ ¬ K.Pure (D.right (z t)) := by
  obtain ⟨F,κ,hf,h₀,hadd,hκ,_,hlim,hprod⟩ := P.onset h hd hR hx hy hr hs ht
  have ha := (P.access.reader_pure P.compact hR hx hy hr hs).2.1
  rw [R.yes_branch hx hr] at ha
  have hne := smul_ne_zero hκ.ne' (sub_ne_zero.mpr ht)
  refine ⟨F,hf,h₀,hadd,ha,R.yes,?_⟩
  filter_upwards [hlim.eventually (isOpen_ne.mem_nhds hne), hprod] with t hn hnp
  have hz := (F t).val.fwd (D.valid ha.1 R.yes.1)
  refine ⟨fun hp => hn ?_, fun hp => hnp (D.factor hz hp)⟩
  simp only [P.pure_left_zero_gap hR hz hp, smul_zero]

end Distinctions.Memory.Registration

