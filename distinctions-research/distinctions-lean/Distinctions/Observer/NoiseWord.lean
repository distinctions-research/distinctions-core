module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite noise word that erases every direction

The generators are affine endomorphisms preserving a Euclidean unit ball.
A direction survives a word when its two antipodal inputs remain at distance
two. If each direction fails for some word, **one word** contracts them all.

The length bound counts individual generators. A word leaving an r-dimensional
space of undamaged directions needs at most d − r + 1 more letters to lose
another dimension. The bound uses no lower estimate on any loss of norm.
-/

noncomputable section
namespace Distinctions.Observer.NoiseWord

open Module Filter Topology NNReal

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- All words are allowed, including repetitions and the empty word. -/
structure Noise (ι E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  step : ι → E →ᵃ[ℝ] E
  valid : ∀ i x, ‖x‖ ≤ 1 → ‖step i x‖ ≤ 1

variable (P : Noise ι E)

/-- Letters act from left to right. -/
def act : List ι → E →ᵃ[ℝ] E
  | [] => AffineMap.id ℝ E
  | i :: w => (act w).comp (P.step i)

theorem act_append (w v : List ι) :
    act P (w ++ v) = (act P v).comp (act P w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.cons_append, act, act, ih]
    rfl

theorem valid_word (w : List ι) (x : E) (hx : ‖x‖ ≤ 1) : ‖act P w x‖ ≤ 1 := by
  induction w generalizing x with
  | nil => exact hx
  | cons i w ih => exact ih _ (P.valid i x hx)

theorem distance (A : E →ᵃ[ℝ] E) (x y : E) :
    dist (A x) (A y) = ‖A.linear (x - y)‖ := by
  rw [dist_eq_norm]
  exact congrArg norm (A.linearMap_vsub x y).symm

theorem antipodes (A : E →ᵃ[ℝ] E) (x : E) :
    dist (A x) (A (-x)) = 2 * ‖A.linear x‖ := by
  rw [distance, sub_neg_eq_add, ← two_smul ℝ, map_smul, norm_smul, Real.norm_ofNat]

private theorem scale_bound (L : E →ₗ[ℝ] E) (q : ℝ)
    (h : ∀ y, ‖y‖ = 1 → ‖L y‖ ≤ q) (x : E) : ‖L x‖ ≤ q * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hp := norm_pos_iff.mpr hx
  have hh : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hy := h _ hh
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_le_iff₀ hp, mul_comm] at hy
  exact hy

theorem short (w : List ι) (x : E) : ‖(act P w).linear x‖ ≤ ‖x‖ := by
  rw [← one_mul ‖x‖]
  apply scale_bound
  intro y hy
  have h := norm_sub_le (act P w y) (act P w (-y))
  rw [← dist_eq_norm, antipodes] at h
  linarith [valid_word P w y hy.le, valid_word P w (-y) (by simp [hy])]

/-- No antipodal pair remains perfectly distinguishable for all words. -/
def LosesEach : Prop :=
  ∀ x : E, ‖x‖ = 1 → ∃ w, dist (act P w x) (act P w (-x)) < 2

private theorem loss (h : LosesEach P) {x : E} (hx : x ≠ 0) :
    ∃ w, ‖(act P w).linear x‖ < ‖x‖ := by
  have hp := norm_pos_iff.mpr hx
  obtain ⟨w, hw⟩ := h (‖x‖⁻¹ • x) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'])
  rw [antipodes, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)] at hw
  refine ⟨w, ?_⟩
  have : ‖x‖⁻¹ * ‖(act P w).linear x‖ < 1 := by linarith
  rwa [inv_mul_lt_iff₀ hp, mul_one] at this

/-- The parallelogram law makes the equality set of a contraction a subspace. -/
def intact (w : List ι) : Submodule ℝ E where
  carrier := {x | ‖(act P w).linear x‖ = ‖x‖}
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    change ‖(act P w).linear x‖ = ‖x‖ at hx
    change ‖(act P w).linear (c • x)‖ = ‖c • x‖
    rw [map_smul, norm_smul, norm_smul, hx]
  add_mem' := by
    intro x y hx hy
    let L := (act P w).linear
    change ‖L x‖ = ‖x‖ at hx
    change ‖L y‖ = ‖y‖ at hy
    change ‖L (x+y)‖ = ‖x+y‖
    have hs := parallelogram_law_with_norm ℝ (L x) (L y)
    rw [← map_add, ← map_sub, hx, hy] at hs
    have hm : ‖L (x-y)‖ ^ 2 ≤ ‖x-y‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (short P w (x-y)) _
    refine le_antisymm (short P w _) ?_
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith [parallelogram_law_with_norm ℝ x y]

theorem intact_append_le (w v : List ι) : intact P (w ++ v) ≤ intact P w := by
  intro x hx
  change ‖(act P (w ++ v)).linear x‖ = ‖x‖ at hx
  rw [act_append] at hx
  exact le_antisymm (short P w x) (hx.ge.trans (short P v ((act P w).linear x)))

/-- Directions preserved by every word up to a given length. -/
def safe (k : ℕ) : Submodule ℝ E := ⨅ (w : List ι) (_ : w.length ≤ k), intact P w

theorem mem_safe {x : E} {k : ℕ} :
    x ∈ safe P k ↔ ∀ w : List ι, w.length ≤ k → ‖(act P w).linear x‖ = ‖x‖ := by
  simp [safe, Submodule.mem_iInf, intact]

theorem safe_descends (h : LosesEach P) (k : ℕ) (hne : safe P k ≠ ⊥) :
    safe P (k+1) < safe P k := by
  refine lt_iff_le_not_le.mpr ⟨?_, ?_⟩
  · intro x hx
    exact (mem_safe P).mpr fun w hw => (mem_safe P).mp hx w (by omega)
  intro stabilize
  have all : ∀ (w : List ι) (x : E), x ∈ safe P k → ‖(act P w).linear x‖ = ‖x‖ := by
    intro w
    induction w with
    | nil => intro x _; rfl
    | cons i w ih =>
      intro x hx
      have hy := (mem_safe P).mp (stabilize hx)
      have hi : ‖(P.step i).linear x‖ = ‖x‖ := hy [i] (by simp)
      have hm : (P.step i).linear x ∈ safe P k := by
        apply (mem_safe P).mpr
        intro v hv
        rw [hi]
        exact hy (i :: v) (by simpa using hv)
      exact (ih _ hm).trans hi
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨w,hw⟩ := loss P h hx0
  exact hw.ne (all w x hx)

variable [FiniteDimensional ℝ E]

theorem safe_rank (h : LosesEach P) (k : ℕ) :
    finrank ℝ (safe P k) ≤ finrank ℝ E - k := by
  induction k with
  | zero => simpa using (safe P 0).finrank_le
  | succ k ih =>
    by_cases hk : safe P k = ⊥
    · have he : safe P (k+1) = ⊥ := by
        apply le_bot_iff.mp
        rw [← hk]
        intro x hx
        exact (mem_safe P).mpr fun w hw => (mem_safe P).mp hx w (by omega)
      rw [Submodule.finrank_eq_zero.mpr he]
      exact Nat.zero_le _
    have hl := Submodule.finrank_lt_finrank_of_lt (safe_descends P h k hk)
    omega

/-- Appending a short suffix destroys at least one more dimension.
The previously undamaged directions may have turned, so we use their image. -/
theorem shorten (h : LosesEach P) (w : List ι) (hw : intact P w ≠ ⊥) :
    ∃ v : List ι, v.length ≤ finrank ℝ E - finrank ℝ (intact P w) + 1 ∧
      intact P (w ++ v) < intact P w := by
  let k := finrank ℝ E - finrank ℝ (intact P w) + 1
  let L := (act P w).linear.comp (intact P w).subtype
  have hinj : Function.Injective L := by
    intro x y hxy
    have hh : ‖L (x-y)‖ = ‖((x-y : intact P w) : E)‖ := (x-y).property
    rw [map_sub, hxy, sub_self, norm_zero] at hh
    exact sub_eq_zero.mp (Subtype.ext (norm_eq_zero.mp hh.symm))
  have hnot : ¬ LinearMap.range L ≤ safe P k := by
    intro hle
    have hb := (Submodule.finrank_mono hle).trans (safe_rank P h k)
    rw [LinearMap.finrank_range_of_inj hinj] at hb
    have hpos := mt Submodule.finrank_eq_zero.mp hw
    unfold k at hb
    omega
  by_contra he
  apply hnot
  rintro _ ⟨x, rfl⟩
  apply (mem_safe P).mpr
  intro v hv
  have hle := intact_append_le P w v
  have hrev : intact P w ≤ intact P (w ++ v) := by
    by_contra hs
    exact he ⟨v, hv, lt_iff_le_not_le.mpr ⟨hle, hs⟩⟩
  have hd : ‖(act P (w ++ v)).linear (x : E)‖ = ‖(x : E)‖ := hrev x.property
  rw [act_append] at hd
  exact hd.trans (show ‖L x‖ = ‖(x : E)‖ from x.property).symm

/-- Twice the number of letters spent is at most c(c+1) after c dimensions
have been lost. Each extension costs at most the next term. -/
private theorem finish (h : LosesEach P) (r : ℕ) (w : List ι)
    (hr : finrank ℝ (intact P w) = r)
    (hs : 2 * w.length ≤ (finrank ℝ E - r) * (finrank ℝ E - r + 1)) :
    ∃ u : List ι, 2 * u.length ≤ finrank ℝ E * (finrank ℝ E + 1) ∧ intact P u = ⊥ := by
  induction r using Nat.strong_induction_on generalizing w with
  | h r ih =>
    by_cases hw : intact P w = ⊥
    · rw [← hr, Submodule.finrank_eq_zero.mpr hw, Nat.sub_zero] at hs
      exact ⟨w, hs, hw⟩
    obtain ⟨v,hv,hlt⟩ := shorten P h w hw
    have hdec := Submodule.finrank_lt_finrank_of_lt hlt
    rw [hr] at hv hdec
    refine ih _ hdec (w ++ v) rfl ?_
    let c := finrank ℝ E - r
    let c' := finrank ℝ E - finrank ℝ (intact P (w ++ v))
    have hle := (intact P w).finrank_le
    have hc : c + 1 ≤ c' := by unfold c c'; omega
    calc
      2 * (w ++ v).length = 2*w.length + 2*v.length := by rw [List.length_append, mul_add]
      _ ≤ c * (c+1) + 2*(c+1) := Nat.add_le_add hs (Nat.mul_le_mul_left _ hv)
      _ = (c+1)*(c+1+1) := by ring
      _ ≤ c'*(c'+1) := Nat.mul_le_mul hc (Nat.add_le_add_right hc 1)

theorem short_word (h : LosesEach P) :
    ∃ w : List ι, w.length ≤ finrank ℝ E * (finrank ℝ E + 1) / 2 ∧ intact P w = ⊥ := by
  obtain ⟨w, hw, hc⟩ := finish P h _ [] rfl (by simp)
  exact ⟨w, by omega, hc⟩

/-- Compactness upgrades strict loss at each input to one common rate. -/
theorem contracting {w : List ι} (hw : intact P w = ⊥) :
    ∃ q : ℝ≥0, ContractingWith q (act P w) := by
  rcases subsingleton_or_nontrivial E with h | h
  · refine ⟨0, zero_lt_one, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subsingleton.elim x y]
    simp
  letI := FiniteDimensional.proper_real E
  let L := (act P w).linear
  have hn : (Metric.sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn hn
    (L.continuous_of_finiteDimensional.norm.continuousOn)
  rw [Metric.mem_sphere, dist_zero_right] at hx
  have hlt : ‖L x‖ < 1 := by
    refine lt_of_le_of_ne ((short P w x).trans_eq hx) fun he => ?_
    have hm : x ∈ intact P w := he.trans hx.symm
    rw [hw, Submodule.mem_bot] at hm
    simp [hm] at hx
  have hb : ∀ y : E, ‖y‖ = 1 → ‖L y‖ ≤ ‖L x‖ := by
    intro y hy
    exact hmax (by rwa [Metric.mem_sphere, dist_zero_right])
  refine ⟨⟨‖L x‖, norm_nonneg _⟩, NNReal.coe_lt_coe.mp hlt, ?_⟩
  exact LipschitzWith.of_dist_le_mul fun y z => by
    rw [distance, dist_eq_norm]
    exact scale_bound L _ hb _

/-- All separate tests can be replaced by a single test of bounded length. -/
theorem criterion :
    LosesEach P ↔ ∃ (w : List ι) (q : ℝ≥0),
      w.length ≤ finrank ℝ E * (finrank ℝ E + 1) / 2 ∧ ContractingWith q (act P w) := by
  constructor
  · intro h
    obtain ⟨w, hw, he⟩ := short_word P h
    obtain ⟨q, hq⟩ := contracting P he
    exact ⟨w, q, hw, hq⟩
  rintro ⟨w, q, _, hq⟩ x hx
  refine ⟨w, (hq.2.dist_le_mul x (-x)).trans_lt ?_⟩
  have hq' : (q : ℝ) < 1 := NNReal.coe_lt_coe.mpr hq.1
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_ofNat, hx]
  linarith

/-- A realizing word for n repeats. No topological closure is used here. -/
def copies (w : List ι) : ℕ → List ι
  | 0 => []
  | n+1 => copies w n ++ w

omit [FiniteDimensional ℝ E] in
theorem act_copies (w : List ι) (n : ℕ) (x : E) :
    act P (copies w n) x = (act P w)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies, act_append, AffineMap.comp_apply, ih, Function.iterate_succ_apply']

omit [FiniteDimensional ℝ E] in
theorem suffix_short (v : List ι) (x y : E) :
    dist (act P v x) (act P v y) ≤ dist x y := by
  rw [distance, dist_eq_norm]
  exact short P v _

/-- A replacement is a limit of actual words. Its state is the unique fixed
point of the contracting word. Any fixed suffix gives a second replacement.
The geometric bound holds simultaneously for every suffix and ball input. -/
theorem replacement (h : LosesEach P) :
    ∃ (w : List ι) (q : ℝ≥0) (z : E),
      w.length ≤ finrank ℝ E * (finrank ℝ E + 1) / 2 ∧
      ContractingWith q (act P w) ∧ ‖z‖ ≤ 1 ∧
      (∀ x, act P w x = x ↔ x = z) ∧
      (∀ (n : ℕ) (v : List ι) x, ‖x‖ ≤ 1 →
        dist (act P (copies w n ++ v) x) (act P v z) ≤ (q:ℝ)^n * 2) ∧
      (∀ v : List ι, Tendsto (fun n => ⇑(act P (copies w n ++ v))) atTop
        (𝓝 (fun _ : E => act P v z))) := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨w, q, hw, hq⟩ := (criterion P).mp h
  let z := ContractingWith.fixedPoint (act P w) hq
  have hf : Function.IsFixedPt (act P w) z := hq.fixedPoint_isFixedPt
  have hz : ‖z‖ ≤ 1 := by
    apply le_of_tendsto (hq.tendsto_iterate_fixedPoint (0:E)).norm
    exact Eventually.of_forall fun n => by
      rw [← act_copies]
      exact valid_word P _ _ (by simp)
  refine ⟨w,q,z,hw,hq,hz,fun x => ⟨fun hx => hq.fixedPoint_unique hx, ?_⟩, ?_, ?_⟩
  · rintro rfl
    exact hf
  · intro n v x hx
    rw [act_append, AffineMap.comp_apply, act_copies]
    have hd := (hq.2.iterate n).dist_le_mul x z
    rw [(hf.iterate n).eq, NNReal.coe_pow] at hd
    have he : dist x z ≤ 2 := by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith)
    exact (suffix_short P v _ _).trans (hd.trans (mul_le_mul_of_nonneg_left he
      (pow_nonneg q.coe_nonneg _)))
  · intro v
    apply tendsto_pi_nhds.mpr
    intro x
    have hv : LipschitzWith 1 (act P v) :=
      LipschitzWith.of_dist_le_mul fun y t => by simpa using suffix_short P v y t
    simp only [act_append, AffineMap.comp_apply, act_copies]
    exact (hv.continuous.tendsto z).comp (hq.tendsto_iterate_fixedPoint x)

/-- A useful improvement when one available letter preserves at most one
axis. Beyond this hypothesis we use no classification of physical channels. -/
theorem three_steps (h : LosesEach P) {i : ι}
    (hi : finrank ℝ (intact P [i]) ≤ 1) :
    ∃ (w : List ι) (q : ℝ≥0), w.length ≤ 3 ∧ ContractingWith q (act P w) := by
  by_cases hs : intact P [i] = ⊥
  · obtain ⟨q,hq⟩ := contracting P hs
    exact ⟨[i],q,by simp,hq⟩
  have hle : safe P 1 ≤ intact P [i] :=
    fun _ hx => (mem_safe P).mp hx [i] le_rfl
  have h2 : safe P 2 = ⊥ := by
    by_cases he : safe P 1 = ⊥
    · apply le_bot_iff.mp
      rw [← he]
      intro x hx
      exact (mem_safe P).mpr fun w hw => (mem_safe P).mp hx w (by omega)
    have lt := Submodule.finrank_lt_finrank_of_lt (safe_descends P h 1 he)
    have h1 := (Submodule.finrank_mono hle).trans hi
    apply Submodule.finrank_eq_zero.mp
    change finrank ℝ (safe P (1+1)) = 0
    omega
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
  have hold : ‖(P.step i).linear x‖ = ‖x‖ := hx
  have hm : (P.step i).linear x ∉ safe P 2 := by
    rw [h2, Submodule.mem_bot]
    intro he
    exact hx0 (norm_eq_zero.mp (hold.symm.trans (by rw [he, norm_zero])))
  rw [mem_safe] at hm
  push_neg at hm
  obtain ⟨v,hv,hneq⟩ := hm
  have hw : intact P ([i] ++ v) < intact P [i] := by
    refine lt_iff_le_not_le.mpr ⟨intact_append_le P _ _, ?_⟩
    intro he
    have hh : ‖(act P ([i] ++ v)).linear x‖ = ‖x‖ := he hx
    exact hneq (hh.trans hold.symm)
  have hb : intact P ([i] ++ v) = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have hl := Submodule.finrank_lt_finrank_of_lt hw
    omega
  obtain ⟨q,hq⟩ := contracting P hb
  exact ⟨[i] ++ v, q, by simpa using hv, hq⟩

/-- Pointwise closure allows simultaneous tests on any finite list of inputs.
A fixed suffix may be appended before taking the limit. -/
def Target (z : E) : Prop :=
  (fun _ : E => z) ∈ closure (Set.range fun w => ⇑(act P w))

theorem orbit_targets (h : LosesEach P) : ∃ z : E, ‖z‖ ≤ 1 ∧
    ∀ v : List ι, Target P (act P v z) := by
  obtain ⟨w, _, z, _, _, hz, _, _, hlim⟩ := replacement P h
  exact ⟨z, hz, fun v => mem_closure_of_tendsto (hlim v)
    (Eventually.of_forall fun n => ⟨copies w n ++ v, rfl⟩)⟩

omit [FiniteDimensional ℝ E] in
theorem zero_at_target {F : (E → E) → ℝ} (hc : Continuous F)
    (hw : ∀ w, F (act P w) = 0) {z : E} (hz : Target P z) :
    F (fun _ => z) = 0 := by
  apply (isClosed_eq hc (continuous_const (y := (0:ℝ)))).closure_subset
  refine closure_mono ?_ hz
  rintro _ ⟨w,rfl⟩
  exact hw w


/-- A pure alternative occurs with positive weight in some limiting reset.
The direction is a pure Bloch state when the state body is a qubit ball. -/
def alternatives : Set E := {x | ‖x‖ = 1 ∧
  ∃ (t : ℝ) (y : E), 0 < t ∧ t ≤ 1 ∧ ‖y‖ ≤ 1 ∧
    Target P ((1-t) • y + t • x)}

omit [FiniteDimensional ℝ E] in
/-- The zero constraint passes to a pure component when its probability
depends continuously on the map and affinely on the replacement state. -/
theorem zero_at_alternative {F : (E → E) → ℝ} (hc : Continuous F)
    (hw : ∀ w, F (act P w) = 0)
    (e : E →ᵃ[ℝ] ℝ) (he : ∀ x, ‖x‖ ≤ 1 → 0 ≤ e x)
    (hF : ∀ x, F (fun _ => x) = e x) {x : E} (hx : x ∈ alternatives P) :
    e x = 0 := by
  obtain ⟨hn, t, y, ht, ht', hy, hm⟩ := hx
  have hh := zero_at_target P hc hw hm
  rw [hF, ← AffineMap.lineMap_apply_module, e.apply_lineMap,
    AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul] at hh
  have hpos := mul_nonneg (sub_nonneg.mpr ht') (he y hy)
  exact le_antisymm (le_of_mul_le_mul_left (by linarith : t * e x ≤ t * 0) ht)
    (he x hn.le)

omit [FiniteDimensional ℝ E] in
theorem pure_mem {x : E} (hx : ‖x‖ = 1) (h : Target P x) : x ∈ alternatives P := by
  exact ⟨hx, 1, 0, one_pos, le_rfl, by simp, by simpa using h⟩

omit [FiniteDimensional ℝ E] in
/-- An interior reset supplies *every* pure alternative. -/
theorem interior {z : E} (hz : ‖z‖ < 1) (h : Target P z) {x : E} (hx : ‖x‖ = 1) :
    x ∈ alternatives P := by
  let t := (1 - ‖z‖)/2
  have ht : 0 < t := by unfold t; linarith
  have hs : 0 < 1-t := by unfold t; linarith [norm_nonneg z]
  refine ⟨hx, t, (1-t)⁻¹ • (z - t • x), ht, by linarith, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), inv_mul_le_iff₀ hs]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hx, Real.norm_eq_abs, abs_of_pos ht]
    unfold t
    linarith
  · rwa [smul_inv_smul₀ hs.ne', sub_add_cancel]

/-- If another argument rules out two different pure resets for this
environment, every permitted word has the same pure fixed point. -/
theorem fixed_ray [Nontrivial E] (h : LosesEach P)
    (unique : (alternatives P).Subsingleton) :
    ∃ z : E, ‖z‖ = 1 ∧ ∀ v : List ι, act P v z = z := by
  obtain ⟨z,hz,ho⟩ := orbit_targets P h
  have pure : ∀ x : E, ‖x‖ ≤ 1 → Target P x → x ∈ alternatives P := by
    intro x hx ht
    rcases hx.eq_or_lt with he | he
    · exact pure_mem P he ht
    obtain ⟨u, hu⟩ : (Metric.sphere (0:E) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    rw [Metric.mem_sphere, dist_zero_right] at hu
    have eq : u = -u := unique (interior P he ht hu)
      (interior P he ht (by rw [norm_neg, hu]))
    rw [(self_eq_neg ℝ E).mp eq, norm_zero] at hu
    exact (zero_ne_one hu).elim
  have hp := pure z hz (ho [])
  exact ⟨z, hp.1, fun v => unique (pure _ (valid_word P v z hz) (ho v)) hp⟩

end Distinctions.Observer.NoiseWord
