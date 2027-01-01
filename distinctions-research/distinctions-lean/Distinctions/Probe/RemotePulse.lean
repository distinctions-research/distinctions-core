module

public import Distinctions.Probe.RemoteKernel
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# Passing from integer pulse tests in §7 to the §23–24 bounds

Only the empty frame and Alice's two markers enter. The finite-scale
hypothesis is the signed-count inequality at the end of §7, allowing a
different vanishing error sequence for every triple of counts. The
inter-marker entry need not converge along the full sequence. The proof
extracts a common subsequence for this entry and all remote outcomes.
-/

noncomputable section
namespace Distinctions.Probe

open Filter Topology Set

/-- Clearing denominators for three rational coefficients, followed by
three one-variable continuity arguments. -/
theorem integer_marker_test {p m n k : ℝ}
    (h : ∀ a b c : ℤ, 0 ≤ markerForm p m n k a b c) (t u v : ℝ) :
    0 ≤ markerForm p m n k t u v := by
  induction t using (Rat.denseRange_cast (𝕜 := ℝ)).induction_on
  · exact isClosed_le continuous_const (by unfold markerForm; fun_prop)
  rename_i a
  induction u using (Rat.denseRange_cast (𝕜 := ℝ)).induction_on
  · exact isClosed_le continuous_const (by unfold markerForm; fun_prop)
  rename_i b
  induction v using (Rat.denseRange_cast (𝕜 := ℝ)).induction_on
  · exact isClosed_le continuous_const (by unfold markerForm; fun_prop)
  rename_i c
  have ha : (0 : ℝ) < a.den := by exact_mod_cast a.den_pos
  have hb : (0 : ℝ) < b.den := by exact_mod_cast b.den_pos
  have hc : (0 : ℝ) < c.den := by exact_mod_cast c.den_pos
  let d := (a.den : ℝ) * b.den * c.den
  have hd : 0 < d := by unfold d; positivity
  have ha' : (↑(a.num * b.den * c.den : ℤ) : ℝ) = d * a := by
    unfold d
    rw [Rat.cast_def]
    push_cast
    field_simp
    ring
  have hb' : (↑(b.num * a.den * c.den : ℤ) : ℝ) = d * b := by
    unfold d
    rw [Rat.cast_def]
    push_cast
    field_simp
    ring
  have hc' : (↑(c.num * a.den * b.den : ℤ) : ℝ) = d * c := by
    unfold d
    rw [Rat.cast_def]
    push_cast
    field_simp
    ring
  have h' := h (a.num * b.den * c.den) (b.num * a.den * c.den) (c.num * a.den * b.den)
  rw [ha', hb', hc'] at h'
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hd)
  unfold markerForm at h' ⊢
  linear_combination h'

/-- p, m and k are the measured kernel entries K(e,e), K(e,gₓ),
K(g₀,g₁) respectively. They are indexed by the pulse scale n. -/
structure PulseTests (Y Ω : Type) [Fintype Ω] where
  p : ℕ → Y → Ω → ℝ
  m : ℕ → Y → Fin 2 → Ω → ℝ
  k : ℕ → Y → Ω → ℝ
  mass : Y → Ω → ℝ
  signed : Y → Fin 2 → Ω → ℝ
  normalized : ∀ n y, ∑ w, p n y w = 1
  common : ∀ n y z, ∑ w, k n y w = ∑ w, k n z w
  diagonal : ∀ y w, Tendsto (fun n => p n y w) atTop (𝓝 (mass y w))
  calibrated : ∀ y x w, Tendsto (fun n => m n y x w) atTop (𝓝 (signed y x w))
  counts : ∀ y w (a b c : ℤ), ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ n, err n ≤ markerForm (p n y w) (m n y 0 w) (m n y 1 w) (k n y w) a b c

namespace PulseTests

variable {Y Ω : Type} [Fintype Ω] (P : PulseTests Y Ω)

theorem bounded (y : Y) (w : Ω) :
    ∃ lo hi : ℝ, ∀ n, P.k n y w ∈ Set.Icc lo hi := by
  obtain ⟨e, he, le⟩ := P.counts y w 0 1 1
  obtain ⟨f, hf, lf⟩ := P.counts y w 0 1 (-1)
  obtain ⟨a, ha⟩ := he.bddBelow_range
  obtain ⟨b, hb⟩ := hf.bddBelow_range
  obtain ⟨c, hc⟩ := (P.diagonal y w).bddAbove_range
  refine ⟨a / 2 - c, c - b / 2, fun n => ?_⟩
  have h₀ := ha (Set.mem_range_self n)
  have h₁ := hb (Set.mem_range_self n)
  have h₂ := hc (Set.mem_range_self n)
  have h₃ := le n
  have h₄ := lf n
  norm_num [markerForm] at h₃ h₄
  constructor <;> linarith


theorem subsequence [Fintype Y] :
    ∃ (k : Y → Ω → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ y w, Tendsto (fun n => P.k (φ n) y w) atTop (𝓝 (k y w)) := by
  choose lo hi h using P.bounded
  have hm (n : ℕ) : P.k n ∈ Set.Icc lo hi :=
    ⟨fun y w => (h y w n).1, fun y w => (h y w n).2⟩
  obtain ⟨k, _, φ, hφ, hk⟩ := isCompact_Icc.tendsto_subseq hm
  exact ⟨k, φ, hφ, fun y w => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hk y) w⟩

theorem mass_one (y : Y) : ∑ w, P.mass y w = 1 := by
  have h := tendsto_finset_sum Finset.univ (fun w _ => P.diagonal y w)
  simp only [P.normalized] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem limit_positive {φ : ℕ → ℕ} (hφ : StrictMono φ) (y : Y) (w : Ω) {k : ℝ}
    (hk : Tendsto (fun n => P.k (φ n) y w) atTop (𝓝 k)) (t u v : ℝ) :
    0 ≤ markerForm (P.mass y w) (P.signed y 0 w) (P.signed y 1 w) k t u v := by
  refine integer_marker_test (fun a b c => ?_) _ _ _
  obtain ⟨err, he, hl⟩ := P.counts y w a b c
  have hp := (P.diagonal y w).comp hφ.tendsto_atTop
  have hm := (P.calibrated y 0 w).comp hφ.tendsto_atTop
  have hn := (P.calibrated y 1 w).comp hφ.tendsto_atTop
  have h := ((hp.const_mul ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (c : ℝ) ^ 2)).sub
    (((hm.const_mul (b : ℝ)).add (hn.const_mul (c : ℝ))).const_mul (2 * (a : ℝ)))).add
      (hk.const_mul (2 * (b : ℝ) * (c : ℝ)))
  exact le_of_tendsto_of_tendsto (he.comp hφ.tendsto_atTop) h
    (Eventually.of_forall fun n => hl (φ n))

/-- §8 restricted to the markers needed by §§23–24. -/
theorem extract [Fintype Y] :
    ∃ F : RemoteFamily Y Ω, (∀ y, (F.data y).mass = P.mass y) ∧
      ∀ y, (F.data y).m = P.signed y := by
  obtain ⟨k, φ, hφ, hk⟩ := P.subsequence
  let data (y : Y) : Remote Ω := {
    mass := P.mass y
    m := P.signed y
    k := k y
    normalized := P.mass_one y
    positive := fun w => P.limit_positive hφ y w (hk y w) }
  refine ⟨⟨data, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  intro y z
  have hy := tendsto_finset_sum Finset.univ (fun w _ => hk y w)
  have hz := tendsto_finset_sum Finset.univ (fun w _ => hk z w)
  simp only [P.common _ y z] at hy
  exact tendsto_nhds_unique hy hz

/-- A direct conclusion about calibrated frequencies. One only needs two
remote contexts, (Bob 0, Charlie 1) and (Bob 1, Charlie 0). -/
theorem pulse_monogamy (Q : PulseTests (Fin 2) Ω) {b₀ b₁ c₀ c₁ : Ω → ℝ}
    (hb₀ : Signed b₀) (hb₁ : Signed b₁) (hc₀ : Signed c₀) (hc₁ : Signed c₁) :
    let f y (b : Ω → ℝ) x := ∑ w, b w * Q.signed y x w
    (f 0 b₀ 0 + f 0 b₀ 1 + (f 1 b₁ 0 - f 1 b₁ 1)) ^ 2 +
    (f 1 c₀ 0 + f 1 c₀ 1 + (f 0 c₁ 0 - f 0 c₁ 1)) ^ 2 ≤ 8 := by
  obtain ⟨F, _, he⟩ := Q.extract
  simpa only [Remote.score, Remote.corr, he] using
    (F.data 0).crossed_monogamy (F.data 1) (F.common 0 1) hb₀ hb₁ hc₀ hc₁



/-- Translate the experimental bound of Lemma 1 into the signed-count
premise. Here the error bound may depend on the count triple. The
nonnegativity used is that of each measured randomized click rate.
The entries p, m and k denote the already normalized two-pulse array. -/
def of_clicks (p : ℕ → Y → Ω → ℝ) (m : ℕ → Y → Fin 2 → Ω → ℝ) (k : ℕ → Y → Ω → ℝ)
    (mass : Y → Ω → ℝ) (signed : Y → Fin 2 → Ω → ℝ)
    (hn : ∀ n y, ∑ w, p n y w = 1)
    (hk : ∀ n y z, ∑ w, k n y w = ∑ w, k n z w)
    (hp : ∀ y w, Tendsto (fun n => p n y w) atTop (𝓝 (mass y w)))
    (hm : ∀ y x w, Tendsto (fun n => m n y x w) atTop (𝓝 (signed y x w)))
    (q : ℕ → ℝ) (hq : ∀ n, 0 < q n)
    (test : ∀ y w (a b c : ℤ), ∃ (click η : ℕ → ℝ) (C : ℝ),
      Tendsto (fun n => η n / q n) atTop (𝓝 0) ∧ ∀ n, 0 ≤ click n ∧
        |click n - q n * markerForm (p n y w) (m n y 0 w) (m n y 1 w) (k n y w) a b c|
          ≤ C * η n) : PulseTests Y Ω where
  p := p
  m := m
  k := k
  mass := mass
  signed := signed
  normalized := hn
  common := hk
  diagonal := hp
  calibrated := hm
  counts y w a b c := by
    obtain ⟨click, η, C, ht, h⟩ := test y w a b c
    refine ⟨fun n => (-C) * (η n / q n), by simpa using ht.const_mul (-C), fun n => ?_⟩
    dsimp only
    rw [← mul_div_assoc, div_le_iff₀ (hq n)]
    linarith only [(h n).1, (abs_le.mp (h n).2).2]

end PulseTests

namespace Record

variable {Ω Δ : Type} [Fintype Ω] [Fintype Δ] [DecidableEq Δ] (P : Record Ω Δ)

/-- Constant guessing is allowed, so Alice's own bias is also limited. -/
theorem local_bias (x : Fin 2) :
    P.score ^ 2 + (2 * ∑ w, (P.data 0).m x w) ^ 2 ≤ 8 := by
  have h := P.tradeoff x (show Decoder (fun _ => 1) from fun _ => by simp)
  rw [P.success_eq] at h
  simp only [Remote.corr, Function.comp_apply, signedGuess, mul_one, one_mul,
    show (2 : ℝ) - 1 = 1 by norm_num] at h
  linarith only [h]

theorem fair_at_maximum (h : P.score ^ 2 = 8) (x : Fin 2) :
    (∑ w, (P.data 0).plus x w) = 1 / 2 ∧ (∑ w, (P.data 0).minus x w) = 1 / 2 := by
  have hz : ∑ w, (P.data 0).m x w = 0 := by nlinarith only [P.local_bias x, h]
  simp only [Remote.plus, Remote.minus, div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, hz, (P.data 0).normalized, add_zero, sub_zero]
  simp

end Record

end Distinctions.Probe
