module

public import Distinctions.Probe.SignedCounts
public import Distinctions.Probe.RankCounts

@[expose] public section

/-!
# From experimental fourth differences to positive kernels

For each length the error may vanish at its own rate. A finite-rank
probe supplies all these estimates at once. A separate constructor
needs only the three markers used in the binary score and privacy tests.
-/

noncomputable section
namespace Distinctions.Probe.Counts
open Filter Topology Modes
variable {G X B : Type*} [Group G]

/-- One outcome-resolved series. The response is averaged with the inverse
readout and normalized by the common click rate. The suffix budget m
corresponds to total length m + 4. -/
structure Series (X G : Type*) [Group G] where
  pulse : ℕ → X → G
  readout : ℕ → G → ℝ
  diag : ℕ → ℝ
  error : ℕ → ℕ → ℝ
  valid : ∀ m n, Experiment (pulse n) (readout n) (diag n) (error m n) m
  weak : ∀ m, Tendsto (error m) atTop (𝓝 0)
  positive : ∀ n w, 0 ≤ readout n w

namespace Series
variable (S : Series X G)

def K (n : ℕ) := kernel (S.readout n) (S.pulse n) (S.diag n)

theorem lower (xs : List (X × Bool)) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ n, err n ≤ quad (S.K n) xs := by
  let m := xs.length - 4
  refine ⟨fun n => -(cost xs.length * S.error m n),
    by simpa using ((S.weak m).const_mul (cost xs.length)).neg, fun n => ?_⟩
  have h := (abs_le.mp ((S.valid m n).signed_counts xs (by unfold m; omega))).2
  have hp : 0 ≤ avg (S.readout n) (word (S.pulse n) xs) :=
    div_nonneg (add_nonneg (S.positive n _) (S.positive n _)) (by norm_num)
  dsimp only [K]
  linarith only [hp, h]

theorem positive_limit {k : X → X → ℝ}
    (hk : ∀ i j, Tendsto (fun n => S.K n i j) atTop (𝓝 (k i j))) {m : ℕ} (f : Fin m → X) :
    (Matrix.of fun i j => k (f i) (f j)).PosSemidef :=
  limit_psd S.K (fun n => (S.valid 0 n).symmetric) S.lower hk f

/-- The rank-four construction needs no experimental estimate of the fourth
differences. It still needs darkness, availability of small positive rates
and equality of the single-pulse measurements in the chosen frames. -/
def ofRankFour {R : G} {Q : B → G → ℝ} {b : B}
    (h : RankFour (array R Q)) (hb : ∀ b w, Q b w ∈ Set.Icc (0:ℝ) 1)
    (hd : Q b 1 = 0) (c : B) (hc : Q c 1 = 0) (g : X → G) (k : ℕ → ℤ)
    (hp : ∀ n, 0 < rate R (Q b) (k n))
    (hq : Tendsto (fun n => rate R (Q b) (k n)) atTop (𝓝 0))
    (hf : ∀ n i, sym (Q c) (g i * R^(2*k n) * (g i)⁻¹) = rate R (Q c) (k n)) :
    Series X G := by
  let cert := rank_four_counts (X:=X) h hb hd ⟨_,hp 0⟩
  let C := Classical.choose cert
  have hu := (Classical.choose_spec cert).2
  refine ⟨fun n i => g i * R^(2*k n) * (g i)⁻¹,
    fun n w => sym (Q c) w / rate R (Q b) (k n),
    fun n => rate R (Q c) (k n) / rate R (Q b) (k n),
    fun _ n => C * rate R (Q b) (k n), ?_, ?_, ?_⟩
  · intro m n
    refine ⟨by simp [sym,hc], fun a => by simp [sym,add_comm], fun i => by dsimp only; rw [hf], ?_⟩
    intro a b c' d ha hb' hc' hd' w _
    exact hu (k n) c g (hp n) ha hb' hc' hd' w
  · intro m
    simpa using hq.const_mul C
  · intro n w
    exact div_nonneg (div_nonneg (add_nonneg (hb _ _).1 (hb _ _).1) (by norm_num)) (hp n).le

/-- The aggregate normalization and independence of the remote choice
are experimental hypotheses. No hypothesis on signed integer counts or
convergence at the inter-marker pair remains. -/
def tests {Y Ω : Type} [Fintype Ω] (L : Y → Ω → Series X G)
    (e : X) (g : Fin 2 → X) (mass : Y → Ω → ℝ) (signed : Y → Fin 2 → Ω → ℝ)
    (hn : ∀ n y, ∑ w, (L y w).K n e e = 1)
    (hk : ∀ n y z, ∑ w, (L y w).K n (g 0) (g 1) = ∑ w, (L z w).K n (g 0) (g 1))
    (hp : ∀ y w, Tendsto (fun n => (L y w).K n e e) atTop (𝓝 (mass y w)))
    (hm : ∀ y x w, Tendsto (fun n => (L y w).K n e (g x)) atTop (𝓝 (signed y x w))) :
    PulseTests Y Ω :=
  pulseTests (fun n y w => (L y w).K n) e g mass signed
    (fun n y w => ((L y w).valid 0 n).symmetric)
    (fun n y w i j => (((L y w).valid 0 n).diag i).trans (((L y w).valid 0 n).diag j).symm)
    hn hk hp hm (fun y w => (L y w).lower)

end Series
end Distinctions.Probe.Counts
