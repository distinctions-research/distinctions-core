module

public import Distinctions.Observer.EncounterDisk
public import Distinctions.Observer.EncounterOrder

@[expose] public section

/-!
# An error floor from the material in reach

Only the sector model on the supported spins enters. The two arms
may have different sizes and different conversions. Independence is
used in the multiplicative error functional.
-/

noncomputable section
namespace Distinctions.Observer.Encounter
open EncounterCycle

variable {v n m : ℕ} {z w : ℂ}

theorem arms (hz : Arm v n z) (hw : Arm v m w) {d : ℝ}
    (ha : d ≤ fraction v n) (hb : d ≤ fraction v m) :
    price d ≤ error z w :=
  common_bound (closer (disk hz) ha) (closer (disk hw) hb)

theorem no_finite (hz : Arm v n z) (hw : Arm v m w) : 0 < error z w := by
  have pos (k : ℕ) : 0 < fraction v k := by
    have : 0 < deficit v k := lt_of_lt_of_le (by omega) (highest v k)
    unfold fraction
    positivity
  let d := min (fraction v n) (fraction v m)
  have hp : 0 < d := lt_min (pos _) (pos _)
  have hu : d ≤ 1 := by
    have h := (norm_nonneg _).trans (disk hz)
    exact (min_le_left _ _).trans (by linarith)
  exact lt_of_lt_of_le (show 0 < price d by unfold price; nlinarith)
    (arms hz hw (min_le_left _ _) (min_le_right _ _))

theorem few_fraction (hn : 2 ≤ n) (hv : v ≤ 3) : 1/4 ≤ fraction v n := by
  have e := few (v := v) hn
  have f : 2^n = 4 * 2^(n-2) := by
    calc
      2^n = 2^(2+(n-2)) := congrArg (2^·) (by omega)
      _ = _ := by rw [pow_add]; rfl
  have g := Nat.mul_le_mul_right (2^(n-2)) hv
  have a : 2^n ≤ 4 * deficit v n := by omega
  unfold fraction
  rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul,mul_comm]
  exact_mod_cast a

theorem three_floor (hz : Arm v n z) (hw : Arm v m w) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hv : v ≤ 3) : 15/64 ≤ error z w := by
  have h := arms hz hw (few_fraction hn hv) (few_fraction hm hv)
  norm_num [price] at h
  linarith

/-- Start at an adjacent pair. Each nearest-neighbor layer can add
at most one site at each end of the backwards interval. -/
theorem causal_span {layer : ℕ} (width : ℕ → ℕ) (start : width 0 ≤ 2)
    (locality : ∀ j, width (j+1) ≤ width j + 2) (stock : width (layer*(v-1)) ≤ n) :
    width (layer*(v-1)) ≤ min n (2+2*layer*(v-1)) := by
  have e (i : ℕ) : width i ≤ 2 + 2*i := by
    induction i with
    | zero => simpa using start
    | succ i ih => have := locality i; omega
  rw [mul_assoc]
  exact le_min stock (e _)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem twelve_table : ∀ k : Fin 13, 2 ≤ k.val →
    17 * 2^k.val ≤ 1024 * deficit 6 k.val := by decide

theorem twelve_fraction (hn : 2 ≤ n) (hu : n ≤ 12) :
    17/1024 ≤ fraction 6 n := by
  have e := twelve_table ⟨n,by omega⟩ hn
  unfold fraction
  rw [div_le_div_iff₀ (by norm_num) (by positivity),mul_comm _ (1024:ℝ)]
  exact_mod_cast e

theorem one_layer (hz : Arm 6 n z) (hw : Arm 6 m w) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (h₁ : n ≤ 12) (h₂ : m ≤ 12) :
    69343/4194304 ≤ error z w := by
  have h := arms hz hw (twelve_fraction hn h₁) (twelve_fraction hm h₂)
  norm_num [price] at h
  linarith

end Distinctions.Observer.Encounter
