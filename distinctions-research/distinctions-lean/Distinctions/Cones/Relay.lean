module

public import Distinctions.Core.FiniteProbInfo

@[expose] public section

/-!
# Allocating controlled relays (Signals and cones, §3)

The input is a single-crossing coefficient per link. The model assumes that
a second crossing can relay perfectly and independent single crossings
multiply. We optimize all allocations, including overspending on one link.
No claim about arbitrary local quantum channels is implicit in this definition.
-/

noncomputable section
namespace Distinctions.Cones
open Finset

variable {h T : ℕ}

/-- A schedule that reaches the other end. A missing link yields zero signal
and is omitted from the attainable set for T ≥ h. -/
def Feasible (T : ℕ) (n : Fin h → ℕ) : Prop := (∀ i, 1 ≤ n i) ∧ ∑ i, n i ≤ T

def singles (n : Fin h → ℕ) := univ.filter fun i => n i = 1

def relay (c : Fin h → ℝ) (n : Fin h → ℕ) := ∏ i ∈ singles n, c i

def distances (T : ℕ) (c : Fin h → ℝ) := {r | ∃ n, Feasible T n ∧ relay c n = r}

theorem forced_singles {n : Fin h → ℕ} (hn : Feasible T n) :
    2*h - T ≤ (singles n).card := by
  have hsum : (∑ _ : Fin h, 2 : ℕ) ≤ ∑ i, (n i + if n i = 1 then 1 else 0) := by
    refine sum_le_sum fun i _ => ?_
    have := hn.1 i
    split <;> omega
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib, ← card_filter] at hsum
  have := hn.2
  unfold singles
  omega

theorem spend (ht : h ≤ T) :
    ∃ n : Fin h → ℕ, Feasible T n ∧ (singles n).card = 2*h-T := by
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin h)))
    (show 2*h-T ≤ (univ : Finset (Fin h)).card by rw [card_univ, Fintype.card_fin]; omega)
  let n (i : Fin h) := if i ∈ s then 1 else 2
  have he : singles n = s := by ext i; by_cases hi : i ∈ s <;> simp [singles, n, hi]
  refine ⟨n, ⟨fun i => by unfold n; split <;> omega, ?_⟩, by rw [he, hs]⟩
  have hsum : (∑ i, (n i + if n i = 1 then 1 else 0)) = ∑ _ : Fin h, 2 := by
    refine sum_congr rfl fun i _ => ?_
    unfold n
    split <;> decide
  rw [sum_add_distrib, ← card_filter, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hc : (singles n).card = 2*h-T := by rw [he, hs]
  unfold singles at hc
  omega

theorem relay_exact (ht : h ≤ T) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    IsGreatest (distances T (fun _ : Fin h => r)) (r^(2*h-T)) := by
  constructor
  · obtain ⟨n, hn, hs⟩ := spend ht
    exact ⟨n, hn, by simp [relay, hs]⟩
  · rintro _ ⟨n, hn, rfl⟩
    rw [relay, prod_const]
    exact pow_le_pow_of_le_one hr hr' (forced_singles hn)

theorem relay_floor (ht : h ≤ T) {c : Fin h → ℝ} (hc : ∀ i, 1/2 ≤ c i) :
    ∃ r ∈ distances T c, (1/2 : ℝ)^(2*h-T) ≤ r := by
  obtain ⟨n, hn, hs⟩ := spend ht
  refine ⟨_, ⟨n, hn, rfl⟩, ?_⟩
  rw [← hs, ← prod_const]
  exact prod_le_prod (by intros; norm_num) fun i _ => hc i

end Distinctions.Cones
