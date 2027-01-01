module

public import Distinctions.Observer.EncounterEntropyGibbs

@[expose] public section

/-!
# Bounding the finite controller allowance

The row estimate includes empty reservoir fibers. We apply
the logarithm inequality only to strictly positive entries.
-/

noncomputable section
namespace Distinctions.Observer.EncounterEntropy

open Real

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem row_bound [Nonempty Y] (q : Y → ℝ) (hn : ∀ y, 0 ≤ q y) :
    (∑ y, q y) * log (∑ y, q y) - ∑ y, q y * log (q y) ≤
      (∑ y, q y) * log (Fintype.card Y) := by
  let m := ∑ y, q y
  let d := (Fintype.card Y : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 0 ≤ m := Finset.sum_nonneg (fun y _ => hn y)
  have h (y : Y) : q y * log m - q y * log (q y) ≤
      q y * log d + (m/d - q y) := by
    rcases (hn y).eq_or_lt with he|he
    · rw [← he]
      simpa using div_nonneg hm hd.le
    have hmy : q y ≤ m := Finset.single_le_sum (fun z _ => hn z) (Finset.mem_univ y)
    have hmp := he.trans_le hmy
    have hh := mul_le_mul_of_nonneg_right
      (Real.log_le_sub_one_of_pos (div_pos (div_pos hmp hd) he)) he.le
    rw [Real.log_div (div_pos hmp hd).ne' he.ne',Real.log_div hmp.ne' hd.ne',
      sub_mul _ 1,div_mul_cancel₀ _ he.ne'] at hh
    linarith
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun y _ => h y)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  have hx : d * (m/d) = m := mul_div_cancel₀ m hd.ne'
  change m * log m - _ ≤ m * log d + (d * (m/d) - m) at hh
  rw [hx,sub_self,add_zero] at hh
  exact hh

variable {G B : Type*} [Fintype G] [Fintype B] [Nonempty B]

theorem capacity (p : X → G × B → ℝ) (hn : ∀ x y, 0 ≤ p x y)
    (hp : ∑ x, source p x = 1) : controller p ≤ log (Fintype.card B) := by
  have h (g : G) : reservoir p g * log (reservoir p g) -
      ∑ b, matter p (g,b) * log (matter p (g,b)) ≤ reservoir p g * log (Fintype.card B) :=
    row_bound (fun b => matter p (g,b)) (fun b => Finset.sum_nonneg (fun x _ => hn x (g,b)))
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun g _ => h g)
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,reservoir_norm p hp,one_mul] at hh
  rw [controller,entropy,entropy,Fintype.sum_prod_type]
  linarith

theorem finite_comparison [Nonempty X] (σ : Equiv.Perm X) (τ : X → Equiv.Perm (G × B))
    (p : X → G × B → ℝ) (E : G → ℝ) (β c : ℝ) (hn : ∀ x y, 0 ≤ p x y)
    (hp : ∑ x, source p x = 1) (hg : ∀ g, reservoir p g = exp (-β * E g - c))
    {L : ℝ} (floor_out : L ≤ charge (move σ τ p)) :
    L - charge p + controller p - log (Fintype.card B)
      + divergence (reservoir (move σ τ p)) (reservoir p) ≤
      β * (mean E (reservoir (move σ τ p)) - mean E (reservoir p)) :=
  comparison σ τ p E β c hp hg floor_out
    (capacity _ (fun x y => hn (σ x) (τ x y)) (normalized σ τ p hp))

end Distinctions.Observer.EncounterEntropy
