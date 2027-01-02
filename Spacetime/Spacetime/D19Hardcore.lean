module

public import Spacetime.D19Exposure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! Sampling k distinct slots without replacement.
The product moment bound below is a finite elementary symmetric mean
inequality. A direct proof by removing a marked slot and Cauchy–Schwarz. -/

namespace Collective19.Hardcore
noncomputable section
open Real Finset
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem reindex (k : ℕ) (G : Finset X → X → ℝ) :
    (∑ s ∈ powersetCard (k+1) univ, ∑ i ∈ s, G s i) =
    ∑ s ∈ powersetCard k univ, ∑ i ∈ sᶜ, G (insert i s) i := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun ⟨s,i⟩ _ => ⟨s.erase i,i⟩) (fun ⟨s,i⟩ _ => ⟨insert i s,i⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s,i⟩ hs
    simp only [mem_sigma, mem_powersetCard_univ, mem_compl] at hs ⊢
    simp [card_erase_of_mem hs.2, hs.1]
  · rintro ⟨s,i⟩ hs
    simp only [mem_sigma, mem_powersetCard_univ, mem_compl] at hs ⊢
    simp [card_insert_of_notMem hs.2, hs.1]
  · rintro ⟨s,i⟩ hs
    simp only [mem_sigma] at hs
    simp [insert_erase hs.2]
  · rintro ⟨s,i⟩ hs
    simp only [mem_sigma, mem_compl] at hs
    simp [erase_insert hs.2]
  · rintro ⟨s,i⟩ hs
    simp only [mem_sigma] at hs
    simp [insert_erase hs.2]

def symmSum (f : X → ℝ) (k : ℕ) : ℝ :=
  ∑ s ∈ powersetCard k univ, ∏ i ∈ s, f i

theorem recur (f : X → ℝ) (k : ℕ) :
    ((k:ℝ)+1) * symmSum f (k+1) =
    ∑ s ∈ powersetCard k univ, (∏ i ∈ s, f i) * ∑ i ∈ sᶜ, f i := by
  have h := reindex k (fun s _ => ∏ j ∈ s, f j)
  refine Eq.trans ?_ (Eq.trans h ?_)
  · unfold symmSum
    rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [sum_const, mem_powersetCard_univ.mp hs, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  · refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [prod_insert (mem_compl.mp hi), mul_comm]

omit [Fintype X] [DecidableEq X] in
theorem cs (f : X → ℝ) (s : Finset X) :
    (∑ i ∈ s, f i)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, (f i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using h

def debt (f : X → ℝ) (k : ℕ) (s : Finset X) (i : X) : ℝ :=
  (∏ j ∈ s, f j) * ((∑ j ∈ sᶜ, f j) - ((Fintype.card X:ℝ)-k) * f i)

theorem tail (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (k : ℕ)
    (s : Finset X) (hs : s.card = k) :
    (∑ i ∈ sᶜ, debt f (k+1) (insert i s) i) ≤ 0 := by
  have hk : k ≤ Fintype.card X := hs ▸ card_le_univ s
  have e : (∑ i ∈ sᶜ, debt f (k+1) (insert i s) i) =
      (∏ j ∈ s, f j) * ((∑ i ∈ sᶜ, f i)^2 - (sᶜ.card:ℝ) * ∑ i ∈ sᶜ, (f i)^2) := by
    rw [sq, sum_mul, mul_sum, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    unfold debt
    rw [prod_insert (mem_compl.mp hi), compl_insert, sum_erase_eq_sub hi, card_compl,
      hs, Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
    ring
  rw [e]
  exact mul_nonpos_of_nonneg_of_nonpos (prod_nonneg fun i _ => hf i) (sub_nonpos.mpr (cs f _))

theorem weighted (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (k : ℕ) :
    (∑ s ∈ powersetCard k univ, ∑ i ∈ s, debt f k s i) ≤ 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [reindex]
    exact sum_nonpos fun s hs => tail f hf k s (mem_powersetCard_univ.mp hs)


theorem ratio (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (k : ℕ) :
    (Fintype.card X:ℝ) * (((k:ℝ)+1) * symmSum f (k+1)) ≤
       ((Fintype.card X:ℝ) - k) * (∑ i, f i) * symmSum f k := by
  rw [← sub_nonpos, recur]
  conv => lhs; rhs; unfold symmSum
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine le_trans (sum_le_sum ?_) (weighted f hf k)
  intro s hs
  apply le_of_eq
  unfold debt
  rw [← mul_sum, sum_sub_distrib, sum_const, mem_powersetCard_univ.mp hs, nsmul_eq_mul,
    ← mul_sum, ← sum_add_sum_compl s f]
  ring

theorem maclaurin [Nonempty X] (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    {μ : ℝ} (hμ : 0 ≤ μ) (ht : ∑ i, f i ≤ (Fintype.card X:ℝ) * μ)
    (k : ℕ) (hk : k ≤ Fintype.card X) :
    symmSum f k ≤ ((Fintype.card X).choose k:ℝ) * μ^k := by
  induction k with
  | zero => simp [symmSum]
  | succ k ih =>
    have hk' := Nat.le_of_succ_le hk
    have hN : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
    have ha : 0 ≤ (Fintype.card X:ℝ) - k := sub_nonneg.mpr (Nat.cast_le.mpr hk')
    have he := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq (Fintype.card X) k)
    push_cast [Nat.cast_sub hk'] at he
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
    apply le_of_mul_le_mul_left _ hN
    refine le_trans (ratio f hf k) ?_
    have hp : 0 ≤ symmSum f k := sum_nonneg fun s _ => prod_nonneg fun a _ => hf a
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left ht ha) (ih hk') hp
      (by positivity)) ?_
    rw [pow_succ]
    linarith only [congrArg (fun z : ℝ => z * (Fintype.card X:ℝ) * μ^k * μ) he]


def touched (B S : Finset X) : ℝ :=
  ∑ i ∈ S, if i ∈ B then 1 else 0

theorem mgf [Nonempty X] (B : Finset X) {ρ t : ℝ}
    (hb : (B.card:ℝ) ≤ (Fintype.card X:ℝ)*ρ)
    (hρ : 0 ≤ ρ) (ht : 0 ≤ t) (k : ℕ) (hk : k ≤ Fintype.card X) :
    ∑ s ∈ powersetCard k univ, exp (t * touched B s) ≤
    ((Fintype.card X).choose k:ℝ) * (1+(exp t-1)*ρ)^k := by
  let f (i : X) := exp (t * (if i ∈ B then (1:ℝ) else 0))
  have hi : ∀ i, f i = 1 + (exp t-1) * (if i ∈ B then (1:ℝ) else 0) := by
    intro i
    unfold f
    split
    · rw [mul_one, mul_one]
      ring
    · simp
  have hq : 0 ≤ exp t - 1 := sub_nonneg.mpr (one_le_exp ht)
  have hμ : ∑ i, f i ≤ (Fintype.card X:ℝ)*(1+(exp t-1)*ρ) := by
    simp_rw [hi]
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have h : (∑ i, if i ∈ B then (1:ℝ) else 0) = B.card := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    rw [h]
    linarith only [mul_le_mul_of_nonneg_left hb hq]
  unfold touched
  simp_rw [mul_sum, exp_sum]
  exact maclaurin f (fun i => exp_pos _ |>.le) (by positivity) hμ k hk

abbrev Pop (X : Type*) [Fintype X] (k : ℕ) :=
  ↥(powersetCard k (univ : Finset X))

theorem hard_core [Nonempty X] {A Y : Type*} [Fintype A] [Fintype Y]
    (B : Y → Finset X) (k : ℕ) (hk : k ≤ Fintype.card X) {ρ t : ℝ}
    (hb : ∀ y, ((B y).card:ℝ) ≤ (Fintype.card X:ℝ)*ρ)
    (hρ : 0 ≤ ρ) (ht : 0 ≤ t)
    (w u : A → ℝ) (q : A → Y × Pop X k → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hu : ∀ a, 0 < u a) (h1 : ∑ a, w a = 1) (hq : ∀ a x, 0 ≤ q a x)
    (hr : ∀ a, ∑ x, q a x = 1)
    (v : Y → ℝ) (hv : ∀ y, 0 ≤ v y) (hv1 : ∑ y, v y = 1)
    (htrace : ∀ y s, transfer q u (y,s) = v y / ((Fintype.card X).choose k:ℝ)) :
    t * ∑ x, transfer q w x * touched (B x.1) x.2.val ≤
    deficit w u + (k:ℝ)*log (1 + (exp t - 1) * ρ) := by
  have hp : 0 ≤ exp t - 1 := sub_nonneg.mpr (one_le_exp ht)
  let Z := (1 + (exp t - 1)*ρ)^k
  have hZ : 0 < Z := by unfold Z; positivity
  have hN : 0 < ((Fintype.card X).choose k:ℝ) := by
    exact_mod_cast Nat.choose_pos hk
  let score (x : Y × Pop X k) := t * touched (B x.1) x.2.val
  have bound : ∑ x, transfer q u x * exp (score x) ≤ Z := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ y, v y * Z := by
        refine sum_le_sum fun y _ => ?_
        simp only [score, htrace]
        rw [← mul_sum]
        have hs : (∑ s : Pop X k, exp (t * touched (B y) s.val)) =
            ∑ s ∈ powersetCard k univ, exp (t * touched (B y) s) := by
          exact sum_attach _ (fun s => exp (t * touched (B y) s))
        rw [hs]
        refine le_trans (mul_le_mul_of_nonneg_left (mgf (B y) (hb y) hρ ht k hk)
            (div_nonneg (hv y) hN.le)) ?_
        change v y / ((Fintype.card X).choose k:ℝ) * (((Fintype.card X).choose k:ℝ)*Z) ≤ _
        apply le_of_eq
        field_simp
      _ = Z := by rw [← sum_mul, hv1, one_mul]
  have h := gibbs w u q score hw hu h1 hq hr hZ bound
  unfold Z at h
  rw [Real.log_pow] at h
  rw [mul_sum]
  refine le_trans (le_of_eq ?_) h
  exact sum_congr rfl fun x _ => by unfold score; ring

#print axioms reindex
#print axioms recur
#print axioms cs
#print axioms tail
#print axioms weighted
#print axioms ratio
#print axioms maclaurin
#print axioms mgf
#print axioms hard_core
end
end Collective19.Hardcore
