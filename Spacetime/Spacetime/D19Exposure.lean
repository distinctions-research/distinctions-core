module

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

@[expose] public section

/-!
Two orderings of a snapshot and a relative entropy budget for participation.
The transfer matrix can be an average over many observation times.
-/
namespace Collective19
noncomputable section
open Real Finset
open scoped Classical

variable {A X : Type*} [Fintype A] [Fintype X]

def deficit (w u : A → ℝ) : ℝ := ∑ a, w a * log (w a / u a)
def transfer (q : A → X → ℝ) (w : A → ℝ) (x : X) : ℝ :=
  ∑ a, w a * q a x

theorem price {w u Z : ℝ} (hw : 0 ≤ w) (hu : 0 < u) (hZ : 0 < Z) (s : ℝ) :
    w * s ≤ w * log (w/u) + w * log Z + (u * exp s) / Z - w := by
  rcases eq_or_lt_of_le hw with h|h
  · subst w
    simp only [zero_mul, zero_add, sub_zero]
    positivity
  have ht := Real.log_le_sub_one_of_pos (show 0 < u * exp s / (Z*w) by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hu.ne' (exp_pos s).ne',
    log_exp, Real.log_mul hZ.ne' h.ne'] at ht
  rw [Real.log_div h.ne' hu.ne']
  have hmul := mul_le_mul_of_nonneg_right ht hw
  rw [sub_mul, sub_mul, one_mul, show (u * exp s / (Z*w)) * w = (u * exp s) / Z by field_simp] at hmul
  linarith only [hmul]

theorem gibbs (w u : A → ℝ) (q : A → X → ℝ) (s : X → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hu : ∀ a, 0 < u a) (h1 : ∑ a, w a = 1)
    (hq : ∀ a x, 0 ≤ q a x) (hr : ∀ a, ∑ x, q a x = 1)
    {Z : ℝ} (hZ : 0 < Z) (hbound : ∑ x, transfer q u x * exp (s x) ≤ Z) :
    ∑ x, transfer q w x * s x ≤ deficit w u + log Z := by
  let g (a : A) := w a * log (w a/u a) + w a * log Z - w a
  have row : ∀ x, transfer q w x * s x ≤
      ∑ a, q a x * g a + transfer q u x * exp (s x) / Z := by
    intro x
    unfold transfer
    rw [sum_mul, sum_mul, div_eq_mul_inv, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    have step := mul_le_mul_of_nonneg_left (price (hw a) (hu a) hZ (s x)) (hq a x)
    unfold g
    rw [div_eq_mul_inv (u a * exp (s x)) Z] at step
    linarith only [step]
  have step := sum_le_sum (s := univ) (fun x _ => row x)
  rw [sum_add_distrib, sum_comm (f := fun x a => q a x * g a)] at step
  have e : (∑ a, ∑ x, q a x * g a) = deficit w u + log Z - 1 := by
    simp_rw [← sum_mul, hr, one_mul]
    unfold g deficit
    rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, h1, one_mul]
  rw [e] at step
  have h' : (∑ x, transfer q u x * exp (s x) / Z) ≤ 1 := by
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul, ← div_eq_mul_inv, div_le_iff₀ hZ, one_mul]
    exact hbound
  linarith only [step, h']

/-- Indicator of a prior partner in the viewing order. -/
def prior {k : ℕ} (R : X → X → Prop) (x : Fin k → X) (i : Fin k) : ℝ :=
  if ∃ j, j < i ∧ R (x i) (x j) then 1 else 0

def seen {k : ℕ} (R : X → X → Prop) (x : Fin k → X) : ℝ :=
  ∑ i, prior R x i

def participants {k : ℕ} (R : X → X → Prop) (x : Fin k → X) : ℝ :=
  ∑ i, if ∃ j, j ≠ i ∧ R (x i) (x j) then 1 else 0

omit [Fintype X] in
theorem two_orders {k : ℕ} (R : X → X → Prop) (x : Fin k → X) :
    participants R x ≤ seen R x + seen R (x ∘ Fin.rev) := by
  have reindex : (∑ i, prior R (x ∘ Fin.rev) (Fin.rev i)) = seen R (x ∘ Fin.rev) :=
    Equiv.sum_comp (Fin.revPerm (n := k)) (prior R (x ∘ Fin.rev))
  rw [← reindex]
  unfold participants seen
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold prior
  simp only [Function.comp_apply, Fin.rev_rev]
  by_cases h : ∃ j, j ≠ i ∧ R (x i) (x j)
  · rw [ite_eq_left h]
    obtain ⟨j,hj,hR⟩ := h
    rcases lt_or_gt_of_ne hj with hji|hij
    · rw [ite_eq_left (show ∃ j, j < i ∧ R (x i) (x j) from ⟨j,hji,hR⟩)]
      split <;> norm_num
    · have hrev : ∃ j, j < i.rev ∧ R (x i) (x j.rev) := by
        exact ⟨j.rev, Fin.rev_lt_rev.mpr hij, by simpa only [Fin.rev_rev]⟩
      rw [ite_eq_left hrev]
      split <;> norm_num
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

def lastHit {k : ℕ} (R : X → X → Prop) (x : Fin k → X) (y : X) : ℝ :=
  if ∃ j, R y (x j) then 1 else 0

omit [Fintype X] in
theorem append {k : ℕ} (R : X → X → Prop) (x : Fin k → X) (y : X) :
    seen R ((Fin.snocEquiv (fun _ : Fin (k+1) => X)) (y,x)) =
      seen R x + lastHit R x y := by
  unfold seen prior lastHit
  rw [Fin.snocEquiv_apply, Fin.sum_univ_castSucc]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun i _ => ?_
    simp only [Fin.snoc_castSucc]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨j,hj,hR⟩
      obtain ⟨l, rfl⟩ := Fin.eq_castSucc_of_ne_last
        (Fin.lt_last_iff_ne_last.mp (lt_trans hj (Fin.castSucc_lt_last i)))
      exact ⟨l, Fin.castSucc_lt_castSucc_iff.mp hj, by simpa only [Fin.snoc_castSucc] using hR⟩
    · rintro ⟨j,hj,hR⟩
      exact ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hj, by simpa only [Fin.snoc_castSucc]⟩
  · simp only [Fin.snoc_last]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨j,hj,hR⟩
      obtain ⟨l, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.lt_last_iff_ne_last.mp hj)
      exact ⟨l, by simpa only [Fin.snoc_castSucc] using hR⟩
    · rintro ⟨j,hR⟩
      exact ⟨j.castSucc,Fin.castSucc_lt_last j, by simpa only [Fin.snoc_castSucc]⟩


def neigh (R : X → X → Prop) (x : X) : ℝ :=
  ∑ y, if R y x then 1 else 0

theorem earlier_union {k : ℕ} (R : X → X → Prop) (x : Fin k → X)
    {b : ℝ} (hR : ∀ z, neigh R z ≤ b) :
    ∑ y, lastHit R x y ≤ (k:ℝ) * b := by
  calc
    _ ≤ ∑ y, ∑ j, if R y (x j) then (1:ℝ) else 0 := by
      refine sum_le_sum fun y _ => ?_
      have nonneg : ∀ j ∈ (univ : Finset (Fin k)), (0:ℝ) ≤
          if R y (x j) then 1 else 0 := by intro j _; split <;> norm_num
      unfold lastHit
      split
      · rename_i h
        obtain ⟨j,hj⟩ := h
        simpa only [ite_eq_left hj] using single_le_sum nonneg (mem_univ j)
      · exact sum_nonneg nonneg
    _ ≤ _ := by
      rw [sum_comm]
      have s := sum_le_sum (s := univ) fun j _ => hR (x j)
      simpa only [neigh, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using s

theorem earlier_mgf {k : ℕ} (R : X → X → Prop) (x : Fin k → X)
    {b t : ℝ} (hR : ∀ z, neigh R z ≤ b) (ht : 0 ≤ t) :
    ∑ y, exp (t * lastHit R x y) ≤
    (Fintype.card X:ℝ) + (exp t - 1) * ((k:ℝ)*b) := by
  have hstep : ∀ y, exp (t * lastHit R x y) = 1 + (exp t - 1) * lastHit R x y := by
    intro y
    unfold lastHit
    split
    · rw [mul_one, mul_one]
      ring
    · rw [mul_zero, exp_zero, mul_zero, add_zero]
  simp_rw [hstep]
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (earlier_union R x hR) (sub_nonneg.mpr (one_le_exp ht))) _

theorem partition (R : X → X → Prop) {b t ρ : ℝ}
    (hR : ∀ z, neigh R z ≤ b) (hb : 0 ≤ b) (ht : 0 ≤ t) (hρ : 0 ≤ ρ)
    (k : ℕ) (hk : ((k-1 : ℕ) : ℝ)*b ≤ (Fintype.card X:ℝ)*ρ) :
    (∑ x : Fin k → X, exp (t * seen R x)) ≤
    ((Fintype.card X:ℝ) * (1 + (exp t - 1)*ρ))^k := by
  induction k with
  | zero =>
    simp [seen]
  | succ k ih =>
    have hk' : (k:ℝ)*b ≤ (Fintype.card X:ℝ)*ρ := by simpa using hk
    have hle : ((k-1 : ℕ) : ℝ)*b ≤ (Fintype.card X:ℝ)*ρ :=
      le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hb) hk'
    let c := (Fintype.card X:ℝ) * (1 + (exp t - 1)*ρ)
    have hq : 0 ≤ exp t - 1 := sub_nonneg.mpr (one_le_exp ht)
    have hc : 0 ≤ c := by unfold c; positivity
    have rec_step (x : Fin k → X) :
        (∑ y : X, exp (t * seen R ((Fin.snocEquiv (fun _ : Fin (k+1) => X)) (y,x)))) ≤
        exp (t * seen R x)*c := by
      simp_rw [append, mul_add, exp_add, ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      refine le_trans (earlier_mgf R x hR ht) ?_
      unfold c
      linarith only [mul_le_mul_of_nonneg_left hk' hq]
    rw [← (Fin.snocEquiv (fun _ : Fin (k+1) => X)).sum_comp
      (fun x => exp (t * seen R x)), Fintype.sum_prod_type, sum_comm, pow_succ]
    refine le_trans (sum_le_sum fun x _ => rec_step x) ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (ih hle) hc


theorem snapshot [Nonempty X] {k : ℕ} (R : X → X → Prop)
    {b t ρ : ℝ} (hR : ∀ z, neigh R z ≤ b) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hρ : 0 ≤ ρ) (hk : ((k-1 : ℕ) : ℝ)*b ≤ (Fintype.card X:ℝ)*ρ)
    (w u : A → ℝ) (q : A → (Fin k → X) → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hu : ∀ a, 0 < u a) (h1 : ∑ a, w a = 1) (hq : ∀ a x, 0 ≤ q a x)
    (hr : ∀ a, ∑ x, q a x = 1)
    (htrace : ∀ x, transfer q u x = 1 / (Fintype.card X:ℝ)^k) :
    (t/2) * ∑ x, transfer q w x * participants R x ≤
    deficit w u + (k:ℝ)*log (1 + (exp t - 1) * ρ) := by
  have hX : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  have hq' : 0 ≤ exp t - 1 := sub_nonneg.mpr (one_le_exp ht)
  let Z := (1 + (exp t - 1)*ρ)^k
  have hZ : 0 < Z := by unfold Z; positivity
  have hg (e : Equiv.Perm (Fin k → X)) :
      (∑ x, transfer q w x * (t * seen R (e x))) ≤ deficit w u + log Z := by
    refine gibbs w u q (fun x => t * seen R (e x)) hw hu h1 hq hr hZ ?_
    simp_rw [htrace, ← mul_sum]
    rw [Equiv.sum_comp e (fun x => exp (t * seen R x))]
    have bound := partition R hR hb ht hρ k hk
    rw [mul_pow] at bound
    refine le_trans (mul_le_mul_of_nonneg_left bound (by positivity)) ?_
    change (1 / (Fintype.card X:ℝ)^k) * ((Fintype.card X:ℝ)^k * Z) ≤ Z
    apply le_of_eq
    field_simp
  have aux : t * ∑ x, transfer q w x * participants R x ≤
       ∑ x, transfer q w x * (t * seen R x) +
       ∑ x, transfer q w x * (t * seen R (x ∘ Fin.rev)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have htx : 0 ≤ transfer q w x := by
      unfold transfer
      exact sum_nonneg fun a _ => mul_nonneg (hw a) (hq a x)
    linarith only [mul_le_mul_of_nonneg_left (two_orders R x) (mul_nonneg ht htx)]
  have hf := hg (Equiv.refl _)
  have hg' := hg (Equiv.arrowCongr (Fin.revPerm (n:=k)) (Equiv.refl X))
  change (∑ x, transfer q w x * (t * seen R x)) ≤ _ at hf
  change (∑ x, transfer q w x * (t * seen R (x ∘ Fin.rev))) ≤ _ at hg'
  unfold Z at hf hg'
  rw [Real.log_pow] at hf hg'
  linarith only [hf,hg',aux]

theorem concentrated [Nonempty X] {k : ℕ} (R : X → X → Prop)
    {b ρ : ℝ} (hR : ∀ z, neigh R z ≤ b) (hb : 0 ≤ b)
    (hρ : 0 < ρ) (hle : ρ ≤ 1) (hk : ((k-1 : ℕ) : ℝ)*b ≤ (Fintype.card X:ℝ)*ρ)
    (w u : A → ℝ) (q : A → (Fin k → X) → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hu : ∀ a, 0 < u a) (h1 : ∑ a, w a = 1) (hq : ∀ a x, 0 ≤ q a x)
    (hr : ∀ a, ∑ x, q a x = 1)
    (htrace : ∀ x, transfer q u x = 1 / (Fintype.card X:ℝ)^k) :
    (log (1/ρ)/2) * ∑ x, transfer q w x * participants R x ≤
    deficit w u + (k:ℝ)*log 2 := by
  have ht : 0 ≤ log (1/ρ) := log_nonneg ((le_div_iff₀ hρ).mpr (by simpa using hle))
  have h := snapshot R hR hb ht hρ.le hk w u q hw hu h1 hq hr htrace
  have hi : 1 + (exp (log (1/ρ)) - 1)*ρ = 2-ρ := by
    rw [exp_log (by positivity), sub_mul, div_mul_cancel₀ _ hρ.ne']
    ring
  rw [hi] at h
  refine le_trans h (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
  exact Real.log_le_log (by linarith only [hle]) (by linarith only [hρ])

#print axioms price
#print axioms gibbs
#print axioms two_orders
#print axioms append
#print axioms earlier_union
#print axioms earlier_mgf
#print axioms partition
#print axioms snapshot
#print axioms concentrated
end
end Collective19
