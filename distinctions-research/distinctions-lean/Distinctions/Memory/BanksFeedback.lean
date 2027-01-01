module

public import Distinctions.Memory.Banks

@[expose] public section

/-!
# Exact finite transcript bounds under classical feedback

A context is a one-slot experiment. A bank starts afresh after observing
its first report, with the choice of continuation allowed to depend on
that report. Thus a conditional product can have a different alphabet at
every node. The set of possible contexts need not be finite.
-/

noncomputable section
namespace Distinctions.Memory.Banks
open Distinctions.FiniteProbInfo Finset

namespace Experiment

private def branch {Ω : Type} [Fintype Ω] {γ : Ω → Type} [∀ i, Fintype (γ i)]
    (P : Law Ω) (Q : ∀ i, Law (γ i)) : Law (Sigma γ) where
  mass z := P.mass z.1 * (Q z.1).mass z.2
  nonneg z := mul_nonneg (P.nonneg _) ((Q z.1).nonneg _)
  total := by
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum,Law.total,mul_one]

def follow (E : Experiment) (Q : E.Ω → Experiment) : Experiment where
  Ω := Σ z : E.Ω, (Q z).Ω
  finite := inferInstance
  blank := branch E.blank (fun z => (Q z).blank)
  pulse := branch E.pulse (fun z => (Q z).pulse)

theorem affinity_follow (E : Experiment) (Q : E.Ω → Experiment) :
    (E.follow Q).affinity =
      ∑ i, Real.sqrt (E.blank.mass i * E.pulse.mass i) * (Q i).affinity := by
  change (∑ z : Σ i : E.Ω, (Q i).Ω,
    Real.sqrt (E.blank.mass z.1 * (Q z.1).blank.mass z.2 *
      (E.pulse.mass z.1 * (Q z.1).pulse.mass z.2))) = _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [affinity,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_mul_mul_comm,Real.sqrt_mul (mul_nonneg (E.blank.nonneg i) (E.pulse.nonneg i))]

private def single : Law Unit where
  mass _ := 1
  nonneg _ := zero_le_one
  total := by simp

def empty : Experiment := ⟨Unit,inferInstance,single,single⟩

@[simp] theorem affinity_empty : empty.affinity = 1 := by
  change (∑ _ : Unit, Real.sqrt (1*1)) = 1
  simp

def repeatSlot (E : Experiment) : ℕ → Experiment
  | 0 => empty
  | n+1 => E.follow fun _ => E.repeatSlot n

theorem affinity_repeat (E : Experiment) (n : ℕ) :
    (E.repeatSlot n).affinity = E.affinity ^ n := by
  induction n with
  | zero => simp [repeatSlot]
  | succ n ih =>
    rw [repeatSlot,affinity_follow,← Finset.sum_mul,ih,pow_succ']
    rfl

theorem repeat_lower (E : Experiment) (n : ℕ) :
    1 - (1 - E.loss)^n ≤ (E.repeatSlot n).variation := by
  have h := (E.repeatSlot n).loss_le_variation
  rw [loss,affinity_repeat] at h
  rwa [loss,sub_sub_cancel]

end Experiment

variable {κ : Type*} {C : κ → Experiment} {n : ℕ} {E : Experiment}

/-- Legal experiments with exactly n slots. The same continuation rule
is used under both hypotheses. -/
inductive Bank (C : κ → Experiment) : ℕ → Experiment → Prop where
  | empty : Bank C 0 Experiment.empty
  | step {n : ℕ} (k : κ) (Q : (C k).Ω → Experiment) (h : ∀ i, Bank C n (Q i)) :
      Bank C (n+1) ((C k).follow Q)

theorem repeat_bank (C : κ → Experiment) (k : κ) (n : ℕ) :
    Bank C n ((C k).repeatSlot n) := by
  induction n with
  | zero => exact .empty
  | succ n ih => exact .step k _ (fun _ => ih)

/-- Supremum over all one-slot contexts. -/
def gap (C : κ → Experiment) := ⨆ k, (C k).loss

theorem loss_le_gap (C : κ → Experiment) (k : κ) : (C k).loss ≤ gap C :=
  le_ciSup (show BddAbove (Set.range fun i => (C i).loss) by
    exact ⟨1,by rintro _ ⟨j,rfl⟩;exact (C j).loss_le_one⟩) k

variable [Nonempty κ]

theorem gap_nonneg (C : κ → Experiment) : 0 ≤ gap C := by
  obtain ⟨k⟩ := ‹Nonempty κ›
  exact (C k).loss_nonneg.trans (loss_le_gap C k)

theorem gap_le_one (C : κ → Experiment) : gap C ≤ 1 :=
  ciSup_le fun i => (C i).loss_le_one

theorem Bank.affinity_floor (h : Bank C n E) :
    (1-gap C)^n ≤ E.affinity := by
  have hp := sub_nonneg.mpr (gap_le_one C)
  induction h with
  | empty => simp
  | @step n k Q _ ih =>
    rw [Experiment.affinity_follow,pow_succ']
    have hk : 1-gap C ≤ (C k).affinity := by
      have ht := loss_le_gap C k
      unfold Experiment.loss at ht
      linarith
    apply (mul_le_mul_of_nonneg_right hk (pow_nonneg hp n)).trans
    rw [Experiment.affinity,Finset.sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i) (Real.sqrt_nonneg _)

theorem Bank.upper_sq (h : Bank C n E) :
    E.variation^2 ≤ 1-(1-gap C)^(2*n) := by
  apply E.variation_sq.trans
  rw [mul_comm 2 n,pow_mul]
  exact sub_le_sub_left (pow_le_pow_left₀
    (pow_nonneg (sub_nonneg.mpr (gap_le_one C)) _) h.affinity_floor _) _

theorem Bank.upper (h : Bank C n E) :
    E.variation ≤ Real.sqrt (1-(1-gap C)^(2*n)) :=
  Real.le_sqrt_of_sq_le h.upper_sq

theorem Bank.linear_sq (h : Bank C n E) :
    E.variation^2 ≤ 2*n*gap C := by
  have hh := one_add_mul_le_pow (a := -gap C) (by linarith [gap_le_one C]) (2*n)
  rw [← sub_eq_add_neg,Nat.cast_mul,Nat.cast_ofNat] at hh
  linarith [h.upper_sq]

end Distinctions.Memory.Banks
