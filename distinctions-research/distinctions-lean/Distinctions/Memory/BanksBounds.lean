module

public import Distinctions.Memory.BanksFeedback

@[expose] public section

/-!
# The optimal finite bank and a separation construction

The supremum need not be achieved by any one-slot context. Taking closure
of the attainable losses suffices for the lower bound. For separation it
is convenient to repeat one available test about t / loss times. The
resulting estimate also works when the designated click rate q is zero.
-/

noncomputable section
namespace Distinctions.Memory.Banks

variable {κ : Type*} [Nonempty κ] {C : κ → Experiment} {n : ℕ} {E : Experiment}

def advantages (C : κ → Experiment) (n : ℕ) :=
  {v : ℝ | ∃ E, Bank C n E ∧ E.variation = v}

theorem advantages_nonempty (C : κ → Experiment) (n : ℕ) : (advantages C n).Nonempty := by
  obtain ⟨k⟩ := ‹Nonempty κ›
  exact ⟨_,_,repeat_bank C k n,rfl⟩

omit [Nonempty κ] in
theorem advantages_bounded (C : κ → Experiment) (n : ℕ) : BddAbove (advantages C n) := by
  refine ⟨1,?_⟩
  rintro _ ⟨E,_,rfl⟩
  exact E.variation_le_one

theorem optimal_bounds (C : κ → Experiment) (n : ℕ) :
    1-(1-gap C)^n ≤ sSup (advantages C n) ∧
      sSup (advantages C n) ≤ Real.sqrt (1-(1-gap C)^(2*n)) := by
  constructor
  · let A := Set.range fun k => (C k).loss
    have hb : BddAbove A := by
      refine ⟨1,?_⟩
      rintro _ ⟨k,rfl⟩
      exact (C k).loss_le_one
    have hs : A ⊆ {t : ℝ | 1-(1-t)^n ≤ sSup (advantages C n)} := by
      rintro _ ⟨k,rfl⟩
      exact ((C k).repeat_lower n).trans (le_csSup (advantages_bounded C n)
        ⟨_,repeat_bank C k n,rfl⟩)
    exact closure_minimal hs (isClosed_le (by fun_prop) continuous_const)
      (csSup_mem_closure (Set.range_nonempty _) hb)
  · apply csSup_le (advantages_nonempty C n)
    rintro _ ⟨E,h,rfl⟩
    exact h.upper

/-- A uniform single-slot inequality gives the advertised square-root
bound even for a feedback bank. -/
theorem Bank.small_signal (h : Bank C n E) {B q : ℝ} (hg : gap C ≤ B*q) :
    E.variation ≤ Real.sqrt (2*B*((n:ℝ)*q)) := by
  apply Real.le_sqrt_of_sq_le
  apply h.linear_sq.trans
  exact (mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*(n:ℝ) by positivity)).trans
    (le_of_eq (by ring))

/-- A rational upper bound on the affinity of independent repetitions. -/
theorem affinity_decay (E : Experiment) (n : ℕ) :
    (E.repeatSlot n).affinity ≤ 1/(1+n*E.loss) := by
  have hl := E.loss_nonneg
  have hu := E.loss_le_one
  rw [Experiment.affinity_repeat,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (a := E.loss) (by linarith) n)
    (pow_nonneg E.affinity_nonneg n)).trans
  rw [← mul_pow]
  apply pow_le_one₀ (mul_nonneg E.affinity_nonneg (by positivity))
  unfold Experiment.loss
  nlinarith [sq_nonneg (1-E.affinity)]

private theorem amplification {q t : ℝ} (hq : 0 ≤ q) (ht : 1 ≤ t)
    {l : ℝ} (hl : l ≤ 1) (h : t^2*q < l) :
    ∃ n : ℕ, (n:ℝ)*q ≤ 2/t ∧ t ≤ (n:ℝ)*l := by
  have ht' : 0 < t := by linarith
  have hl' : 0 < l := (show 0 ≤ t^2*q by positivity).trans_lt h
  let n := ⌈t/l⌉₊
  have h1 : t ≤ (n:ℝ)*l := (div_le_iff₀ hl').mp (Nat.le_ceil _)
  have h2 : (n:ℝ)*l ≤ 2*t := by
    have he : (n:ℝ) < t/l + 1 := Nat.ceil_lt_add_one (by positivity)
    have hle := (lt_div_iff₀ hl').mp (show (n:ℝ)-1 < t/l by linarith)
    linarith
  refine ⟨n,?_,h1⟩
  rw [le_div_iff₀ ht']
  apply le_of_mul_le_mul_right _ ht'
  nlinarith only [h2,mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg n)]

/-- A large gap yields an available context whose repetitions separate
the hypotheses while keeping the designated bank nearly dark. -/
theorem separate {q t : ℝ} (hq : 0 ≤ q) (ht : 1 ≤ t) (h : t^2*q < gap C) :
    ∃ (k : κ) (n : ℕ), (n:ℝ)*q ≤ 2/t ∧
      1 - 1/t ≤ ((C k).repeatSlot n).variation := by
  obtain ⟨k,hk⟩ := exists_lt_of_lt_ciSup h
  obtain ⟨n,hq',hn⟩ := amplification hq ht (C k).loss_le_one hk
  refine ⟨k,n,hq',?_⟩
  apply le_trans _ ((C k).repeatSlot n).loss_le_variation
  apply sub_le_sub_left
  exact (affinity_decay _ _).trans (one_div_le_one_div_of_le (by linarith) (by linarith))

end Distinctions.Memory.Banks
