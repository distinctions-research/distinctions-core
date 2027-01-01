module

public import Distinctions.Memory.BanksBounds

@[expose] public section

/-!
# What a Memory Must Do, Theorem 4

Each stage can offer a different nonempty set of contexts. There is
no bound on the size of those sets. The reference rates q may vanish.
Vanishing total reference exposure forces all banks to guess at chance
exactly when no subsequence allows reliable discrimination.
-/

noncomputable section
namespace Distinctions.Memory.Banks
open Filter Topology Asymptotics

variable {κ : ℕ → Type*} [∀ n, Nonempty (κ n)]
    {C : ∀ n, κ n → Experiment} {q : ℕ → ℝ}

/-- The cost Nq along a strictly increasing sequence of stages. -/
def Dark (q : ℕ → ℝ) (φ N : ℕ → ℕ) : Prop :=
  Tendsto (fun i => (N i : ℝ) * q (φ i)) atTop (𝓝 0)

/-- Existence of a reliable alternative bank along some dark subsequence. -/
def Reliable (C : ∀ n, κ n → Experiment) (q : ℕ → ℝ) : Prop :=
  ∃ (φ N : ℕ → ℕ) (E : ℕ → Experiment), StrictMono φ ∧ Dark q φ N ∧
    (∀ i, Bank (C (φ i)) (N i) (E i)) ∧
    Tendsto (fun i => (E i).guess) atTop (𝓝 1)

/-- Every dark subsequence is asymptotically uninformative. -/
def Blind (C : ∀ n, κ n → Experiment) (q : ℕ → ℝ) : Prop :=
  ∀ (φ N : ℕ → ℕ) (E : ℕ → Experiment), StrictMono φ → Dark q φ N →
    (∀ i, Bank (C (φ i)) (N i) (E i)) →
    Tendsto (fun i => (E i).guess) atTop (𝓝 (1/2))

theorem blind_of_bigO (hq : ∀ i, 0 ≤ q i)
    (h : (fun i => gap (C i)) =O[atTop] q) : Blind C q := by
  intro φ N E hφ hd he
  obtain ⟨B,hB⟩ := isBigO_iff.mp h
  have hlim : Tendsto (fun i => Real.sqrt (2*B*((N i : ℝ)*q (φ i)))) atTop (𝓝 0) := by
    simpa using ((show Tendsto (fun i => (N i : ℝ) * q (φ i)) atTop (𝓝 0) from hd).const_mul
      (2*B)).sqrt
  have hv : Tendsto (fun i => (E i).variation) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun i => (E i).variation_nonneg)
    apply (hφ.tendsto_atTop.eventually hB).mono
    intro i hi
    apply (he i).small_signal
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hq _),abs_of_nonneg (gap_nonneg _)] using hi
  simpa only [Experiment.guess,add_zero] using (hv.const_add 1).div_const 2

omit [∀ n, Nonempty (κ n)] in
theorem Blind.not_reliable (h : Blind C q) : ¬ Reliable C q := by
  rintro ⟨φ,N,E,hφ,hd,he,ht⟩
  have := tendsto_nhds_unique (h φ N E hφ hd he) ht
  norm_num at this

private theorem large_at_arbitrary_stage (hq : ∀ i, 0 ≤ q i)
    (h : ¬ (fun i => gap (C i)) =O[atTop] q) (t : ℝ) (k : ℕ) :
    ∃ i ≥ k, t^2 * q i < gap (C i) := by
  by_contra! hn
  apply h
  apply IsBigO.of_bound (t^2)
  apply eventually_atTop.mpr
  refine ⟨k,fun i hi => ?_⟩
  simpa only [Real.norm_eq_abs,abs_of_nonneg (hq _),abs_of_nonneg (gap_nonneg _)]
    using hn i hi

private theorem large_subsequence (hq : ∀ i, 0 ≤ q i)
    (h : ¬ (fun i => gap (C i)) =O[atTop] q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i : ℕ, ((i:ℝ)+1)^2 * q (φ i) < gap (C (φ i)) := by
  choose u hu hp using fun k : ℕ => large_at_arbitrary_stage hq h (k+1) k
  have hut : Tendsto u atTop atTop :=
    tendsto_atTop_mono hu tendsto_id
  obtain ⟨ψ,hψ,hmono⟩ := strictMono_subseq_of_tendsto_atTop hut
  refine ⟨u ∘ ψ,hmono,fun i => ?_⟩
  apply lt_of_le_of_lt _ (hp (ψ i))
  apply mul_le_mul_of_nonneg_right _ (hq _)
  apply pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)+1)
  have hle : (i:ℝ) ≤ (ψ i:ℝ) := Nat.cast_le.mpr (hψ.id_le i)
  linarith

/-- If the O-bound fails, fixed repetition at each stage suffices.
The construction uses available contexts, without assuming the
single-slot supremum is attained. -/
theorem reliable_of_not_bigO (hq : ∀ i, 0 ≤ q i)
    (h : ¬ (fun i => gap (C i)) =O[atTop] q) : Reliable C q := by
  obtain ⟨φ,hφ,hg⟩ := large_subsequence hq h
  choose k N hq' hv using fun i => separate (C := C (φ i)) (hq (φ i)) (by simp : (1:ℝ) ≤ i+1) (hg i)
  let E (i : ℕ) := (C (φ i) (k i)).repeatSlot (N i)
  refine ⟨φ,N,E,hφ,?_,fun i => repeat_bank _ _ _,?_⟩
  · have hlim : Tendsto (fun i : ℕ => 2/((i:ℝ)+1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun i => mul_nonneg (Nat.cast_nonneg _) (hq _)) hq'
  · have hl : Tendsto (fun i : ℕ => 1 - 1/((i:ℝ)+1)) atTop (𝓝 1) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1:ℝ)
    have hd : Tendsto (fun i => (E i).variation) atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds hv
        (fun i => (E i).variation_le_one)
    have ht := (hd.const_add 1).div_const 2
    norm_num at ht
    exact ht

/-- The two conclusions of Theorem 4 together. -/
theorem bank_criterion (hq : ∀ i, 0 ≤ q i) :
    (¬ Reliable C q ↔ (fun i => gap (C i)) =O[atTop] q) ∧
      ((fun i => gap (C i)) =O[atTop] q ↔ Blind C q) := by
  have hn : ¬ Reliable C q → (fun i => gap (C i)) =O[atTop] q :=
    fun hr => by_contra fun h => hr (reliable_of_not_bigO hq h)
  exact ⟨⟨hn,fun h => (blind_of_bigO hq h).not_reliable⟩,
    ⟨blind_of_bigO hq,fun h => hn h.not_reliable⟩⟩

end Distinctions.Memory.Banks
