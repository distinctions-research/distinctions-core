module

public import Distinctions.Cones.Relay
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-!
# Heterogeneous controlled relays (Signals and cones, §3, equation (3a))

The optimal single crossings occur at the largest coefficients. Any choice
among equal coefficients works, and the comparison never divides by a
coefficient, so zeros are allowed. The result concerns the multiplicative
relay model of `Relay`.
-/

noncomputable section
namespace Distinctions.Cones
open Finset

variable {h T : ℕ} {c : Fin h → ℝ} {s t : Finset (Fin h)}

/-- Every selected coefficient dominates every unselected one. -/
def Strongest (c : Fin h → ℝ) (s : Finset (Fin h)) : Prop :=
  ∀ i ∈ s, ∀ j ∉ s, c j ≤ c i

/-- Maximize the sum to select a strongest subset. Exchanging one
selected and one unselected link proves the required ordering. -/
theorem strongest_exists (c : Fin h → ℝ) {k : ℕ} (hk : k ≤ h) :
    ∃ s, s.card = k ∧ Strongest c s := by
  obtain ⟨t,ht,hk'⟩ := exists_subset_card_eq (s := (univ : Finset (Fin h))) (n := k)
    (by simpa using hk)
  obtain ⟨s,hs,hmax⟩ := exists_max_image (powersetCard k univ) (fun u => ∑ i ∈ u, c i)
    ⟨t,mem_powersetCard.mpr ⟨ht,hk'⟩⟩
  have hs' := (mem_powersetCard.mp hs).2
  refine ⟨s,hs',?_⟩
  intro i hi j hj
  have hj' : j ∉ s.erase i := fun h => hj (mem_erase.mp h).2
  have hex : insert j (s.erase i) ∈ powersetCard k univ := by
    refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
    rw [card_insert_of_not_mem hj',card_erase_add_one hi,hs']
  have he := hmax _ hex
  rw [sum_insert hj',← add_sum_erase s c hi] at he
  exact le_of_add_le_add_right he

/-- Extra single crossings can only decrease the product. The common
factors are kept on both sides, including when they multiply to zero. -/
theorem Strongest.prod_le (hs : Strongest c s) (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1)
    (hcard : s.card ≤ t.card) : ∏ i ∈ t, c i ≤ ∏ i ∈ s, c i := by
  have hsize : (s \ t).card ≤ (t \ s).card := by
    have h₁ := card_sdiff_add_card_inter s t
    have h₂ := card_sdiff_add_card_inter t s
    rw [inter_comm t s] at h₂
    omega
  have hdiff : (∏ i ∈ t \ s, c i) ≤ ∏ i ∈ s \ t, c i := by
    rcases (s \ t).eq_empty_or_nonempty with he|hne
    · rw [he,prod_empty]
      exact prod_le_one (fun i _ => (hc i).1) (fun i _ => (hc i).2)
    obtain ⟨m,hm,hmin⟩ := exists_min_image (s \ t) c hne
    calc
      _ ≤ ∏ _i ∈ t \ s, c m := prod_le_prod (fun i _ => (hc i).1)
        (fun i hi => hs m (mem_sdiff.mp hm).1 i (mem_sdiff.mp hi).2)
      _ ≤ ∏ _i ∈ s \ t, c m := by
        rw [prod_const,prod_const]
        exact pow_le_pow_of_le_one (hc m).1 (hc m).2 hsize
      _ ≤ _ := prod_le_prod (fun _ _ => (hc m).1) hmin
  rw [← prod_sdiff (show s ∩ t ⊆ t from inter_subset_right),
    ← prod_sdiff (show s ∩ t ⊆ s from inter_subset_left),
    sdiff_inter_self_right,sdiff_inter_self_left]
  exact mul_le_mul_of_nonneg_right hdiff (prod_nonneg (fun i _ => (hc i).1))

/-- Use each selected link once and each remaining link twice. -/
def allocate (s : Finset (Fin h)) (i : Fin h) : ℕ := if i ∈ s then 1 else 2

@[simp] theorem singles_allocate (s : Finset (Fin h)) : singles (allocate s) = s := by
  ext i
  by_cases hi : i ∈ s <;> simp [singles,allocate,hi]

theorem allocate_cost (s : Finset (Fin h)) :
    (∑ i, allocate s i) + s.card = 2*h := by
  have he : (∑ i, (allocate s i + if i ∈ s then 1 else 0)) = ∑ _ : Fin h, 2 := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s <;> simp [allocate,hi]
  rw [sum_add_distrib,← card_filter,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
  have hf : (univ.filter (fun i => i ∈ s)) = s := by ext; simp
  rw [hf,mul_comm] at he
  exact he

theorem feasible_allocate (hs : s.card = 2*h-T) : Feasible T (allocate s) := by
  refine ⟨fun i => by unfold allocate; split <;> decide,?_⟩
  have := allocate_cost s
  omega

/-- The heterogeneous product formula, stated without sorting or
choosing a convention for ties. -/
theorem relay_heterogeneous (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1)
    (hs : s.card = 2*h-T) (hbest : Strongest c s) :
    IsGreatest (distances T c) (∏ i ∈ s, c i) := by
  constructor
  · exact ⟨allocate s,feasible_allocate hs,by rw [relay,singles_allocate]⟩
  · rintro _ ⟨n,hn,rfl⟩
    exact hbest.prod_le hc (hs.symm ▸ forced_singles hn)

/-- Existence of an optimal schedule at every feasible budget. The
actual cost is T up to the perfect-relay threshold and 2h thereafter. -/
theorem optimal_allocation (ht : h ≤ T) (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1) :
    ∃ s, s.card = 2*h-T ∧ Strongest c s ∧ Feasible T (allocate s) ∧
      (∑ i, allocate s i) = min T (2*h) ∧
      IsGreatest (distances T c) (relay c (allocate s)) := by
  obtain ⟨s,hs,hbest⟩ := strongest_exists c (k := 2*h-T) (by omega)
  refine ⟨s,hs,hbest,feasible_allocate hs,?_,?_⟩
  · have := allocate_cost s
    omega
  · rw [relay,singles_allocate]
    exact relay_heterogeneous hc hs hbest

/-- Equation (3a) in the paper's one-based indexing. The permutation
lists the physical links in nondecreasing order and a records the
ordered coefficients at positions 1 through h. Only those positions
of a occur in the formula. -/
theorem relay_sorted (ht : h ≤ T) (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1)
    (σ : Equiv.Perm (Fin h)) (hσ : Monotone (c ∘ σ))
    (a : ℕ → ℝ) (ha : ∀ i : Fin h, a (i.val + 1) = c (σ i)) :
    IsGreatest (distances T c) (∏ r ∈ Icc (T-h+1) h, a r) := by
  let rank (i : Fin h) := (σ.symm i).val + 1
  let s := univ.filter fun i => T-h+1 ≤ rank i
  have mem (i : Fin h) : i ∈ s ↔ T-h+1 ≤ rank i := by simp [s]
  have hmap (i : Fin h) (hi : i ∈ s) : rank i ∈ Icc (T-h+1) h :=
    mem_Icc.mpr ⟨(mem i).mp hi,(σ.symm i).isLt⟩
  have hinj (i : Fin h) (_ : i ∈ s) (j : Fin h) (_ : j ∈ s)
      (he : rank i = rank j) : i = j :=
    σ.symm.injective (Fin.ext (Nat.succ.inj he))
  have hsurj (r : ℕ) (hr : r ∈ Icc (T-h+1) h) : ∃ i, ∃ (_ : i ∈ s), rank i = r := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hr
    let j : Fin h := ⟨r-1,by omega⟩
    have he : rank (σ j) = r := by
      unfold rank
      rw [σ.symm_apply_apply]
      change r-1+1 = r
      omega
    exact ⟨σ j,(mem _).mpr (he.symm ▸ hl),he⟩
  have hcard := card_bij (fun i _ => rank i) hmap hinj hsurj
  rw [Nat.card_Icc] at hcard
  have hprod : (∏ i ∈ s, c i) = ∏ r ∈ Icc (T-h+1) h, a r := by
    apply prod_bij (fun i _ => rank i) hmap hinj hsurj
    intro i _
    unfold rank
    rw [ha,σ.apply_symm_apply]
  rw [← hprod]
  apply relay_heterogeneous hc (by omega)
  intro i hi j hj
  have hle : rank j ≤ rank i := (le_of_not_ge (mt (mem j).mpr hj)).trans ((mem i).mp hi)
  have hord : σ.symm j ≤ σ.symm i := Fin.le_def.mpr (Nat.le_of_succ_le_succ hle)
  simpa [Function.comp_def] using hσ hord

/-- Once every link can be used twice the empty product is attained. -/
theorem relay_perfect (ht : 2*h ≤ T) (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest (distances T c) 1 := by
  have hcard : (∅ : Finset (Fin h)).card = 2*h-T := by simp [Nat.sub_eq_zero_of_le ht]
  simpa only [prod_empty] using relay_heterogeneous hc hcard (by simp [Strongest])

/-- A sorting permutation exists even with repeated coefficients.
At a maximum of the sum weighted by position, any inversion would
allow a strictly improving swap. -/
theorem sorted_exists (c : Fin h → ℝ) :
    ∃ σ : Equiv.Perm (Fin h), Monotone (c ∘ σ) := by
  let w (σ : Equiv.Perm (Fin h)) (i : Fin h) := (i.val : ℝ) * c (σ i)
  obtain ⟨σ,_,hmax⟩ := exists_max_image univ (fun σ => ∑ i, w σ i) ⟨1,mem_univ _⟩
  refine ⟨σ,?_⟩
  intro i j hij
  rcases hij.eq_or_lt with he|hlt
  · rw [he]
  let τ := σ * Equiv.swap i j
  have hle := hmax τ (mem_univ _)
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hlt.ne',mem_univ _⟩
  let rest := (univ.erase i).erase j
  have hr : ∑ k ∈ rest, w τ k = ∑ k ∈ rest, w σ k := by
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨hkj,hk'⟩ := mem_erase.mp hk
    have hki := (mem_erase.mp hk').1
    simp only [w,τ,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hki hkj]
  unfold rest at hr
  rw [← sum_erase_add _ (w τ) (mem_univ i),← sum_erase_add _ (w σ) (mem_univ i),
    ← sum_erase_add _ (w τ) hj,← sum_erase_add _ (w σ) hj,hr] at hle
  rw [add_assoc,add_assoc] at hle
  have h := le_of_add_le_add_left hle
  simp only [w,τ,Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] at h
  change c (σ i) ≤ c (σ j)
  have hreal : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hlt)
  by_contra! hinv
  nlinarith only [h,mul_pos (sub_pos.mpr hreal) (sub_pos.mpr hinv)]

/-- A single sorted list works simultaneously for every feasible budget. -/
theorem relay_formula (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1) :
    ∃ (σ : Equiv.Perm (Fin h)) (a : ℕ → ℝ),
      Monotone (c ∘ σ) ∧ (∀ i : Fin h, a (i.val + 1) = c (σ i)) ∧
      ∀ T, h ≤ T → IsGreatest (distances T c) (∏ r ∈ Icc (T-h+1) h, a r) := by
  obtain ⟨σ,hσ⟩ := sorted_exists c
  let a (r : ℕ) := if hr : r-1 < h then c (σ ⟨r-1,hr⟩) else 1
  have ha : ∀ i : Fin h, a (i.val + 1) = c (σ i) := by
    intro i
    simp [a,i.isLt]
  exact ⟨σ,a,hσ,ha,fun _ ht => relay_sorted ht hc σ hσ a ha⟩

end Distinctions.Cones
