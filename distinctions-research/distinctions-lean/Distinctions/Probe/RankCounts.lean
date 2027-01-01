module

public import Distinctions.Probe.Cubic

@[expose] public section

/-!
# From the insertion bound to signed, normalized counts

The four left differences insert switches in forward order. For the
readout on inverse words the switches occur in reverse order with the
opposite signs. Both are covered by the same all-context estimate.
-/

noncomputable section
namespace Distinctions.Probe.Counts

variable {X G : Type*} [Group G] {R : G} {P : G → ℝ} {j : ℤ} {η q : ℝ}

private theorem allowed_power {a : G} {g : X → G}
    (ha : Allowed (fun i => g i * R^(2*j) * (g i)⁻¹) a) :
    ∃ (x : G) (k : ℤ), (k = j ∨ k = -j) ∧ a = x * R^(2*k) * x⁻¹ := by
  obtain ⟨i,h|h⟩ := ha
  · exact ⟨g i,j,Or.inl rfl,h⟩
  · refine ⟨g i,-j,Or.inr rfl,?_⟩
    simp only [h, mul_inv_rev,inv_inv,mul_neg,zpow_neg,mul_assoc]

private theorem menu_four {a b c d e : G} {k l m n : ℤ}
    (hk : k = j ∨ k = -j) (hl : l = j ∨ l = -j)
    (hm : m = j ∨ m = -j) (hn : n = j ∨ n = -j) :
    Menu j [(a,k,a⁻¹),(b,l,b⁻¹),(c,m,c⁻¹),(d,n,e)] := by
  simp only [Menu,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true,hk,hl,hm,hn]

private theorem neg_choice {k : ℤ} (hk : k = j ∨ k = -j) : -k = j ∨ -k = -j := by
  rcases hk with rfl|rfl <;> simp

private theorem normalized {a b c d w : G} (hq : 0 < q)
    (hf : |D d (D c (D b (D a P))) w| ≤ η)
    (hr : |D d (D c (D b (D a fun u => P u⁻¹))) w| ≤ η) :
    |D d (D c (D b (D a fun u => sym P u / q))) w| ≤ η/q := by
  have hh : D d (D c (D b (D a fun u => sym P u / q))) w =
      ((D d (D c (D b (D a P))) w + D d (D c (D b (D a fun u => P u⁻¹))) w)/2)/q := by
    simp only [D,sym]
    ring
  rw [hh,abs_div,abs_of_pos hq,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right
    ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      ((abs_add_le _ _).trans ((add_le_add hf hr).trans_eq (by ring)))) hq.le

theorem fourth_of_mixed (hq : 0 < q)
    (h : ∀ xs w, Menu j xs → xs.length = 4 → |mixed R P xs w| ≤ η)
    (g : X → G) :
    Fourth (fun i => g i * R^(2*j) * (g i)⁻¹) (fun w => sym P w / q) (η/q) := by
  intro _ _ _ _ ha hb hc hd w
  obtain ⟨a,k,hk,rfl⟩ := allowed_power ha
  obtain ⟨b,l,hl,rfl⟩ := allowed_power hb
  obtain ⟨c,m,hm,rfl⟩ := allowed_power hc
  obtain ⟨d,n,hn,rfl⟩ := allowed_power hd
  apply normalized hq
  · have hf := h [(a,k,a⁻¹),(b,l,b⁻¹),(c,m,c⁻¹),(d,n,d⁻¹*w)] 1
      (menu_four hk hl hm hn) rfl
    simp only [mixed,D,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one,one_mul] at hf ⊢
    rw [abs_le] at hf ⊢
    constructor <;> linarith
  · have hr := h [(d,-n,d⁻¹),(c,-m,c⁻¹),(b,-l,b⁻¹),(a,-k,a⁻¹)] w⁻¹
      (menu_four (neg_choice hn) (neg_choice hm) (neg_choice hl) (neg_choice hk)) rfl
    simpa only [mixed,D,mul_inv_rev,inv_inv,mul_neg,zpow_neg,mul_assoc,mul_inv_cancel,
      mul_one] using hr

open Modes

/-- For rank at most four the normalized error is at most a constant
times the reference rate, uniformly in labels, frames and powers. -/
theorem rank_four_counts {B : Type*} {Q : B → G → ℝ} {b : B}
    (h : RankFour (array R Q)) (hb : ∀ b w, Q b w ∈ Set.Icc (0:ℝ) 1)
    (hd : Q b 1 = 0) (hp : ∃ j, 0 < rate R (Q b) j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℤ) (c : B) (g : X → G), 0 < rate R (Q b) j →
      Fourth (fun i => g i * R^(2*j) * (g i)⁻¹)
        (fun w => sym (Q c) w / rate R (Q b) j) (C * rate R (Q b) j) := by
  obtain ⟨C,hC,hbnd⟩ := rank_four_bound h hb hd hp
  refine ⟨C,hC,fun j c g hq => ?_⟩
  have he : C * rate R (Q b) j ^ 2 / rate R (Q b) j = C * rate R (Q b) j :=
    (div_eq_iff hq.ne').mpr (by ring)
  rw [← he]
  exact fourth_of_mixed hq (hbnd j c) g

end Distinctions.Probe.Counts
