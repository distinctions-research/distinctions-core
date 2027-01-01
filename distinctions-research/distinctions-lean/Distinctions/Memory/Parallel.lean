module

public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Parallel copies preclude a universal rank cap (What a Memory Must Do §2)

It suffices that the one-copy complex span contains the constant sequence
and a character together with its inverse. We use interpolation directly
on 2n+1 counts. The separating combination spends one copy for each pair
of unwanted counts. All physical columns remain real.
-/
noncomputable section
namespace Distinctions.Memory.Copies
open Finset Submodule

variable {X : Type*} (P : X → ℤ → ℝ)

/-- The experiment that accepts precisely when every copy accepts. -/
def trial : List X → ℤ → ℝ
  | [], _ => 1
  | x::xs, j => P x j * trial xs j

def single := span ℂ (Set.range fun x j => (P x j : ℂ))
def rows (n : ℕ) := span ℂ {f : ℤ → ℂ | ∃ l : List X, l.length = n ∧
  f = fun j => (trial P l j : ℂ)}

theorem compose {n : ℕ} {f g : ℤ → ℂ} (hf : f ∈ single P) (hg : g ∈ rows P n) :
    f*g ∈ rows P (n+1) := by
  induction hf using span_induction with
  | mem f hf =>
    obtain ⟨x,rfl⟩ := hf
    induction hg using span_induction with
    | mem g hg =>
      obtain ⟨l,hl,rfl⟩ := hg
      exact subset_span ⟨x::l,by simp [hl],by ext j; simp [trial]⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact smul_mem _ c ha
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact smul_mem _ c ha

structure Modes (P : X → ℤ → ℝ) (z : ℤ → ℂ) : Prop where
  constant : (1 : ℤ → ℂ) ∈ single P
  plus : z ∈ single P
  minus : z⁻¹ ∈ single P
  nonzero : ∀ i, z i ≠ 0
  distinct : Function.Injective z

variable {P} {z : ℤ → ℂ}

theorem Modes.kill_two (h : Modes P z) {i a b : ℤ} (ha : i ≠ a) (hb : i ≠ b) :
    ∃ f ∈ single P, f i ≠ 0 ∧ f a = 0 ∧ f b = 0 := by
  let f := z - (z a + z b) • (1 : ℤ → ℂ) + (z a * z b) • z⁻¹
  have he (j : ℤ) : f j * z j = (z j - z a)*(z j - z b) := by
    simp only [f,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.inv_apply,Pi.one_apply,smul_eq_mul]
    rw [add_mul,mul_assoc _ (z j)⁻¹,inv_mul_cancel₀ (h.nonzero j)]
    ring
  refine ⟨f,add_mem (sub_mem h.plus (smul_mem _ _ h.constant)) (smul_mem _ _ h.minus),?_,?_,?_⟩
  · intro hi
    exact mul_ne_zero (sub_ne_zero.mpr (h.distinct.ne ha)) (sub_ne_zero.mpr
      (h.distinct.ne hb)) (by rw [← he,hi,zero_mul])
  · exact (mul_eq_zero.mp (by simpa only [sub_self,zero_mul] using he a)).resolve_right (h.nonzero a)
  · exact (mul_eq_zero.mp (by simpa only [sub_self,mul_zero] using he b)).resolve_right (h.nonzero b)

theorem Modes.isolate (h : Modes P z) {n : ℕ} {s : Finset ℤ} {i : ℤ} (hi : i ∉ s)
    (hs : s.card ≤ 2*n) :
    ∃ f ∈ rows P n, f i ≠ 0 ∧ ∀ a ∈ s, f a = 0 := by
  induction n generalizing s with
  | zero =>
    have h0 : s = ∅ := card_eq_zero.mp (by omega)
    exact ⟨1,subset_span ⟨[],rfl,by ext; simp [trial]⟩,by simp,by simp [h0]⟩
  | succ n ih =>
    rcases s.eq_empty_or_nonempty with h0|⟨a,ha⟩
    · subst s
      obtain ⟨g,hg,hw,_⟩ := ih hi (by simp)
      exact ⟨1*g,compose _ h.constant hg,by simpa,by simp⟩
    have hcard := card_erase_of_mem ha
    obtain ⟨b,hb,hsize⟩ : ∃ b ∈ s, ((s.erase a).erase b).card ≤ 2*n := by
      rcases (s.erase a).eq_empty_or_nonempty with he|⟨b,hb⟩
      · exact ⟨a,ha,by simp [he]⟩
      exact ⟨b,(mem_erase.mp hb).2,by rw [card_erase_of_mem hb]; omega⟩
    obtain ⟨g,hg,hw,hu⟩ := ih (by simp [hi]) hsize
    obtain ⟨f,hf,hv,hfa,hfb⟩ := h.kill_two (ne_of_mem_of_not_mem ha hi).symm
      (ne_of_mem_of_not_mem hb hi).symm
    refine ⟨f*g,compose _ hf hg,mul_ne_zero hv hw,?_⟩
    intro j hj
    by_cases hja : j = a
    · simp [hja,hfa]
    by_cases hjb : j = b
    · simp [hjb,hfb]
    exact mul_eq_zero_of_right _ (hu j (by simp [hja,hjb,hj]))

def column (P : X → ℤ → ℝ) (n : ℕ) (j : ℤ) (l : {l : List X // l.length = n}) :=
  trial P l.val j

/-- Any 2n+1 distinct counts certify the lower bound. -/
theorem Modes.independent (h : Modes P z) {n : ℕ} {k : Fin (2*n+1) → ℤ}
    (hk : Function.Injective k) :
    LinearIndependent ℝ (fun i => column P n (k i)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  let L : (ℤ → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∑ j, (a j : ℂ)*f (k j)
      map_add' := by intros; simp [mul_add,sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum,mul_left_comm] }
  have h0 : rows P n ≤ LinearMap.ker L := by
    apply span_le.mpr
    rintro f ⟨l,hl,rfl⟩
    change ∑ j, (a j : ℂ) * (trial P l (k j) : ℂ) = 0
    have he := congrFun ha ⟨l,hl⟩
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,column,Pi.zero_apply] at he
    have hh := congrArg Complex.ofRealHom he
    rw [map_sum,map_zero] at hh
    simpa using hh
  let S := (univ.erase i).image k
  have hi : k i ∉ S := by simp [S,hk.eq_iff]
  have hs : S.card ≤ 2*n := by
    apply card_image_le.trans
    simp [card_erase_of_mem]
  obtain ⟨f,hf,hv,hu⟩ := h.isolate hi hs
  have ht : ∑ j, (a j : ℂ)*f (k j) = 0 := h0 hf
  rw [sum_eq_single i] at ht
  · exact_mod_cast (mul_eq_zero.mp ht).resolve_right hv
  · intro j _ hj
    exact mul_eq_zero_of_right _ (hu _ (mem_image.mpr ⟨j,by simp [hj],rfl⟩))
  · simp

/-- Real insertion dimension grows without bound. The ambient subspace
can also account for additional tests on the synchronized copies. -/
theorem Modes.rank_lower (h : Modes P z) (n : ℕ)
    (V : Submodule ℝ ({l : List X // l.length = n} → ℝ)) [Module.Finite ℝ V]
    (hv : ∀ j, column P n j ∈ V) :
    2*n+1 ≤ Module.finrank ℝ V := by
  let k : Fin (2*n+1) → ℤ := fun i => i.val
  have hk : Function.Injective k := by
    intro i j he
    exact Fin.ext (Int.ofNat_injective he)
  let v : Fin (2*n+1) → V := fun i => ⟨_,hv (k i)⟩
  have hl : LinearIndependent ℝ v := LinearIndependent.of_comp V.subtype (h.independent hk)
  simpa using hl.fintype_card_le_finrank

end Distinctions.Memory.Copies
