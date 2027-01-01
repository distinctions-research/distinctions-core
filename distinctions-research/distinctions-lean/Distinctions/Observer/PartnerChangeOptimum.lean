module

public import Distinctions.Observer.PartnerChangeSelector
public import Distinctions.Observer.PartnerChangeSharp

@[expose] public section

/-!
# Exact selector optimum for alternating cycles

The fresh assignments shift the pairing by one position on each cycle.
We sum over the same labels on both sides to verify normalization, then
optimize over the one global phase and the admissible pair tensors.
-/

noncomputable section
namespace Distinctions.Observer.PartnerChange

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem sumLabels (e : Edge I) (l : List (Edge I))
    (f : Labels I (e::l).length → ℝ) :
    ∑ p, f p = ∑ x : I, ∑ y : I, ∑ q : Labels I l.length, f (Fin.cons (x,y) q) := by
  change (∑ p : Labels I (l.length+1), f p) = _
  rw [← (Fin.consEquiv (fun _ : Fin (l.length+1) => I × I)).sum_comp f,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  rfl

private theorem old_normalized (l : List (Edge I)) (h : ∀ e ∈ l, e.Valid) :
    ∑ v, ‖oldEdges l v‖^2 = 1 := by
  induction l with
  | nil => simp [oldEdges]
  | cons e l ih =>
    have ht := ih fun f hf => h f (List.mem_cons_of_mem _ hf)
    rw [sumLabels e l]
    simp only [oldEdges,Fin.cons_zero,Fin.tail_cons,norm_mul,mul_pow,← Finset.mul_sum,
      ht,mul_one]
    rw [Finset.sum_comm]
    exact (h e List.mem_cons_self).old.normalized

private theorem new_normalized (l : List (Edge I)) (h : ∀ e ∈ l, e.Valid)
    (B : Tensor I) (hb : Admissible B) :
    ∑ i, ∑ j, ∑ v, ‖newEdges l B i j v‖^2 = 1 := by
  induction l with
  | nil =>
    simp only [newEdges,List.length_nil, Fintype.sum_unique]
    exact hb.normalized
  | cons e l ih =>
    have ht := ih fun f hf => h f (List.mem_cons_of_mem _ hf)
    refine Eq.trans ?_ (h e List.mem_cons_self).fresh.normalized
    unfold mass
    refine sum_congr rfl fun i _ => ?_
    simp_rw [sumLabels e l]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    simp only [newEdges,Fin.cons_zero,Fin.tail_cons,norm_mul,mul_pow,← Finset.mul_sum,ht,mul_one]

theorem layout_normalized (c : Cycle I) (h : c.Valid) :
    (layout c).Normalized := by
  simp only [Alternatives.Normalized,layout, Fintype.sum_prod_type]
  constructor
  · simp only [norm_mul,mul_pow,← Finset.mul_sum,old_normalized _ h.2,mul_one]
    rw [Finset.sum_comm]
    exact h.1.old.normalized
  · rw [Finset.sum_comm]
    exact new_normalized _ h.2 _ h.1.fresh

theorem normalized (l : List (Cycle I)) (h : ∀ c ∈ l, c.Valid) :
    (arrange l).Normalized := by
  induction l with
  | nil => simp [arrange,Alternatives.Normalized]
  | cons c l ih =>
    have hc := layout_normalized c (h c List.mem_cons_self)
    have ht := ih fun f hf => h f (List.mem_cons_of_mem _ hf)
    rw [arrange]
    simp only [Alternatives.Normalized, Alternatives.independent, Fintype.sum_prod_type,
      norm_mul,mul_pow,← Finset.mul_sum,ht.1,ht.2,mul_one,hc.1,hc.2,and_self]

theorem selector (p : List ℕ) :
    IsGreatest {g : ℝ | ∃ (l : List (Cycle Pair)) (z : ℂ),
      profile l = p ∧ (∀ c ∈ l, c.Valid) ∧ ‖z‖ = 1 ∧
      g = 2*(arrange l).fidelity z - 1} ((1/2:ℝ)^p.sum) := by
  constructor
  · obtain ⟨l,he,h,hg⟩ := (sharp p).1
    obtain ⟨z,hz,hf⟩ := ((arrange l).best_phase (normalized l h)).1
    rw [expand] at hf
    exact ⟨l,z,he,h,hz,hg.trans hf⟩
  · rintro g ⟨l,z,he,h,hz,hg⟩
    have hf := ((arrange l).best_phase (normalized l h)).2
      (show g ∈ {x : ℝ | ∃ z : ℂ, ‖z‖ = 1 ∧ x = 2*(arrange l).fidelity z - 1} from ⟨z,hz,hg⟩)
    rw [expand] at hf
    exact hf.trans ((sharp p).2 ⟨l,he,h,rfl⟩)

end Distinctions.Observer.PartnerChange
