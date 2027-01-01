module

public import Distinctions.Observer.PartnerChangeCycles
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Expanding the cycle contraction in the product basis

The old and fresh tensors use precisely the same assignment of basis
labels to all cells. On the old side adjacent indices form pairs. On
the new side each pair spans the gap between two such pairs, with the
last gap returning to the initial position.
-/

noncomputable section
namespace Distinctions.Observer.PartnerChange

open Matrix Finset
open scoped Matrix

variable {I : Type*} [Fintype I]

abbrev Labels (I : Type*) (n : ℕ) := Fin n → I × I

def oldEdges : (l : List (Edge I)) → Labels I l.length → ℂ
  | [], _ => 1
  | e :: es, v => e.old (v (0 : Fin (es.length+1))).2 (v (0 : Fin (es.length+1))).1 * oldEdges es (Fin.tail v)

def newEdges : (l : List (Edge I)) → Tensor I → I → I → Labels I l.length → ℂ
  | [], B, i, j, _ => B i j
  | e :: es, B, i, j, v =>
    e.fresh i (v (0 : Fin (es.length+1))).1 * newEdges es B (v (0 : Fin (es.length+1))).2 j (Fin.tail v)

private theorem prepend (e : Edge I) (l : List (Edge I)) (f : Labels I (e::l).length → ℂ) :
    ∑ p, f p = ∑ x : I, ∑ y : I, ∑ q : Labels I l.length, f (Fin.cons (x,y) q) := by
  change (∑ p : Labels I (l.length+1), f p) = _
  rw [← (Fin.consEquiv (fun _ : Fin (l.length+1) => I × I)).sum_comp f, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  rfl

theorem expand_chain (l : List (Edge I)) (B : Tensor I) (i j : I) :
    chain l B i j = ∑ v, star (oldEdges l v) * newEdges l B i j v := by
  induction l generalizing i with
  | nil => simp [chain,oldEdges,newEdges]
  | cons e l ih =>
    rw [chain, Matrix.mul_apply, prepend e l]
    refine sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [ih, Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun v _ => ?_
    simp only [oldEdges,newEdges,Fin.cons_zero, Fin.tail_cons, StarMul.star_mul, conjTranspose_apply]
    ring

/-- Two pure states written on exactly the same finite alphabet. -/
structure Alternatives where
  Label : Type*
  finite : Fintype Label
  old : Label → ℂ
  fresh : Label → ℂ

attribute [instance] Alternatives.finite

def Alternatives.inner (p : Alternatives) : ℂ := ∑ i, star (p.old i) * p.fresh i

def layout (c : Cycle I) : Alternatives where
  Label := I × I × Labels I c.rest.length
  finite := inferInstance
  old v := c.first.old v.2.1 v.1 * oldEdges c.rest v.2.2
  fresh v := newEdges c.rest c.first.fresh v.2.1 v.1 v.2.2

theorem expand_cycle (c : Cycle I) : (layout c).inner = amplitude c := by
  simp only [Alternatives.inner,layout, Fintype.sum_prod_type, amplitude,
    Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [expand_chain,Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [StarMul.star_mul]
  ring

def Alternatives.independent (p q : Alternatives) : Alternatives where
  Label := p.Label × q.Label
  finite := inferInstance
  old v := p.old v.1 * q.old v.2
  fresh v := p.fresh v.1 * q.fresh v.2

theorem Alternatives.factor (p q : Alternatives) :
    (p.independent q).inner = p.inner * q.inner := by
  simp only [Alternatives.inner,Alternatives.independent,Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [StarMul.star_mul]
  ring

def arrange : List (Cycle I) → Alternatives
  | [] => ⟨PUnit, inferInstance, fun _ => 1, fun _ => 1⟩
  | c :: l => (layout c).independent (arrange l)

theorem expand (l : List (Cycle I)) : (arrange l).inner = overlap l := by
  induction l with
  | nil => simp [arrange, Alternatives.inner, overlap]
  | cons c l ih =>
    rw [arrange,Alternatives.factor, expand_cycle,ih]
    rfl

theorem fixed_layout [DecidableEq I] (l : List (Cycle I)) (h : ∀ c ∈ l, c.Valid) :
    ‖(arrange l).inner‖ * 2 ^ pairs l ≤ (2:ℝ) ^ l.length := by
  rw [expand]
  exact fixed_slots l h

end Distinctions.Observer.PartnerChange
