module

public import Spacetime.CubicGrid
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Closed balls under a cubic covering map

A walk in the graph lifts one step at a time, so its endpoint lies in the
image of a lattice ball. Different lifts can coalesce under the projection.
The bound therefore needs no assumption about the first wrapping radius.
-/

open Finset SimpleGraph

namespace Turns

variable {α : Type*}

/-- Push positive and negative slices one unit outward, leaving the two
slices at coordinates zero and minus one to be filled separately. -/
private def pushSlice (p : ℤ × α) : ℤ × α :=
  (if p.1 < 0 then p.1 - 1 else p.1 + 1, p.2)

private def stack [DecidableEq α] (s : ℕ → Finset α) : ℕ → Finset (ℤ × α)
  | 0 => ({0} : Finset ℤ) ×ˢ s 0
  | r+1 => (stack s r).image pushSlice ∪
      (({0} : Finset ℤ) ×ˢ s (r+1) ∪ ({-1} : Finset ℤ) ×ˢ s r)

private theorem stack_step [DecidableEq α] (s : ℕ → Finset α) (r : ℕ) :
    (stack s (r+1)).card = (stack s r).card + ((s (r+1)).card + (s r).card) := by
  have pinj : Function.Injective (pushSlice (α := α)) := by
    rintro ⟨x,u⟩ ⟨y,v⟩ eq
    simp [pushSlice] at eq
    simp [eq.2]
    split_ifs at eq <;> omega
  have unused : Disjoint ((stack s r).image pushSlice)
      (({0} : Finset ℤ) ×ˢ s (r+1) ∪ ({-1} : Finset ℤ) ×ˢ s r) := by
    apply Finset.disjoint_left.mpr
    intro q hq
    obtain ⟨⟨x,u⟩, -, rfl⟩ := mem_image.mp hq
    simp [pushSlice]
    split_ifs <;> omega
  have apart : Disjoint (({0} : Finset ℤ) ×ˢ s (r+1)) (({-1} : Finset ℤ) ×ˢ s r) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,u⟩ hx
    simp at hx ⊢
    omega
  rw [stack, card_union_of_disjoint unused, card_union_of_disjoint apart,
      card_image_of_injective _ pinj]
  simp

private theorem stack_mem [DecidableEq α] (s : ℕ → Finset α) (u : α) (m : ℕ)
    (hu : ∀ r, m ≤ r → u ∈ s r) (r : ℕ) (x : ℤ) (le : x.natAbs + m ≤ r) :
    (x,u) ∈ stack s r := by
  induction r generalizing x with
  | zero =>
    simp [stack,show x=0 by omega,hu 0 (by omega)]
  | succ r ih =>
    rw [stack]
    by_cases eq : x = 0
    · subst x
      exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨by simp,hu _ (by omega)⟩))
    by_cases neg : x = -1
    · subst x
      exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨by simp,hu _ (by omega)⟩))
    apply mem_union_left
    by_cases pos : x > 0
    · exact mem_image.mpr ⟨(x-1,u),ih (x-1) (by omega),
        by simp [pushSlice,show ¬x-1 < 0 by omega]⟩
    exact mem_image.mpr ⟨(x+1,u),ih (x+1) (by omega),
      by simp [pushSlice,show x+1 < 0 by omega]⟩

private def line (r : ℕ) : Finset ℤ := Icc (-(r : ℤ)) r

private theorem line_card (r : ℕ) : (line r).card = 1 + 2*r := by
  rw [line,Int.card_Icc]
  omega

private theorem choose_two (r : ℕ) : r.succ.choose 2 = r + r.choose 2 := by
  rw [Nat.choose_succ_succ r 1,Nat.choose_one_right]

private theorem choose_three (r : ℕ) : r.succ.choose 3 = r.choose 2 + r.choose 3 :=
  Nat.choose_succ_succ r 2

private theorem plane_card (r : ℕ) : (stack line r).card = 1 + 4*r + 4*r.choose 2 := by
  induction r with
  | zero => simp [stack,line_card]
  | succ r ih =>
    rw [stack_step,ih,line_card,line_card,choose_two]
    omega

private theorem solid_card (r : ℕ) :
    (stack (stack line) r).card = 1 + 6*r + 12*r.choose 2 + 8*r.choose 3 := by
  induction r with
  | zero => simp [stack,line_card]
  | succ r ih =>
    rw [stack_step,ih,plane_card,plane_card,choose_two,choose_three]
    omega

private def weight (x : Fin 3 → ℤ) := (x 0).natAbs + (x 1).natAbs + (x 2).natAbs

private theorem solid_mem (r : ℕ) (x : Fin 3 → ℤ) (le : weight x ≤ r) :
    (x 0,x 1,x 2) ∈ stack (stack line) r := by
  unfold weight at le
  apply stack_mem _ _ ((x 1).natAbs + (x 2).natAbs) _ _ _ (by omega)
  intro j lj
  apply stack_mem _ _ (x 2).natAbs _ _ _ lj
  intro k lk
  simp only [line,mem_Icc]
  omega

private theorem step_weight (x : Fin 3 → ℤ) (i : Dir) :
    weight (x + delta i) ≤ weight x + 1 := by
  obtain ⟨k,b⟩ := i
  fin_cases k <;> cases b <;> simp [weight,delta] <;> omega

variable {V : Type*} (G : SimpleGraph V)

/-- Lift a walk ending at a specified point, tracing its edges backwards. -/
private theorem walk_lift (f : (Fin 3 → ℤ) → V)
    (step : ∀ x v, G.Adj (f x) v ↔ ∃ i, f (x + delta i) = v)
    {v b : V} (p : G.Walk v b) (x : Fin 3 → ℤ) (hb : f x = b) :
    ∃ y, weight y ≤ p.length ∧ f (x + y) = v := by
  induction p with
  | nil => exact ⟨0, by simp [weight], by simpa using hb⟩
  | cons adj q ih =>
    obtain ⟨y,le,hy⟩ := ih hb
    obtain ⟨i,hi⟩ := (step (x + y) _).mp (hy.symm ▸ adj.symm)
    refine ⟨y + delta i,(step_weight y i).trans (Nat.succ_le_succ le),?_⟩
    rw [← add_assoc]
    exact hi

/-- The whole closed graph ball, including its center, has at most the
number of points in the corresponding closed lattice ball. -/
theorem grid_ball [Fintype V] (hc : G.Connected) (cover : GridCover G) (b : V) (r : ℕ) :
    (univ.filter fun v => G.dist b v ≤ r).card ≤
      1 + 6*r + 12*r.choose 2 + 8*r.choose 3 := by
  classical
  obtain ⟨f,sur,loc⟩ := cover
  obtain ⟨x,hx⟩ := sur b
  let decode (p : ℤ × ℤ × ℤ) := f (x + ![p.1,p.2.1,p.2.2])
  rw [← solid_card]
  apply le_trans _ (card_image_le (s := stack (stack line) r) (f := decode))
  apply card_le_card
  intro v hv
  obtain ⟨p,len⟩ := hc.exists_walk_length_eq_dist v b
  obtain ⟨y,le,hy⟩ := walk_lift G f (fun z => (loc z).2) p x hx
  have bound : weight y ≤ r := le.trans (len.trans_le
    (dist_comm.trans_le (mem_filter.mp hv).2))
  refine mem_image.mpr ⟨(y 0,y 1,y 2),solid_mem r y bound,?_⟩
  have eq : ![y 0,y 1,y 2] = y := by funext i; fin_cases i <;> rfl
  change f (x + ![y 0,y 1,y 2]) = v
  rw [eq,hy]

/-- The size of the graph forces its diameter to grow. -/
theorem grid_size [Fintype V] (hc : G.Connected) (cover : GridCover G) :
    Fintype.card V ≤ 1 + 6*G.diam + 12*G.diam.choose 2 + 8*G.diam.choose 3 := by
  obtain ⟨b⟩ := hc.nonempty
  have : Nonempty V := ⟨b⟩
  have result := grid_ball G hc cover b G.diam
  have all : ∀ v ∈ (univ : Finset V), G.dist b v ≤ G.diam :=
    fun _ _ => dist_le_diam (connected_iff_ediam_ne_top.mp hc)
  rw [filter_true_of_mem all,card_univ] at result
  exact result

end Turns

#print axioms Turns.grid_ball
#print axioms Turns.grid_size
