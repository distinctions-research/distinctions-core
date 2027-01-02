module

public import Spacetime.CubicGrowth
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Propagation of damage to metric balls

If all changed adjacency rows lie in B, a walk from an unaffected origin
has to reach B before it can use a changed edge. Even a shortcut in the
edited graph must start with a prefix in the original graph.
-/

open Finset SimpleGraph

namespace Turns

variable {V : Type*} {G H : SimpleGraph V}

/-- Read the walk backwards from b. Each step can be replayed in both
graphs because its starting vertex is still close to b in G. -/
private theorem replay_prefix (hG : G.Connected) (hH : H.Connected) {b : V} {r : ℕ}
    (same : ∀ x, G.dist b x ≤ r → ∀ y, G.Adj x y ↔ H.Adj x y)
    {J : SimpleGraph V} (sub : ∀ x y, J.Adj x y → G.Adj x y ∨ H.Adj x y)
    {v : V} (p : J.Walk v b) (short : p.length ≤ r + 1) :
    G.dist b v ≤ p.length ∧ H.dist b v ≤ p.length := by
  induction p with
  | nil => simp
  | @cons v x _ e q ih =>
    rw [Walk.length_cons] at short ⊢
    obtain ⟨gx,hx⟩ := ih same (by omega)
    have agree := same x (by omega) v
    have edge : G.Adj x v := (sub x v e.symm).elim id agree.mpr
    have eg := dist_eq_one_iff_adj.mpr edge
    have eh := dist_eq_one_iff_adj.mpr (agree.mp edge)
    exact ⟨hG.dist_triangle.trans (Nat.add_le_add gx eg.le),
      hH.dist_triangle.trans (Nat.add_le_add hx eh.le)⟩

/-- Count centers at which a closed radius-(r+1) ball changes as a vertex
set. The cubic cover is required only for the original graph G. -/
theorem damaged_balls [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    (hG : G.Connected) (hH : H.Connected) (cover : GridCover G) (B : Finset V)
    (same : ∀ x ∉ B, ∀ y, G.Adj x y ↔ H.Adj x y) (r : ℕ) :
    (univ.filter fun b =>
      (univ.filter fun v => G.dist b v ≤ r + 1) ≠
      (univ.filter fun v => H.dist b v ≤ r + 1)).card ≤
      B.card * (1 + 6*r + 12*r.choose 2 + 8*r.choose 3) := by
  let ball (x : V) := univ.filter fun b => G.dist x b ≤ r
  apply le_trans (b := (B.biUnion ball).card)
  · apply card_le_card
    intro b hb
    by_contra far
    have agree : ∀ x, G.dist b x ≤ r → ∀ y, G.Adj x y ↔ H.Adj x y := by
      intro x hx
      apply same x
      intro xb
      exact far (mem_biUnion.mpr ⟨x,xb,mem_filter.mpr ⟨mem_univ _,dist_comm.trans_le hx⟩⟩)
    apply (mem_filter.mp hb).2
    ext v
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · intro hv
      obtain ⟨p,e⟩ := hG.exists_walk_length_eq_dist v b
      have len := e.trans_le (dist_comm.trans_le hv)
      exact (replay_prefix hG hH agree (fun _ _ => Or.inl) p len).2.trans len
    · intro hv
      obtain ⟨p,e⟩ := hH.exists_walk_length_eq_dist v b
      have len := e.trans_le (dist_comm.trans_le hv)
      exact (replay_prefix hG hH agree (fun _ _ => Or.inr) p len).1.trans len
  · apply le_trans card_biUnion_le
    calc
      _ ≤ ∑ _x ∈ B, (1 + 6*r + 12*r.choose 2 + 8*r.choose 3) :=
        sum_le_sum fun x _ => grid_ball G hG cover x r
      _ = _ := by simp

end Turns

#print axioms Turns.damaged_balls
