module

public import Spacetime.D28Turns
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# The size of the low-degree branch of the return rules

A square completion with a unique reverse diagonal forces every vertex at
distance k to have at least k neighbors one layer closer. Double counting then
bounds all layer sizes by those of a hypercube. No bipartiteness is needed.
-/

open Finset SimpleGraph

namespace Turns

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

local notation "N" => G.neighborFinset

/-- Each pair of arms can be completed so the opposite corner determines that pair. -/
def Completes : Prop :=
  ∀ x z y : V, G.Adj x z → G.Adj x y → y ≠ z →
    ∃ w, w ≠ x ∧ G.Adj z w ∧ G.Adj y w ∧ diag G x w = {z,y}

theorem small_completes (h : Delivered G) (t : A3 G)
    (hs : ∀ b : V, (N b).card ≤ 4) : Completes G := by
  intro x z y xz xy yz
  have hz := (G.mem_neighborFinset _ _).mpr xz
  have hy := (G.mem_neighborFinset _ _).mpr xy
  have hb : 2 ≤ (N x).card := by
    have aux := card_le_card (show ({y,z} : Finset V) ⊆ N x from
      insert_subset hy (singleton_subset_iff.mpr hz))
    simpa [yz] using aux
  have hk : y ∈ kept G x z := by
    rw [link_small G h t hb (lt_of_le_of_lt (hs x) (by decide)) hz]
    exact mem_erase.mpr ⟨yz,hy⟩
  obtain ⟨-, -, -, w, wx, e, f⟩ := kept_data G hz hk
  have hw : w ∈ diag G z y := by rw [e]; simp
  exact ⟨w,wx,(G.mem_neighborFinset _ _).mp (mem_inter.mp hw).1,
    (G.mem_neighborFinset _ _).mp (mem_inter.mp hw).2,f⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem predecessor (hc : G.Connected) {v z : V} {k : ℕ}
    (hz : G.dist v z = k+1) : ∃ x, G.Adj z x ∧ G.dist v x = k := by
  obtain ⟨walk,len⟩ := hc.exists_walk_length_eq_dist z v
  rw [dist_comm,hz] at len
  cases walk with
  | nil => simp at len
  | cons u p =>
    refine ⟨_,u,?_⟩
    rw [Walk.length_cons] at len
    have lt := dist_le p
    rw [dist_comm] at lt
    have tri := u.diff_dist_adj (u := v)
    omega

private noncomputable def closer (v z : V) :=
  (N z).filter fun x => G.dist v x < G.dist v z

/-- Each predecessor of x generates another predecessor of z. -/
private theorem many_closer (hc : G.Connected) (sq : Completes G) (v z : V) :
    G.dist v z ≤ (closer G v z).card := by
  suffices ∀ k : ℕ, ∀ u, G.dist v u = k → k ≤ (closer G v u).card from
    this _ z rfl
  intro k
  induction k with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ k ih =>
    intro u hu
    obtain ⟨x,ux,hx⟩ := predecessor G hc hu
    have xclose : x ∈ closer G v u :=
      mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ux, by omega⟩
    have corner (y : V) : ∃ w, y ∈ closer G v x →
        w ∈ (closer G v u).erase x ∧ diag G x w = {u,y} := by
      by_cases hy : y ∈ closer G v x
      · obtain ⟨m,d⟩ := mem_filter.mp hy
        have yu : y ≠ u := by intro e; rw [e] at d; omega
        obtain ⟨w,wx,uw,yw,f⟩ := sq x u y ux.symm ((G.mem_neighborFinset _ _).mp m) yu
        have tri := yw.diff_dist_adj (u := v)
        exact ⟨w,fun _ => ⟨mem_erase.mpr ⟨wx,mem_filter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr uw, by omega⟩⟩,f⟩⟩
      · exact ⟨x,fun m => (hy m).elim⟩
    let f := fun y => (corner y).choose
    have bound : (closer G v x).card ≤ ((closer G v u).erase x).card := by
      apply card_le_card_of_injOn f
      · exact fun y hy => ((corner y).choose_spec hy).1
      · intro i hi j hj e
        have mi : i ∈ diag G x (f i) := by
          rw [show diag G x (f i) = {u,i} from ((corner i).choose_spec hi).2]
          simp
        rw [e,show diag G x (f j) = {u,j} from ((corner j).choose_spec hj).2] at mi
        have ne : i ≠ u := by
          have d := (mem_filter.mp (show i ∈ closer G v x from hi)).2
          intro hiu; rw [hiu] at d; omega
        simpa [ne] using mi
    have c := card_erase_add_one xclose
    have d := ih x hx
    omega

/-- In a finite connected graph with square completion and degree at most d,
the layer at distance k has at most d choose k vertices. -/
theorem shell_le_choose (hc : G.Connected) (sq : Completes G) (d : ℕ)
    (deg : ∀ x, (N x).card ≤ d) (v : V) (k : ℕ) :
    (univ.filter fun u => G.dist v u = k).card ≤ d.choose k := by
  induction k with
  | zero =>
    have eq : (univ.filter fun u => G.dist v u = 0) = {v} := by
      ext u
      simp [hc.dist_eq_zero_iff, eq_comm]
    simp [eq]
  | succ k ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [Nat.choose_succ_right_eq]
    apply le_trans _ (Nat.mul_le_mul_right (d-k) ih)
    apply card_mul_le_card_mul G.Adj
    · intro u hu
      have distu := (mem_filter.mp hu).2
      apply le_trans (show k + 1 ≤ (closer G v u).card by
        rw [← distu]
        exact many_closer G hc sq v u)
      apply card_le_card
      intro x hx
      obtain ⟨hx,lt⟩ := mem_filter.mp hx
      have adj := (G.mem_neighborFinset _ _).mp hx
      have tri := adj.diff_dist_adj (u := v)
      exact (mem_bipartiteAbove G.Adj).mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,adj⟩
    · intro x hx
      have distx := (mem_filter.mp hx).2
      have less := many_closer G hc sq v x
      unfold closer at less
      have top := deg x
      have part := card_filter_add_card_filter_not (s := N x)
        (fun y => G.dist v y < G.dist v x)
      apply le_trans _ (show ((N x).filter fun y => ¬ G.dist v y < G.dist v x).card ≤ d - k by
        omega)
      apply card_le_card
      intro u hu
      obtain ⟨mem,adj⟩ := (mem_bipartiteBelow G.Adj).mp hu
      have du := (mem_filter.mp mem).2
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj.symm,by omega⟩

/-- Hypercube order bound, independent of the physical assumptions. -/
theorem order_le_pow (hc : G.Connected) (sq : Completes G) (d : ℕ)
    (deg : ∀ x, (N x).card ≤ d) : Fintype.card V ≤ 2 ^ d := by
  obtain ⟨v⟩ := hc.nonempty
  have all : (univ.filter fun x => G.dist v x ∈ range (d+1)) = univ := by
    apply filter_true_of_mem
    intro x _
    have upper := (many_closer G hc sq v x).trans
      ((card_filter_le _ _).trans (deg x))
    exact mem_range.mpr (Nat.lt_succ_of_le upper)
  rw [← Nat.sum_range_choose, ← card_univ, ← all, ← sum_card_fiberwise_eq_card_filter]
  apply sum_le_sum
  exact fun k _ => shell_le_choose G hc sq d deg v k

/-- The low-degree alternative has at most sixteen vertices. -/
theorem large_degree (h : Delivered G) (t : A3 G) (hc : G.Connected)
    (big : 16 < Fintype.card V) (v : V) : (G.neighborFinset v).card = 6 := by
  rcases order_four_or_six G h t v with small|six
  · have deg (x : V) : (N x).card ≤ 4 := by
      rw [component_type G h t ((reachable_iff_reflTransGen x v).mp (hc x v))]
      exact small
    have bound := order_le_pow G hc (small_completes G h t deg) 4 deg
    omega
  · exact six

end Turns

#print axioms Turns.large_degree
