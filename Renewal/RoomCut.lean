module

public import Flux

@[expose] public section

/-!
# Independent route choices at a single receipt cut

Menus name endpoints. A legal profile selects one permitted endpoint per
job. Several routes to a given endpoint cost one place in the worst-case
load there. All capacities are measured before any reuse or redirection.
-/

namespace RoomCut
open Seed

variable {I V : Type} [DecidableEq V]
def cell (x y : V) : Int := if x = y then 1 else 0

structure Market (I V : Type) where
  jobs : List I
  sites : List V
  complete : ∀ v, v ∈ sites
  distinct : sites.Nodup
  allowed : I → V → Bool
  base : I → V
  possible : ∀ i, allowed i (base i)
  seats : V → Int

variable (g : Market I V)

def can (i : I) (v : V) : Int := if g.allowed i v then 1 else 0
def reserve (v : V) := S g.jobs (fun i => can g i v)
def options (i : I) := S g.sites (can g i)
def extra (i : I) := options g i - 1
def legal (p : I → V) := ∀ i, g.allowed i (p i)
def load (p : I → V) (v : V) := S g.jobs (fun i => cell (p i) v)
def fits := ∀ p, legal g p → ∀ v, load g p v ≤ g.seats v

/-- The adversary can separately maximize the load of each receiver. -/
theorem worst : fits g ↔ ∀ v, reserve g v ≤ g.seats v := by
  constructor
  · intro h v
    let p : I → V := fun i => if g.allowed i v then v else g.base i
    have l : legal g p := by
      intro i
      unfold p
      split
      · assumption
      · exact g.possible i
    have e : (fun i => cell (p i) v) = (fun i => can g i v) := by
      funext i
      by_cases a : g.allowed i v
      · simp [p,cell,can,a]
      · have b : g.base i ≠ v := fun b => a (by rw [← b]; exact g.possible i)
        simp [p,cell,can,a,b]
    have t := h p l v
    unfold load at t
    rw [e] at t
    exact t
  · intro h p l v
    refine Int.le_trans (sum_le g.jobs (f := fun i => cell (p i) v)
      (g := fun i => can g i v) ?_) (h v)
    intro i _
    by_cases a : p i = v
    · rw [← a]; simp [cell,can,l i]
    · simp [cell,can,a]; split <;> decide

omit [DecidableEq V] in
theorem commute (xs : List I) (vs : List V) (f : I → V → Int) :
    S xs (fun i => S vs (f i)) = S vs (fun v => S xs (fun i => f i v)) := by
  induction xs with
  | nil => change 0 = S vs (fun _ => 0);rw [sum_const,Int.mul_zero]
  | cons x xs ih =>
    simp only [sum_cons]
    rw [sum_add,ih]

theorem budget (h : fits g) :
    S g.jobs (extra g) + g.jobs.length ≤ S g.sites g.seats := by
  have t := sum_le g.sites (f := reserve g) (g := g.seats)
    (fun v _ => (worst g).mp h v)
  unfold reserve at t
  rw [← commute g.jobs g.sites (can g)] at t
  unfold extra options
  rw [sum_sub,sum_const,Int.mul_one]
  omega

theorem one_cell (xs : List V) (x : V) :
    S xs (cell x) = xs.count x := by
  induction xs with
  | nil => simp [S]
  | cons y ys ih =>
    rw [sum_cons,ih,List.count_cons]
    by_cases e : x = y
    · subst x; simp [cell]; omega
    · simp [cell,e,Ne.symm e]

theorem at_most_one (xs : List V) (h : xs.Nodup) (x : V) : xs.count x ≤ 1 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨e,n⟩ := List.nodup_cons.mp h
    rw [List.count_cons]
    by_cases a : y=x
    · subst y
      have b : ys.count x = 0 := by
        by_cases c : 0 < ys.count x
        · exact False.elim (e (List.count_pos_iff.mp c))
        · omega
      simp [b]
    · simpa [a] using ih n

theorem site_total (x : V) : S g.sites (cell x) = 1 := by
  rw [one_cell]
  have h := at_most_one _ g.distinct x
  have k := List.count_pos_iff.mpr (g.complete x)
  omega

theorem option_lower (i : I) : 0 ≤ extra g i := by
  have a := sum_le g.sites (f := cell (g.base i)) (g := can g i) (by
    intro v _
    by_cases e : g.base i = v
    · subst v; simp [cell,can,g.possible]
    · simp [cell,can,e]; split <;> decide)
  rw [site_total g] at a
  unfold extra options
  omega

theorem different (i : I) (x y : V) (a : g.allowed i x)
    (b : g.allowed i y) (ne : x ≠ y) : 1 ≤ extra g i := by
  have w := sum_le g.sites (f := fun v => cell x v + cell y v) (g := can g i)
    (by
      intro v _
      by_cases e : x = v
      · subst v; simp [cell,can,a,Ne.symm ne]
      by_cases d : y = v
      · subst v; simp [cell,can,b,ne]
      simp [cell,can,e,d]; split <;> decide)
  rw [sum_add,site_total g,site_total g] at w
  unfold extra options
  omega

theorem member_bound (xs : List I) (f : I → Int) (nn : ∀ i, 0 ≤ f i) :
    0 ≤ S xs f ∧ ∀ i ∈ xs, f i ≤ S xs f := by
  induction xs with
  | nil => simp [S]
  | cons x xs ih =>
    rw [sum_cons]
    constructor
    · exact Int.add_nonneg (nn x) ih.1
    · intro i h
      rcases List.mem_cons.mp h with rfl | h
      · have := ih.1; omega
      · have := ih.2 i h; have := nn x; omega

/-- One spare seat can pay for at most one additional possible destination
of one job. With no spares the entire menu has one recipient. -/
theorem saturated (h : fits g) (full : S g.sites g.seats = g.jobs.length)
    {i : I} (e : i ∈ g.jobs) {x y : V} (a : g.allowed i x) (b : g.allowed i y) :
    x = y := by
  have u := budget g h
  have v := (member_bound _ _ (option_lower g)).2 i e
  by_cases ne : x = y
  · exact ne
  · have := different g i x y a b ne; omega


/-- The numerical content of a dimension bound for a common
alphabet of size q. The channel-to-dimension step is an input. -/
theorem dimension_test {q : Nat} (hq : 1 < q) (h : ∀ v, 0 ≤ g.seats v) :
    fits g ↔ ∀ p, legal g p → ∀ v,
      q^(load g p v).toNat ≤ q^(g.seats v).toNat := by
  constructor
  · intro ok p l v
    exact (Nat.pow_le_pow_iff_right hq).mpr (Int.toNat_le_toNat (ok p l v))
  · intro ok p l v
    have := (Nat.pow_le_pow_iff_right hq).mp (ok p l v)
    have := h v
    omega

end RoomCut
