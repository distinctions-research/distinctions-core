module

public import RoomCut

@[expose] public section

/-!
# Exact rectangular period protection

A bond deletion can contaminate at most one horizontal and one
vertical circuit. Clean circuits of opposite types cross once.
The theorem uses the translation action in the aligned new component.
No regularity of the damaged region or protection of job labels is needed.
-/
namespace RoomPeriods
open Seed RoomCut

variable {E V : Type}

theorem gap (cuts : List E) (coord : E → Nat) {n : Nat} (small : cuts.length < n) :
    ∃ i : Nat, i < n ∧ ∀ e ∈ cuts, coord e ≠ i := by
  by_cases h : ∀ i ∈ List.range n, ∃ e ∈ cuts, coord e = i
  · have lower := sum_le (List.range n) (f := fun _ => 1)
      (g := fun i => S cuts (fun e => cell (coord e) i)) (by
        intro i hi
        obtain ⟨e,b,c⟩ := h i hi
        have p := (member_bound cuts (fun e => cell (coord e) i)
          (by intro e; unfold cell; split <;> decide)).2 e b
        simpa [c,cell] using p)
    have upper := sum_le cuts (f := fun e => S (List.range n) (cell (coord e)))
      (g := fun _ => 1) (by
        intro e _
        rw [one_cell]
        have := at_most_one (List.range n) List.nodup_range (coord e)
        omega)
    rw [commute cuts (List.range n) (fun e => cell (coord e))] at upper
    rw [sum_const,List.length_range,Int.mul_one] at lower
    rw [sum_const,Int.mul_one] at upper
    omega
  · apply Classical.byContradiction
    intro no
    apply h
    intro i hi
    apply Classical.byContradiction
    intro w
    apply no
    exact ⟨i,List.mem_range.mp hi,fun e be ce => w ⟨e,be,ce⟩⟩

structure Translation (V : Type) where
  T : Int → Int → V → V
  zero : ∀ z, T 0 0 z = z
  add : ∀ a b c d z, T (a+c) (b+d) z = T a b (T c d z)

variable (g : Translation V)

/-- One intact two-hop step along an entire line propagates
forward and backward to all integer powers. -/
theorem along (a b : Int) (line : Int → V)
    (step : ∀ i, g.T a b (line i) = line (i+1)) (x : Int) :
    g.T (x*a) (x*b) (line 0) = line x := by
  have inverse (i : Int) : g.T (-a) (-b) (line i) = line (i-1) := by
    have h := step (i-1)
    rw [Int.sub_add_cancel] at h
    rw [← h,← g.add,Int.add_left_neg,Int.add_left_neg,g.zero]
  have p (n : Nat) : g.T ((n:Int)*a) ((n:Int)*b) (line 0) = line n := by
    induction n with
    | zero => simp [g.zero]
    | succ n ih =>
      rw [Int.natCast_succ, Int.add_comm (n:Int), Int.add_mul, Int.add_mul,
        Int.one_mul,Int.one_mul,g.add,ih,step,Int.add_comm (n:Int)]
  have q (n : Nat) : g.T (-(n:Int)*a) (-(n:Int)*b) (line 0) = line (-(n:Int)) := by
    induction n with
    | zero => simp [g.zero]
    | succ n ih =>
      rw [Int.natCast_succ,show -((n:Int)+1) = -1 + -(n:Int) by omega,
        Int.add_mul,Int.add_mul,Int.neg_one_mul,Int.neg_one_mul,
        g.add,ih,inverse]
      congr 1
      omega
  by_cases nonneg : 0 ≤ x
  · simpa [Int.toNat_of_nonneg nonneg] using p x.toNat
  · simpa [Int.toNat_of_nonneg (show 0 ≤ -x by omega)] using q (-x).toNat

theorem cross (a b : Int) (z : V) :
    g.T a b z = z ↔ g.T a 0 z = g.T 0 (-b) z := by
  constructor
  · intro h
    have t := congrArg (g.T 0 (-b)) h
    rw [←g.add,Int.zero_add,Int.add_left_neg] at t
    exact t
  · intro h
    have t := congrArg (g.T 0 b) h
    rw [←g.add,←g.add,Int.zero_add,Int.add_zero,Int.zero_add,Int.add_right_neg,g.zero] at t
    exact t

/-- Orbit equality is equivalent to a period. -/
theorem subtract (a b c d : Int) (z : V) :
    g.T a b z = g.T c d z ↔ g.T (a-c) (b-d) z = z := by
  constructor
  · intro h
    have t := congrArg (g.T (-c) (-d)) h
    rw [←g.add,←g.add,Int.add_left_neg,Int.add_left_neg,g.zero,
      show -c+a=a-c by omega,show -d+b=b-d by omega] at t
    exact t
  · intro h
    have t := congrArg (g.T c d) h
    rw [←g.add,show c+(a-c)=a by omega,show d+(b-d)=b by omega] at t
    exact t

/-- Rows and columns refer to the old rectangular component.
The last two fields express the local agreement on untouched paths.
The maps on contaminated rows and columns are unconstrained. -/
structure Comparison (V E : Type) (g : Translation V) where
  width : Nat
  height : Nat
  old : Int → Int → V
  shape : ∀ a b c d, old a b = old c d ↔
    (width:Int) ∣ a-c ∧ (height:Int) ∣ b-d
  cuts : List E
  row : E → Nat
  col : E → Nat
  east : ∀ j : Nat, j < height → (∀ e ∈ cuts, row e ≠ j) →
    ∀ i : Int, g.T 1 0 (old i j) = old (i+1) j
  north : ∀ i : Nat, i < width → (∀ e ∈ cuts, col e ≠ i) →
    ∀ j : Int, g.T 0 1 (old i j) = old i (j+1)

variable (c : Comparison V E g)

theorem intact (small : c.cuts.length < min c.width c.height) :
    ∃ i j : Int, (∀ x, g.T x 0 (c.old i j) = c.old (i+x) j) ∧
                 (∀ y, g.T 0 y (c.old i j) = c.old i (j+y)) := by
  obtain ⟨i,bi,ci⟩ := gap c.cuts c.col (n := c.width) (by omega)
  obtain ⟨j,bj,cj⟩ := gap c.cuts c.row (n := c.height) (by omega)
  refine ⟨i,j,?_,?_⟩
  · intro x
    have u := along g 1 0 (fun k => c.old (i+k) j)
      (fun k => by rw [c.east j bj cj,Int.add_assoc]) x
    simpa using u
  · intro y
    have u := along g 0 1 (fun k => c.old i (j+k))
      (fun k => by rw [c.north i bi ci,Int.add_assoc]) y
    simpa using u

theorem periods (small : c.cuts.length < min c.width c.height) :
    ∃ z, ∀ x y, g.T x y z = z ↔ (c.width:Int) ∣ x ∧ (c.height:Int) ∣ y := by
  obtain ⟨i,j,e,n⟩ := intact g c small
  refine ⟨c.old i j,?_⟩
  intro x y
  rw [cross,e,n,c.shape,show i+x-i=x by omega,show j-(j + -y)=y by omega]

theorem same_orbit (small : c.cuts.length < min c.width c.height) :
    ∃ z, ∀ a b x y, g.T a b z = g.T x y z ↔ c.old a b = c.old x y := by
  obtain ⟨z,h⟩ := periods g c small
  exact ⟨z,fun a b x y => by rw [subtract,h,c.shape]⟩


/-- One orbit agrees with the old placement outside the product of
the contaminated columns and rows. In particular at most k² old
coordinate pairs can disagree when k bonds were removed. -/
theorem retained (small : c.cuts.length < min c.width c.height) :
    ∃ z, (∀ a b x y, g.T a b z = g.T x y z ↔ c.old a b = c.old x y) ∧
      ∀ a b : Nat, a < c.width → b < c.height →
        ((∀ e ∈ c.cuts, c.col e ≠ a) ∨ (∀ e ∈ c.cuts, c.row e ≠ b)) →
          g.T a b z = c.old a b := by
  obtain ⟨i,j,e,n⟩ := intact g c small
  refine ⟨g.T (-i) (-j) (c.old i j),?_,?_⟩
  · intro a b x y
    rw [← g.add,← g.add,subtract,cross,e,n,c.shape,c.shape]
    rw [show i+(a + -i - (x + -i))-i=a-x by omega,
        show j-(j + -(b + -j - (y + -j)))=b-y by omega]
  · intro a b ba bb safe
    rw [←g.add]
    rcases safe with col | row
    · have u := along g 0 1 (fun k => c.old a (j+k))
        (fun k => by rw [c.north a ba col,Int.add_assoc]) (b + -j)
      simp only [Int.mul_zero,Int.mul_one,Int.add_zero,show j+(b + -j)=b by omega] at u
      have f := e (a + -i)
      rw [show i+(a + -i)=a by omega] at f
      rw [←u,← f,←g.add,Int.zero_add,Int.add_zero]
    · have u := along g 1 0 (fun k => c.old (i+k) b)
        (fun k => by rw [c.east b bb row,Int.add_assoc]) (a + -i)
      simp only [Int.mul_zero,Int.mul_one,Int.add_zero,show i+(a + -i)=a by omega] at u
      have f := n (b + -j)
      rw [show j+(b + -j)=b by omega] at f
      rw [←u,← f,←g.add,Int.zero_add,Int.add_zero]

/-- A seam which shifts every old site one column to the right
after one vertical circuit needs at least the shorter side in cuts. -/
theorem unit_twist (wide : 1 < c.width)
    (twist : ∀ a b, g.T 0 c.height (c.old a b) = g.T 1 0 (c.old a b)) :
    min c.width c.height ≤ c.cuts.length := by
  by_cases small : c.cuts.length < min c.width c.height
  · obtain ⟨i,j,e,n⟩ := intact g c small
    have r := twist i j
    rw [e] at r
    have v := n c.height
    rw [v] at r
    have w := ((c.shape _ _ _ _).mp r.symm).1
    rw [show i+1-i=1 by omega] at w
    have := Int.eq_one_of_dvd_one (by omega) w
    omega
  · omega

end RoomPeriods
