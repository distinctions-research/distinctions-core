module

public import Flux
public import PortCycle

@[expose] public section

/-!
# A rank cut bounds the jump between adjacent stationary weights

List each pair of opposite transitions once, in either orientation.
Parallel operations and loops are allowed. Stationarity is imposed
only in weak form, testing the net flux against potential drops.
No equality of traffic on individual edges is required. Integer
weights allow arbitrary finite rational data after clearing scales.
-/

namespace RankCut
open Seed
variable {V E : Type}

structure Chain (V E : Type) where
  edges : List E
  src : E → V
  dst : E → V
  fwd : E → Int
  rev : E → Int

variable (g : Chain V E) (w : V → Int)

def net (e : E) := w (g.src e) * g.fwd e - w (g.dst e) * g.rev e

def Weak := ∀ φ : V → Int, S g.edges
  (fun e => net g w e * (φ (g.src e) - φ (g.dst e))) = 0

/-- Both rate ratios are bounded by a/b. -/
def Rates (a b : Int) := ∀ e ∈ g.edges,
  0 < g.fwd e ∧ 0 < g.rev e ∧
  b * g.fwd e ≤ a * g.rev e ∧ b * g.rev e ≤ a * g.fwd e

inductive Walk (x : V) : V → Prop where
  | start : Walk x x
  | forward (e : E) (he : e ∈ g.edges) (h : Walk x (g.src e)) : Walk x (g.dst e)
  | reverse (e : E) (he : e ∈ g.edges) (h : Walk x (g.dst e)) : Walk x (g.src e)

def Connected := ∀ x y, Walk g x y

def indicator (side : V → Bool) (x : V) : Int := if side x then 1 else 0
def crossing (side : V → Bool) (e : E) :=
  net g w e * (indicator side (g.src e) - indicator side (g.dst e))

theorem cut_balance (stat : Weak g w) (side : V → Bool) :
    S g.edges (crossing g w side) = 0 := stat (indicator side)

variable {g w}

theorem cut_hit (conn : Connected g) (side : V → Bool) (x y : V)
    (hx : side x = false) (hy : side y = true) :
    ∃ e ∈ g.edges, side (g.src e) ≠ side (g.dst e) := by
  have path := conn x y
  induction path with
  | start => simp [hx] at hy
  | forward e he _ ih =>
    cases h : side (g.src e) with
    | false => exact ⟨e,he,by simp [h,hy]⟩
    | true => exact ih h
  | reverse e he _ ih =>
    cases h : side (g.dst e) with
    | false => exact ⟨e,he,by simp [h,hy]⟩
    | true => exact ih h

theorem positive_total (xs : List E) (f : E → Int)
    (noneg : ∀ e ∈ xs, 0 ≤ f e) (hit : ∃ e ∈ xs, 0 < f e) : 0 < S xs f := by
  induction xs with
  | nil => simp at hit
  | cons e es ih =>
    obtain ⟨a,ha,k⟩ := hit
    have h := noneg e List.mem_cons_self
    have b : ∀ x ∈ es, 0 ≤ f x := fun x hx => noneg x (List.mem_cons_of_mem e hx)
    rw [sum_cons]
    rcases List.mem_cons.mp ha with rfl|rest
    · have p := sum_le es (f := fun _ => 0) b
      rw [sum_const,Int.mul_zero] at p
      omega
    · exact Int.add_pos_of_nonneg_of_pos h (ih b ⟨a,rest,k⟩)

/-- Some crossing has at least as much traffic into the high side
as it has in the reverse direction. -/
theorem uphill_witness (stat : Weak g w) (conn : Connected g) (side : V → Bool)
    (x y : V) (hx : side x = false) (hy : side y = true) :
    ∃ e ∈ g.edges, side (g.src e) ≠ side (g.dst e) ∧ crossing g w side e ≤ 0 := by
  apply Classical.byContradiction
  intro h
  have pos (e : E) (he : e ∈ g.edges) (k : side (g.src e) ≠ side (g.dst e)) :
      0 < crossing g w side e :=
    Int.lt_of_not_ge (fun u => h ⟨e,he,k,u⟩)
  obtain ⟨e,he,k⟩ := cut_hit conn side x y hx hy
  have nn : ∀ i ∈ g.edges, 0 ≤ crossing g w side i := by
    intro i hi
    by_cases t : side (g.src i) = side (g.dst i)
    · simp [crossing,indicator,t]
    · exact Int.le_of_lt (pos i hi t)
  have s := positive_total g.edges _ nn ⟨e,he,pos e he k⟩
  rw [cut_balance g w stat] at s
  omega

theorem compare_rates {a b x y f r : Int} (hb : 0 < b) (hr : 0 < r)
    (hx : 0 ≤ x) (rates : b*f ≤ a*r) (traffic : y*r ≤ x*f) :
    b*y ≤ a*x := by
  apply Int.le_of_mul_le_mul_right _ hr
  calc
    b*y*r = b*(y*r) := Int.mul_assoc _ _ _
    _ ≤ b*(x*f) := Int.mul_le_mul_of_nonneg_left traffic (Int.le_of_lt hb)
    _ = x*(b*f) := by ac_rfl
    _ ≤ x*(a*r) := Int.mul_le_mul_of_nonneg_left rates hx
    _ = a*x*r := by ac_rfl

theorem cut_bound {a b lo hi : Int} (hb : 0 < b) (ha : b ≤ a)
    (stat : Weak g w) (conn : Connected g) (rates : Rates g a b)
    (mass : ∀ z, 0 ≤ w z) (side : V → Bool) (x y : V)
    (hx : side x = false) (hy : side y = true)
    (low : ∀ z, side z = false → w z ≤ lo)
    (high : ∀ z, side z = true → hi ≤ w z) :
    b * hi ≤ a * lo := by
  obtain ⟨e,he,k,d⟩ := uphill_witness stat conn side x y hx hy
  obtain ⟨u,v,r,s⟩ := rates e he
  have h (i j : V) (l : side i = false) (t : side j = true) (eq : b*w j ≤ a*w i) :
      b*hi ≤ a*lo :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left (high j t) (by omega))
      (Int.le_trans eq (Int.mul_le_mul_of_nonneg_left (low i l) (by omega)))
  cases i : side (g.src e) <;> cases j : side (g.dst e) <;>
    simp [i,j,crossing,indicator,net,Int.mul_neg] at k d
  · exact h _ _ i j (compare_rates hb v (mass _) r (by omega))
  · exact h _ _ j i (compare_rates hb u (mass _) s (by omega))

/-- Rank ties may be broken arbitrarily. Only the two ranks bordering
the proposed cut need explicit witnesses. -/
theorem adjacent_bound {a b : Int} (hb : 0 < b) (ha : b ≤ a)
    (stat : Weak g w) (conn : Connected g) (rates : Rates g a b)
    (mass : ∀ z, 0 ≤ w z)
    (rank : V → Nat) (sorted : ∀ x y, rank x ≤ rank y → w x ≤ w y)
    (x y : V) (step : rank y = rank x + 1) :
    b * w y ≤ a * w x := by
  let cut := fun z => decide (rank x < rank z)
  refine cut_bound hb ha stat conn rates mass cut x y
    (by simp [cut]) (by simp [cut,step]) ?_ ?_
  · intro z h
    simp [cut] at h
    exact sorted _ _ (by omega)
  · intro z h
    simp [cut] at h
    exact sorted _ _ (by omega)

/-! The binary case also follows directly from the socket cycle.
When all currents vanish take any path. Otherwise follow the positive
port until a crossing occurs. -/
namespace Binary
open PortCycle

variable {p : Processor V} (f : Flow p)

theorem socket_uphill (conn : PortCycle.Connected p) (side : V → Bool)
    (x y : V) (hx : side x = false) (hy : side y = true) :
    ∃ a : Socket V, side a.1 = false ∧ side (p.gate a).1 = true ∧ 0 ≤ f.j a := by
  by_cases active : Active f
  · obtain ⟨n,eq⟩ := single_cycle f conn active x y
    have h : side (iterate (succ f) x n) = true := by rw [eq,hy]
    clear eq hy
    induction n with
    | zero => simp [iterate,hx] at h
    | succ n ih =>
      cases k : side (iterate (succ f) x n) with
      | false => exact ⟨(_,out f (iterate (succ f) x n)),k,h,
          Int.le_of_lt (positive_port f conn active _)⟩
      | true => exact ih k
  · have z (a : Socket V) : f.j a = 0 := by
      apply Classical.byContradiction
      exact fun ne => active ⟨a,ne⟩
    have path := conn x y
    induction path with
    | here => simp [hx] at hy
    | @call u _ b ih =>
      cases h : side u with
      | false => exact ⟨(u,b),h,hy,by rw [z]; omega⟩
      | true => exact ih h

/-- Factor stationary incoming traffic into resident weight and
binary input rate. The gate determines the reverse input bit. -/
theorem socket_adjacent (conn : PortCycle.Connected p)
    (rate : Bool → Int) {a b : Int} (hb : 0 < b)
    (band : ∀ i, b ≤ rate i ∧ rate i ≤ a)
    (traffic : ∀ c, f.j c =
      w c.1 * rate c.2 - w (p.gate c).1 * rate (p.gate c).2)
    (mass : ∀ z, 0 ≤ w z)
    (rank : V → Nat) (sorted : ∀ x y, rank x ≤ rank y → w x ≤ w y)
    (x y : V) (step : rank y = rank x + 1) :
    b * w y ≤ a * w x := by
  let cut := fun z => decide (rank x < rank z)
  obtain ⟨c,l,h,d⟩ := socket_uphill f conn cut x y
    (by simp [cut]) (by simp [cut,step])
  simp [cut] at l h
  have lo := sorted c.1 x (by omega)
  have hi := sorted y (p.gate c).1 (by omega)
  rw [traffic] at d
  have m := Int.mul_le_mul_of_nonneg_left (band c.2).2 (mass c.1)
  have n := Int.mul_le_mul_of_nonneg_left (band (p.gate c).2).1 (mass (p.gate c).1)
  have r := Int.mul_le_mul_of_nonneg_right lo (show 0 ≤ a by have := band true; omega)
  have s := Int.mul_le_mul_of_nonneg_right hi (Int.le_of_lt hb)
  rw [Int.mul_comm b,Int.mul_comm a]
  omega

end Binary

/-- A supplied ranking including any tie convention. -/
structure Ranking (w : V → Int) (n : Nat) (weights : Nat → Int) where
  rank : V → Nat
  bound : ∀ x, rank x < n
  full : ∀ i, i < n → ∃ x, rank x = i
  reads : ∀ x, w x = weights (rank x)
  sorted : ∀ i j, i ≤ j → j < n → weights i ≤ weights j

variable {n : Nat} {weights : Nat → Int}

/-- The conclusion has exactly the shape of RankMass.Adjacent. -/
theorem sorted_weights (r : Ranking w n weights) (a b : Int)
    (step : ∀ x y, r.rank y = r.rank x + 1 → b * w y ≤ a * w x) :
    ∀ i, i+1 < n → b * weights (i+1) ≤ a * weights i := by
  intro i hi
  obtain ⟨x,u⟩ := r.full i (by omega)
  obtain ⟨y,v⟩ := r.full (i+1) hi
  have h := step x y (by omega)
  rwa [r.reads x,r.reads y,u,v] at h

theorem paired_ranks {a b : Int} (hb : 0 < b) (ha : b ≤ a)
    (stat : Weak g w) (conn : Connected g) (rates : Rates g a b)
    (mass : ∀ z, 0 ≤ w z) (r : Ranking w n weights) :
    ∀ i, i+1 < n → b * weights (i+1) ≤ a * weights i := by
  refine sorted_weights r a b (adjacent_bound hb ha stat conn rates mass r.rank ?_)
  intro x y h
  rw [r.reads x,r.reads y]
  exact r.sorted _ _ h (r.bound y)

/-- Specialization starting at the resident stationarity equations,
including the zero-current case. -/
theorem binary_ranks {p : PortCycle.Processor V} (conn : PortCycle.Connected p)
    {a b : Int} (hb : 0 < b) (rate : Bool → Int)
    (band : ∀ i, b ≤ rate i ∧ rate i ≤ a)
    (mass : ∀ z, 0 ≤ w z) (r : Ranking w n weights)
    (steady : ∀ x,
      w x * rate true + w x * rate false =
      w (p.gate (x,true)).1 * rate (p.gate (x,true)).2 +
      w (p.gate (x,false)).1 * rate (p.gate (x,false)).2) :
    ∀ i, i+1 < n → b * weights (i+1) ≤ a * weights i := by
  let u := fun c : PortCycle.Socket V => w c.1 * rate c.2
  let f : PortCycle.Flow p := {
    j := fun c => u c - u (p.gate c)
    opposite := fun c => by rw [p.undo]; omega
    balanced := fun x => by
      have h := steady x
      dsimp only [u]
      omega }
  refine sorted_weights r a b (Binary.socket_adjacent f conn rate hb band
    (fun _ => rfl) mass r.rank ?_)
  intro x y h
  rw [r.reads x,r.reads y]
  exact r.sorted _ _ h (r.bound y)

end RankCut
