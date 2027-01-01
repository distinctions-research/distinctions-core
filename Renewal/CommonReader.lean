module

public import RankCut
public import RankDecision
public import ReadDeadline
public import ReaderTrade

@[expose] public section

/-!
# From a single reversible interaction to a decision error

The same processor and the same classifier must be used for both
input laws. Each list of resident masses is sorted in its own order.
The rankings and the count of the two error sets are explicit inputs.
No claim about arbitrary quantum measurements or unbounded controllers.
-/
namespace CommonReader
open RankDecision

variable {V : Type} {n : Nat}

structure Experiment (M : PortCycle.Processor V) (a : Int)
    (n : Nat) (scores : Nat → Int) where
  rate : Bool → Int
  band : ∀ b, 1 ≤ rate b ∧ rate b ≤ a
  w : V → Int
  nonnegative : ∀ x, 0 ≤ w x
  mass : 0 < Seed.total scores n
  ordering : RankCut.Ranking w n scores
  faithful : ∀ x y, ordering.rank x = ordering.rank y → x = y
  steady : ∀ x,
      w x * rate true + w x * rate false =
      w (M.gate (x,true)).1 * rate (M.gate (x,true)).2 +
      w (M.gate (x,false)).1 * rate (M.gate (x,false)).2

variable {M : PortCycle.Processor V} {a : Int} {w v : Nat → Int}

theorem as_ranked (conn : PortCycle.Connected M) (e : Experiment M a n w) :
    Ranked a n w := by
  have h := RankCut.binary_ranks conn (by decide : (0:Int) < 1)
    e.rate e.band e.nonnegative e.ordering e.steady
  refine ⟨e.mass,e.ordering.sorted,?_⟩
  simpa only [Int.one_mul] using h

theorem test_floor (conn : PortCycle.Connected M) (ha : 1 < a)
    (e : Experiment M a n w) (f : Experiment M a n v) (d h : Nat → Bool)
    (same : card d n + card h n = n) :
    best a n * (Seed.total w n * Seed.total v n) ≤
      (a^n-1)*(errors w d n*Seed.total v n + errors v h n*Seed.total w n) :=
  decision_bound ha (as_ranked conn e) (as_ranked conn f) d h same

theorem small_reader (conn : PortCycle.Connected M) (lo : 1 ≤ n) (hi : n ≤ 7)
    (e : Experiment M 9 n w) (f : Experiment M 9 n v) (d h : Nat → Bool)
    (same : card d n + card h n = n) :
    154472 * (2*(Seed.total w n * Seed.total v n)) <
      10^9*(errors w d n*Seed.total v n + errors v h n*Seed.total w n) :=
  seven_impossible lo hi (as_ranked conn e) (as_ranked conn f) d h same

/-- The weighted excess in each direction is obtained from the
corresponding stationary equations. The common weights sum to a+b.
The number of sites is N. Divide by (a-b)Z to obtain a lower bound
on the overlap between the two resident laws. -/
theorem current_overlap (g : ReaderTrade.Ring V) (A B X Y : V → Int) (a b z c d : Int)
    (ha : b < a) (hb : 0 < b) (mass : 0 < z)
    (band : ∀ i, A i ≤ a ∧ b ≤ B i)
    (weights : ∀ i, A i + B i = a+b)
    (mx : Seed.S g.sites X = z) (my : Seed.S g.sites Y = z)
    (xx : ∀ i, 0 ≤ X i) (yy : ∀ i, 0 ≤ Y i)
    (direct : ∀ i, c = A i*X i - B (g.next i)*X (g.next i))
    (flipped : ∀ i, d = A (g.next i)*Y (g.next i) - B i*Y i) :
    c = d ∧ (g.sites.length : Int)*c ≤ (a-b)*ReaderTrade.overlap g.sites X Y := by
  have h := ReaderTrade.dual_current g A B X Y (a+b) z c d
    (by omega) mass weights mx my direct flipped
  subst d
  exact ⟨rfl,ReaderTrade.floor g A B X Y a b c (by omega) ha band xx yy direct flipped⟩

end CommonReader
