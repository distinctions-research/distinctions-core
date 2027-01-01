module

public import Timing

@[expose] public section

/-!
# The parity condition is necessary as well as sufficient

For integer delay weights (nonnegative counts for a probability law),
a horizon-independent quadratic budget exists for all reversible networks
exactly when the total weight on even and odd delays is equal. The failure
witness is a fixed pair of states. The same reader works at every age.
-/

namespace Seed.Timing
open Network

def phase : Nat → Int
  | 0 => 1
  | n+1 => -phase n

theorem unit (n : Nat) : sq (phase n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [phase,sq,Int.neg_mul_neg] using ih

theorem mode (w : List Int) (z : Nat → Int) (h : ∀ i, z (i+1) = - z i) (k : Nat) :
    weighted z k w = alt w * z k := by
  induction w generalizing k with
  | nil => simp [alt,weighted]
  | cons a w ih => rw [weighted,ih,h,alt,Int.sub_mul,Int.mul_neg]; omega

def swap : Network Bool where
  sites := [false,true]
  bonds := [⟨false,true,0⟩]
  rest := []
  D := 1
  H := 0
  positive := by decide
  holding := by decide
  balance := by intro f; simp [S]

def initial : Flow Bool := fun _ => 1
def signal : Trace Bool := fun t x => if x then phase t else -phase t
def inspect : Trace Bool := fun _ x => if x then 1 else -1

theorem starts : swap.Carries initial (signal 0) := by
  intro f
  simp [swap, initial, signal, phase, pair,S,grad]
  omega

theorem runs_for (n : Nat) : swap.Runs signal n := by
  intro t _ f
  simp [swap,signal,phase,pair,S,Int.neg_mul]
  omega

theorem constant_read (t i : Nat) :
    swap.readAt signal inspect t i = 2 * phase (t+i) := by
  simp [readAt,swap,signal,inspect,pair,S,twice]

theorem linear_growth (w : List Int) (n : Nat) :
    total (fun t => sq (weighted (swap.readAt signal inspect t) 0 w)) n =
      (n : Int) * (4 * sq (alt w)) := by
  have eq (t : Nat) :
      sq (weighted (swap.readAt signal inspect t) 0 w) = 4 * sq (alt w) := by
    have flip (i : Nat) : swap.readAt signal inspect t (i+1) =
        - swap.readAt signal inspect t i := by
      rw [constant_read,constant_read,← Nat.add_assoc,phase,Int.mul_neg]
    rw [mode _ _ flip,constant_read,Nat.add_zero,product_sq,product_sq,unit,Int.mul_one]
    rw [show sq 2 = 4 by decide,Int.mul_comm]
  simp only [eq,total_const]

/-- The normalizing factors for an individual network and receiver
are explicit. K may depend only on the delay weights. -/
def Universal (w : List Int) : Prop :=
  ∃ K : Int, 0 ≤ K ∧ ∀ {V : Type} (G : Network V) (u f : Trace V) (J : Flow V)
    (n : Nat) (B : Int), 0 ≤ B → G.Carries J (u 0) → G.Runs u (n+w.length) →
    (∀ t, t < n → Q G.sites (f t) ≤ B) →
    G.D * total (fun t => sq (weighted (G.readAt u f t) 0 w)) n ≤
      K * (B * Q G.bonds J)

theorem criterion (w : List Int) : Universal w ↔ alt w = 0 := by
  constructor
  · rintro ⟨K,hK,all⟩
    by_cases p : alt w = 0
    · exact p
    have a : 0 < sq (alt w) := by
      by_cases z : 0 < alt w
      · exact Int.mul_pos z z
      · have l : 0 < -alt w := by omega
        unfold sq
        rw [← Int.neg_mul_neg]
        exact Int.mul_pos l l
    have b := all swap signal inspect initial (K.natAbs+1) 2 (by decide) starts
       (runs_for _) (by intro t _; exact Int.le_refl 2)
    rw [linear_growth,show swap.D = 1 from rfl,Int.one_mul,
        show Q swap.bonds initial = 1 from rfl,Int.mul_one] at b
    have c := Int.mul_le_mul_of_nonneg_left (show 4 ≤ 4*sq (alt w) by omega)
      (show 0 ≤ ((K.natAbs+1 : Nat) : Int) by omega)
    omega
  · intro p
    refine ⟨2*sq (fee w : Int), Int.mul_nonneg (by decide) (sq_nn _), ?_⟩
    intro V G u f J n B pos start h b
    apply Int.le_trans (jitter w p start h f pos b)
    have a : G.reserve J (u 0) ≤ 2*Q G.bonds J := by
      have d := Int.mul_nonneg (Int.le_of_lt G.positive) (Q_nn G.sites (u 0))
      unfold reserve; omega
    have l := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left a pos)
      (sq_nn (fee w : Int))
    apply Int.le_trans l
    rw [Int.mul_assoc 2,← Int.mul_left_comm (sq _) 2,Int.mul_left_comm B 2]
    exact Int.le_refl _

theorem equal_neighbors : Universal [1,1] := (criterion _).mpr (by decide)
theorem same_parity : ¬Universal [1,0,1] := fun h => (by decide : alt [1,0,1] ≠ 0) ((criterion _).mp h)
theorem separated : Universal [1,0,0,1] := (criterion _).mpr (by decide)

end Seed.Timing
