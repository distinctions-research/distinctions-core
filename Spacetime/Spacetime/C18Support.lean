module

public import Std

@[expose] public section

/- Recursion C18, Listen §§12–14. Four support choices per active axis.
   Work with masses on a common denominator, scaled by 16 for joint events. -/
namespace Distinctions.C18.Support

inductive Role where
  | r | t | s | u
  deriving Repr, DecidableEq

open Role

def swapBank : Role → Role
  | r => s
  | s => r
  | t => u
  | u => t

/-- The four local support masks. true means a transverse X/Y axis, false is Z. -/
def mask (axis : Bool) (i : Fin 4) : Role → Bool
  | r => i == 0 || i == 3 || (axis && i == 2)
  | s => i == 1 || i == 2 || (axis && i == 3)
  | t => i == 0 || i == 2
  | u => i == 1 || i == 3

def count4 (f : Fin 4 → Bool) : Nat :=
  (f 0).toNat + (f 1).toNat + (f 2).toNat + (f 3).toNat

def hit (axis : Bool) (v : Role) := count4 fun i => mask axis i v

def both (axis : Bool) (v w : Role) :=
  count4 fun i => mask axis i v && mask axis i w

def differ (axis : Bool) (v w : Role) :=
  count4 fun i => mask axis i v != mask axis i w

theorem exchange_counts (axis : Bool) (v w : Role) :
    hit axis (swapBank v) = hit axis v ∧
    both axis (swapBank v) (swapBank w) = both axis v w := by
  cases axis <;> cases v <;> cases w <;> decide

theorem one_tail (axis : Bool) :
    ∀ i, mask axis i t ≠ mask axis i u := by
  cases axis <;> decide

theorem mask_counts (axis : Bool) :
    hit axis r = 2 + axis.toNat ∧ hit axis t = 2 ∧
    both axis r t = 1 + axis.toNat ∧ both axis r u = 1 ∧ both axis t u = 0 := by
  cases axis <;> decide

theorem separation_identity (axis : Bool) (v w : Role) :
    differ axis v w + 2 * both axis v w = hit axis v + hit axis w := by
  cases axis <;> cases v <;> cases w <;> decide

theorem local_twins (axis : Bool) (v w : Role) :
    differ axis v w = 0 ↔ v = w := by
  cases axis <;> cases v <;> cases w <;> decide

/-- x counts transverse activity and z longitudinal. -/
def localMismatch (x z : Nat) (v w : Role) :=
  4 * (x * differ true v w + z * differ false v w)

theorem local_margin (x z : Nat) (v w : Role) (h : v ≠ w) :
    4*(x+z) ≤ localMismatch x z v w := by
  have f : 1 ≤ differ true v w := Nat.one_le_iff_ne_zero.mpr
    (fun k => h ((local_twins true v w).mp k))
  have g : 1 ≤ differ false v w := Nat.one_le_iff_ne_zero.mpr
    (fun k => h ((local_twins false v w).mp k))
  have p := Nat.mul_le_mul_left x f
  have q := Nat.mul_le_mul_left z g
  simp only [Nat.mul_one] at p q
  unfold localMismatch
  omega

theorem twins_iff (x z : Nat) (v w : Role) (hp : 0 < x+z) :
    localMismatch x z v w = 0 ↔ v = w := by
  constructor
  · intro he
    apply Classical.byContradiction
    intro h
    have := local_margin x z v w h
    omega
  · intro h
    subst w
    simp [localMismatch, (local_twins true v v).mpr rfl,
      (local_twins false v v).mpr rfl]

/-- Product choice counts for the wire in another body. It can be inactive. -/
def crossMismatch (f g : Bool) (v w : Role) (active : Bool) :=
  let a := hit f v
  let b := if active then hit g w else 0
  a*(4-b)+(4-a)*b

theorem cross_margin (f g : Bool) (v w : Role) (active : Bool) :
    4 ≤ crossMismatch f g v w active := by
  cases f <;> cases g <;> cases v <;> cases w <;> cases active <;> decide

theorem summed_margin (events : List Nat)
    (h : ∀ m ∈ events, 4 ≤ m) : 4 * events.length ≤ events.sum := by
  induction events with
  | nil => simp
  | cons a as ih =>
    have p := h a (by simp)
    have q := ih (fun m hm => h m (by simp [hm]))
    simp only [List.length_cons, List.sum_cons]
    omega

def ring (x z : Nat) := 4 * (x * hit true r + z * hit false r)
def joint (x z : Nat) (a b : Role) :=
  4 * (x * both true a b + z * both false a b)
def remoteR (j k : Nat) := 2 * (j * hit true r + k * hit false r)
def remoteT (j k : Nat) := 2 * (j * hit true t + k * hit false t)

theorem signatures (x z : Nat) :
    ring x z = 4*(3*x+2*z) ∧
    2 * joint x z r t = ring x z + 4*x ∧
    joint x z r u = 4*(x+z) ∧ joint x z t u = 0 := by
  have a := mask_counts true
  have b := mask_counts false
  simp only [ring, joint, a.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2,
    b.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2, show (true).toNat = 1 from rfl, show (false).toNat = 0 from rfl]
  omega

theorem own_unique_among_banks (x z : Nat) (hx : 0 < x) :
    ring x z < 2 * joint x z r t ∧ 2 * joint x z r u < ring x z := by
  have := signatures x z
  omega

theorem foreign_bounds (x z j k : Nat) (hj : j ≤ x) (hk : k ≤ z) :
    2 * remoteR j k ≤ ring x z ∧ 2 * remoteR j k ≤ 3 * remoteT j k := by
  simp only [ring, remoteR, remoteT, (mask_counts true).1, (mask_counts false).1,
    (mask_counts true).2.1, (mask_counts false).2.1, show (true).toNat = 1 from rfl, show (false).toNat = 0 from rfl]
  omega

theorem opposite_margin (x z : Nat) :
    2 * joint x z r u = 3 * joint x z t u + 8*(x+z) := by
  have := signatures x z
  omega

theorem foreign_zero (j k : Nat) (h : remoteT j k = 0) : remoteR j k = 0 := by
  have := foreign_bounds j k j k (Nat.le_refl _) (Nat.le_refl _)
  omega



/- The common denominator is 16 times the number of total events.
   l is a lower bound on each body's transverse mass before multiplying by 16.
   Thus a primitive error of l/5 represents lambda/80.
   Signed counts may also be scaled arbitrarily to clear rational denominators. -/
def Near (l a b : Int) := 5*(a-b) ≤ l ∧ 5*(b-a) ≤ l
def cross (a b ab : Int) := a+b-ab
def mis (a b ab : Int) := a+b-2*cross a b ab
def own (a b ab : Int) := 2*cross a b ab-a
def opp (a b c ac bc : Int) := 2*cross a c ac-3*cross b c bc

theorem observed_cross (l a b ab u v uv : Int)
    (ha : Near l a u) (hb : Near l b v) (hab : Near l ab uv) :
    Near (3*l) (cross a b ab) (cross u v uv) := by
  unfold Near at *
  unfold cross
  omega

theorem same_class_robust (l a b ab u v uv : Int) (hl : l > 0)
    (ha : Near l a u) (hb : Near l b v) (hab : Near l ab uv)
    (hm : mis a b ab = 0 ∨ mis a b ab ≥ 4*l) :
    mis u v uv < 2*l ↔ mis a b ab = 0 := by
  unfold Near at *
  unfold mis cross at *
  omega

theorem own_robust (l a b ab u v uv : Int) (hl : l > 0)
    (ha : Near l a u) (hb : Near l b v) (hab : Near l ab uv)
    (hm : own a b ab ≤ 0 ∨ own a b ab ≥ 4*l) :
    own u v uv > 2*l ↔ own a b ab > 0 := by
  unfold Near at *
  unfold own cross at *
  omega

theorem opposite_robust (l a b c ac bc u v w uw vw : Int) (hl : l > 0)
    (ha : Near l a u) (hb : Near l b v) (hc : Near l c w)
    (hac : Near l ac uw) (hbc : Near l bc vw)
    (hm : opp a b c ac bc ≤ 0 ∨ opp a b c ac bc ≥ 8*l) :
    opp u v w uw vw > 4*l ↔ opp a b c ac bc > 0 := by
  unfold Near at *
  unfold opp cross at *
  omega

/-- Even ring and odd tail sizes distinguish the two roles. -/
theorem parity_separation (r t : Nat) (hr : r%2=0) (ht : t%2=1) :
    r ≠ t ∧ (r+t)%2 = 1 := by omega

end Distinctions.C18.Support

#print axioms Distinctions.C18.Support.exchange_counts
#print axioms Distinctions.C18.Support.one_tail
#print axioms Distinctions.C18.Support.mask_counts
#print axioms Distinctions.C18.Support.separation_identity
#print axioms Distinctions.C18.Support.local_twins
#print axioms Distinctions.C18.Support.local_margin
#print axioms Distinctions.C18.Support.twins_iff
#print axioms Distinctions.C18.Support.cross_margin
#print axioms Distinctions.C18.Support.summed_margin
#print axioms Distinctions.C18.Support.signatures
#print axioms Distinctions.C18.Support.own_unique_among_banks
#print axioms Distinctions.C18.Support.foreign_bounds
#print axioms Distinctions.C18.Support.opposite_margin
#print axioms Distinctions.C18.Support.foreign_zero
#print axioms Distinctions.C18.Support.observed_cross
#print axioms Distinctions.C18.Support.same_class_robust
#print axioms Distinctions.C18.Support.own_robust
#print axioms Distinctions.C18.Support.opposite_robust
#print axioms Distinctions.C18.Support.parity_separation
