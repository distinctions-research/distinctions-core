module

public import Flux

@[expose] public section

/-!
# Which information survives in a passive receiver?

The coordinate list repeats edges to represent rational stationary flows.
A z gives the transported vector at the source of an edge, B z its
destination. Flatten matrix entries into real coordinates. Equality
of the two inner products below encodes balance and isometry, without
requiring equality of forward and backward rates.

The theorems identify the stationary subspace, its conserved tests and
the unique possible limit from common data. The passage from real
continuous-time evolution to convergence uses a separate finite-dimensional
argument. The last identity charges external changes at steady state.
-/

namespace PassiveReader
open Seed
variable {E V : Type}

structure Transport (E V : Type) where
  A : (V → Int) → E → Int
  B : (V → Int) → E → Int
  subA : ∀ f g e, A (fun i => f i - g i) e = A f e - A g e
  subB : ∀ f g e, B (fun i => f i - g i) e = B f e - B g e

variable (M : Transport E V)

def isometric (es : List E) :=
  ∀ f g, pair es (M.A f) (M.A g) = pair es (M.B f) (M.B g)

def fixed (es : List E) (z : V → Int) :=
  ∀ e ∈ es, M.A z e = M.B z e

def drift (es : List E) (z t : V → Int) :=
  pair es (M.A z) (M.B t) - pair es (M.B z) (M.B t)

def defect (es : List E) (z : V → Int) :=
  Q es (fun e => M.A z e - M.B z e)

theorem zero_norm {X : Type} (xs : List X) (f : X → Int) (zero : Q xs f = 0) :
    ∀ x ∈ xs, f x = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have e : sq (f x) + Q xs f = 0 := (sum_cons x xs (fun i => sq (f i))).symm.trans zero
    have a := sq_nn (f x)
    have b := Q_nn xs f
    have l : sq (f x) = 0 := by omega
    intro y hy
    rcases List.mem_cons.mp hy with rfl|p
    · unfold sq at l
      exact (Int.mul_eq_zero.mp l).elim id id
    · exact ih (by omega) y p

theorem pairing {es : List E} {f g h k : E → Int}
    (p : ∀ e ∈ es, f e = g e) (q : ∀ e ∈ es, h e = k e) :
    pair es f h = pair es g k := by
  unfold pair S
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  rw [p e he,q e he]

theorem loss {es : List E} (iso : isometric M es) (z : V → Int) :
    2*drift M es z z + defect M es z = 0 := by
  have a : Q es (M.A z) = Q es (M.B z) := iso z z
  unfold defect drift
  rw [Q_sub,a]
  change 2*(pair es (M.A z) (M.B z)-Q es (M.B z)) +
    (Q es (M.B z)+Q es (M.B z)-2*pair es (M.A z) (M.B z)) = 0
  omega

theorem invariant {es : List E} (iso : isometric M es) {t : V → Int}
    (p : fixed M es t) (z : V → Int) : drift M es z t = 0 := by
  have a : pair es (M.A z) (M.A t) = pair es (M.A z) (M.B t) :=
    pairing (fun _ _ => rfl) p
  unfold drift
  rw [← a,iso,Int.sub_self]

theorem kernel {es : List E} (iso : isometric M es) (z : V → Int) :
    (∀ t, drift M es z t = 0) ↔ fixed M es z := by
  constructor
  · intro h
    have a := loss M iso z
    rw [h] at a
    have b : defect M es z = 0 := by omega
    intro e he
    exact Int.sub_eq_zero.mp (zero_norm _ _ b e he)
  · intro h t
    unfold drift
    exact Int.sub_eq_zero.mpr (pairing h (fun _ _ => rfl))

theorem same_support {es fs : List E} (left : isometric M es)
    (right : isometric M fs) (live : ∀ e, e ∈ es ↔ e ∈ fs) (z : V → Int) :
    (∀ t, drift M es z t = 0) ↔ (∀ t, drift M fs z t = 0) := by
  rw [kernel M left,kernel M right]
  exact ⟨fun h e he => h e ((live e).mpr he),fun h e he => h e ((live e).mp he)⟩

/-- Stationary endpoints with the same conserved test values agree,
even if they arise from two different lists of positive traffic. -/
theorem identical {es fs : List E} (left : isometric M es)
    (right : isometric M fs) (live : ∀ e, e ∈ es ↔ e ∈ fs)
    (vs : List V) (all : ∀ i, i ∈ vs) (a b : V → Int)
    (fa : ∀ t, drift M es a t = 0) (fb : ∀ t, drift M fs b t = 0)
    (start : ∀ t, fixed M es t → pair vs a t = pair vs b t) :
    a = b := by
  have p := (kernel M left a).mp fa
  have q := (kernel M right b).mp fb
  let z := fun i => a i - b i
  have same : fixed M es z := by
    intro e h
    unfold z
    rw [M.subA,M.subB,p e h,q e ((live e).mp h)]
  have h := start z same
  have n : Q vs z = 0 := by
    change S vs (fun i => (a i-b i)*z i) = 0
    simp only [Int.sub_mul,sum_sub]
    exact Int.sub_eq_zero.mpr h
  funext i
  exact Int.sub_eq_zero.mp (zero_norm vs z n i (all i))

theorem refill {es : List E} (iso : isometric M es)
    (z : V → Int) (external : (V → Int) → Int)
    (steady : ∀ t, drift M es z t + external t = 0) :
    defect M es z = 2*external z := by
  have a := loss M iso z
  have b := steady z
  omega

end PassiveReader
