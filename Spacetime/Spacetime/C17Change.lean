module

public import Std

@[expose] public section

/-!
Recursion C17. The four-bit gate, the 3 × 3 transfer, and the adaptive route.

An X mask acts by XOR on a basis string. A Z mask emits its parity pairing
with that string as a sign exponent. We prove both basis identities for every
input and mask. The circuit keeps both C triples in its explicit wire space.
-/
namespace Distinctions.Recursion.C17.Change

local instance : Std.Commutative (α := Bool) (· ^^ ·) := ⟨Bool.xor_comm⟩

abbrev I := Fin 3
abbrev Triple := I → Bool
abbrev Quad := Fin 4 → Bool

def parity (x : Quad) : Bool := x 0 ^^ x 1 ^^ x 2 ^^ x 3
def G (x : Quad) : Quad := fun i => x i ^^ parity x
def plus4 (x m : Quad) : Quad := fun i => x i ^^ m i
def dot4 (x m : Quad) : Bool := parity fun i => x i && m i

private def pack (a b c d : Bool) : Quad := fun i =>
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

private theorem repack (x : Quad) : pack (x 0) (x 1) (x 2) (x 3) = x := by
  funext i
  have h : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  rcases h i with rfl | rfl | rfl | rfl <;> rfl

theorem G_others (x : Quad) :
    G x 0 = (x 1 ^^ x 2 ^^ x 3) ∧ G x 1 = (x 0 ^^ x 2 ^^ x 3) ∧
    G x 2 = (x 0 ^^ x 1 ^^ x 3) ∧ G x 3 = (x 0 ^^ x 1 ^^ x 2) := by
  unfold G parity
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> decide

theorem G_involution (x : Quad) : G (G x) = x := by
  have h : parity (G x) = parity x := by
    simp only [G, parity]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> rfl
  funext i
  change (G x i ^^ parity (G x)) = x i
  rw [h]
  simp [G]

set_option maxHeartbeats 2000000 in
private theorem parity_order : ∀ i j k l : Fin 4,
    i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l →
    ∀ a b c d : Bool, (pack a b c d i ^^ pack a b c d j ^^ pack a b c d k ^^ pack a b c d l)
      = parity (pack a b c d) := by decide

/-- Every permutation of the four wires commutes with the gate. -/
theorem G_equivariant (f : Fin 4 → Fin 4) (hf : Function.Injective f) (x : Quad) :
    G (x ∘ f) = G x ∘ f := by
  have hx := parity_order (f 0) (f 1) (f 2) (f 3)
    ⟨fun h => absurd (hf h) (by decide), fun h => absurd (hf h) (by decide),
     fun h => absurd (hf h) (by decide), fun h => absurd (hf h) (by decide),
     fun h => absurd (hf h) (by decide), fun h => absurd (hf h) (by decide)⟩
    (x 0) (x 1) (x 2) (x 3)
  rw [repack] at hx
  have h : parity (x ∘ f) = parity x := hx
  funext i
  exact congrArg (fun t => x (f i) ^^ t) h

theorem G_X (x m : Quad) : G (plus4 x m) = plus4 (G x) (G m) := by
  funext i
  simp only [G, plus4, parity]
  ac_rfl

theorem G_Z (x m : Quad) : dot4 (G x) (G m) = dot4 x m := by
  have core : ∀ a b c d e f g h : Bool,
      dot4 (G (pack a b c d)) (G (pack e f g h)) = dot4 (pack a b c d) (pack e f g h) := by
    decide
  simpa only [repack] using core (x 0) (x 1) (x 2) (x 3) (m 0) (m 1) (m 2) (m 3)

def singleton4 (i : Fin 4) : Quad := fun j => decide (j = i)
def complement4 (i : Fin 4) : Quad := fun j => decide (j ≠ i)

theorem G_singleton (i : Fin 4) : G (singleton4 i) = complement4 i := by
  funext j
  exact (show ∀ k l, G (singleton4 k) l = complement4 k l by decide) i j

theorem G_complement (i : Fin 4) : G (complement4 i) = singleton4 i := by
  rw [← G_singleton, G_involution]

theorem G_single_XZ (i : Fin 4) (x : Quad) :
    G (plus4 x (singleton4 i)) = plus4 (G x) (complement4 i) ∧
    dot4 (G x) (complement4 i) = dot4 x (singleton4 i) := by
  rw [← G_singleton, G_X, G_Z]
  exact ⟨rfl, rfl⟩

structure Wires where
  A : Triple
  B : I → Triple
  C : Bool → Triple

theorem wires_ext {x y : Wires} (ha : x.A = y.A) (hb : x.B = y.B) (hc : x.C = y.C) :
    x = y := by
  cases x; cases y; cases ha; cases hb; cases hc; rfl

def plus (x m : Wires) : Wires :=
  ⟨fun i => x.A i ^^ m.A i, fun i j => x.B i j ^^ m.B i j, fun s j => x.C s j ^^ m.C s j⟩

def p3 (r : Triple) : Bool := r 0 ^^ r 1 ^^ r 2
def pair3 (x y : Triple) : Bool := p3 fun i => x i && y i
def dot (x m : Wires) : Bool :=
  pair3 x.A m.A ^^ p3 (fun i => pair3 (x.B i) (m.B i)) ^^
    pair3 (x.C false) (m.C false) ^^ pair3 (x.C true) (m.C true)

def row (x : Wires) (i : I) : Quad := Fin.cases (x.A i) (x.B i)

def first (x : Wires) : Wires :=
  ⟨fun i => G (row x i) 0, fun i j => G (row x i) j.succ, x.C⟩

theorem first_row (x : Wires) (i : I) : row (first x) i = G (row x i) := by
  funext j
  cases j using Fin.cases <;> rfl

theorem first_involution (x : Wires) : first (first x) = x := by
  apply wires_ext
  · funext i
    exact congrFun ((congrArg G (first_row x i)).trans (G_involution (row x i))) 0
  · funext i j
    exact congrFun ((congrArg G (first_row x i)).trans (G_involution (row x i))) j.succ
  · rfl

private theorem row_plus (x m : Wires) (i : I) :
    row (plus x m) i = plus4 (row x i) (row m i) := by
  funext j
  cases j using Fin.cases <;> rfl

theorem first_X (x m : Wires) : first (plus x m) = plus (first x) (first m) := by
  have r (i : I) := (congrArg G (row_plus x m i)).trans (G_X (row x i) (row m i))
  exact wires_ext (funext fun i => congrFun (r i) 0)
    (funext fun i => funext fun j => congrFun (r i) j.succ) rfl

private theorem dot_rows (x m : Wires) :
    dot x m = (p3 (fun i => dot4 (row x i) (row m i)) ^^
    pair3 (x.C false) (m.C false) ^^ pair3 (x.C true) (m.C true)) := by
  have r (i : I) : dot4 (row x i) (row m i) = ((x.A i && m.A i) ^^ pair3 (x.B i) (m.B i)) := by
    change ((x.A i && m.A i) ^^ (x.B i 0 && m.B i 0) ^^ (x.B i 1 && m.B i 1) ^^
      (x.B i 2 && m.B i 2)) = _
    simp only [pair3, p3, Bool.xor_assoc]
  simp only [r, dot, pair3, p3]
  ac_rfl

theorem first_Z (x m : Wires) : dot (first x) (first m) = dot x m := by
  rw [dot_rows, dot_rows x]
  simp only [first_row, G_Z]
  rfl

/-- Route false keeps columns. Route true takes the slanted triples j+i mod 3. -/
def col (s : Bool) (i j : I) : I := j + (if s then i else 0)
def uncol (s : Bool) (i j : I) : I := j - (if s then i else 0)

theorem col_uncol : ∀ s i j, col s i (uncol s i j) = j := by decide
theorem uncol_col : ∀ s i j, uncol s i (col s i j) = j := by decide

/-- Change of coordinates making the second layer a copy of the first. -/
def gather (s : Bool) (x : Wires) : Wires :=
  ⟨x.C s, fun j i => x.B i (col s i j), fun t => if t = s then x.A else x.C t⟩

def scatter (s : Bool) (x : Wires) : Wires :=
  ⟨x.C s, fun i j => x.B (uncol s i j) i, fun t => if t = s then x.A else x.C t⟩

theorem scatter_gather (s : Bool) (x : Wires) : scatter s (gather s x) = x := by
  apply wires_ext
  · simp [scatter, gather]
  · funext i j
    simp [scatter, gather, col_uncol]
  · funext t
    cases s <;> cases t <;> rfl

theorem gather_scatter (s : Bool) (x : Wires) : gather s (scatter s x) = x := by
  apply wires_ext
  · simp [scatter, gather]
  · funext i j
    simp [scatter, gather, uncol_col]
  · funext t
    cases s <;> cases t <;> rfl

private theorem gather_X (s : Bool) (x m : Wires) :
    gather s (plus x m) = plus (gather s x) (gather s m) := by
  refine wires_ext rfl rfl ?_
  funext t
  cases s <;> cases t <;> rfl

private theorem gather_Z (s : Bool) (x m : Wires) :
    dot (gather s x) (gather s m) = dot x m := by
  have h (v : I → I → Bool) :
      p3 (fun j => p3 fun i => v i (col s i j)) = p3 (fun i => p3 (v i)) := by
    cases s
    · change (v 0 0 ^^ v 1 0 ^^ v 2 0 ^^ (v 0 1 ^^ v 1 1 ^^ v 2 1) ^^
        (v 0 2 ^^ v 1 2 ^^ v 2 2)) = _
      simp only [p3]
      ac_rfl
    · change (v 0 0 ^^ v 1 1 ^^ v 2 2 ^^ (v 0 1 ^^ v 1 2 ^^ v 2 0) ^^
        (v 0 2 ^^ v 1 0 ^^ v 2 1)) = _
      simp only [p3]
      ac_rfl
  have hb : p3 (fun j => pair3 ((gather s x).B j) ((gather s m).B j)) =
      p3 (fun i => pair3 (x.B i) (m.B i)) := h (fun i j => x.B i j && m.B i j)
  unfold dot
  rw [hb]
  cases s <;> simp [gather] <;> ac_rfl

def second (s : Bool) (x : Wires) : Wires := scatter s (first (gather s x))

theorem second_column (s : Bool) (x : Wires) (j : I) :
    row (gather s (second s x)) j = G (row (gather s x) j) := by
  rw [second, gather_scatter, first_row]

theorem second_involution (s : Bool) (x : Wires) : second s (second s x) = x := by
  rw [second, second, gather_scatter, first_involution, scatter_gather]

theorem second_X (s : Bool) (x m : Wires) :
    second s (plus x m) = plus (second s x) (second s m) := by
  have inj : Function.Injective (gather s) :=
    fun _ _ h => by simpa only [scatter_gather] using congrArg (scatter s) h
  apply inj
  simp only [second, gather_scatter, gather_X, first_X]

theorem second_Z (s : Bool) (x m : Wires) :
    dot (second s x) (second s m) = dot x m := by
  rw [← gather_Z s, second, second, gather_scatter, gather_scatter, first_Z, gather_Z]

def route (s : Bool) (x : Wires) : Wires := second s (first x)
def back (s : Bool) (x : Wires) : Wires := first (second s x)

theorem back_route (s : Bool) (x : Wires) : back s (route s x) = x := by
  rw [back, route, second_involution, first_involution]

theorem route_back (s : Bool) (x : Wires) : route s (back s x) = x := by
  rw [route, back, first_involution, second_involution]

theorem route_X (s : Bool) (x m : Wires) :
    route s (plus x m) = plus (route s x) (route s m) := by
  simp only [route, first_X, second_X]

theorem route_Z (s : Bool) (x m : Wires) :
    dot (route s x) (route s m) = dot x m := by
  rw [route, route, second_Z, first_Z]

/-- Masks. Every unlisted wire, including the inactive C triple, is zero. -/
def blank : Triple := fun _ => false
def full : Triple := fun _ => true
def maskA (r : Triple) : Wires := ⟨r, fun _ => blank, fun _ => blank⟩
def rowsB (r : Triple) : Wires := ⟨blank, fun i _ => r i, fun _ => blank⟩
def maskC (s : Bool) : Wires := ⟨blank, fun _ => blank, fun t _ => decide (t = s)⟩

def image (s : Bool) (r : Triple) : Wires :=
  ⟨blank, fun i _ => r i ^^ p3 r, fun t _ => if t = s then p3 r else false⟩

theorem first_mask (r : Triple) : first (maskA r) = rowsB r := by
  apply wires_ext
  · funext i
    change G (Fin.cases (r i) blank) 0 = false
    cases r i <;> rfl
  · funext i j
    change G (Fin.cases (r i) blank) j.succ = r i
    cases r i <;> rfl
  · rfl

theorem second_mask (s : Bool) (r : Triple) : second s (rowsB r) = image s r := by
  have hp : parity (Fin.cases false r) = p3 r := by
    change (false ^^ r 0 ^^ r 1 ^^ r 2) = _
    rw [Bool.false_xor]
    rfl
  apply wires_ext
  · funext i
    cases s <;> rfl
  · funext i j
    change G (Fin.cases false r) i.succ = (r i ^^ p3 r)
    rw [← hp]
    rfl
  · funext t j
    have hz : G (Fin.cases false r) 0 = p3 r := (Bool.false_xor _).trans hp
    cases s <;> cases t <;> first | rfl | exact hz

/-- A closed form simultaneously covering all eight pure-A support patterns. -/
theorem mask_formula (s : Bool) (r : Triple) : route s (maskA r) = image s r := by
  rw [route, first_mask, second_mask]

theorem all_to_nine : first (maskA full) = rowsB full := first_mask full
theorem nine_to_C (s : Bool) : second s (rowsB full) = maskC s := by
  rw [second_mask]
  refine wires_ext rfl rfl ?_
  funext t
  cases s <;> cases t <;> rfl

theorem all_to_C (s : Bool) : route s (maskA full) = maskC s := by
  rw [route, all_to_nine, nine_to_C]

def one (i : I) : Triple := fun j => decide (j = i)
def other (i : I) : Triple := fun j => decide (j ≠ i)
def pair01 : Triple := other 2

theorem one_to_C_and_other_rows (s : Bool) (i : I) :
    route s (maskA (one i)) = plus (maskC s) (rowsB (other i)) := by
  rw [mask_formula]
  have hi : ∀ k, p3 (one k) = true := by decide
  apply wires_ext
  · rfl
  · funext j k
    change (decide (j = i) ^^ p3 (one i)) = (false ^^ decide (j ≠ i))
    rw [hi]
    by_cases h : j = i <;> simp [h]
  · funext t j
    change (if t = s then p3 (one i) else false) = (decide (t = s) ^^ false)
    rw [hi]
    cases s <;> cases t <;> rfl

theorem pair_to_rows (s : Bool) (i : I) :
    route s (maskA (other i)) = rowsB (other i) := by
  rw [mask_formula]
  have hi : ∀ k, p3 (other k) = false := by decide
  apply wires_ext
  · rfl
  · funext j k
    change (other i j ^^ p3 (other i)) = other i j
    rw [hi, Bool.xor_false]
  · funext t j
    change (if t = s then p3 (other i) else false) = false
    simp [hi]

theorem pair01_to_rows01 (s : Bool) : route s (maskA pair01) = rowsB pair01 :=
  pair_to_rows s 2

/-- These two equalities are the X shift and Z sign identities on basis states. -/
def Supports (U : Wires → Wires) (m n : Wires) : Prop :=
  (∀ x, U (plus x m) = plus (U x) n) ∧ (∀ x, dot (U x) n = dot x m)

theorem route_supports (s : Bool) {m n : Wires} (h : route s m = n) :
    Supports (route s) m n := by
  subst n
  exact ⟨fun x => route_X s x m, fun x => route_Z s x m⟩

theorem joint_XZ (s : Bool) :
    Supports first (maskA full) (rowsB full) ∧
    Supports (second s) (rowsB full) (maskC s) ∧
    Supports (route s) (maskA full) (maskC s) := by
  refine ⟨?_, ?_, route_supports s (all_to_C s)⟩
  · rw [← all_to_nine]
    exact ⟨fun x => first_X x _, fun x => first_Z x _⟩
  · rw [← nine_to_C s]
    exact ⟨fun x => second_X s x _, fun x => second_Z s x _⟩

theorem single_XZ (s : Bool) (i : I) :
    Supports (route s) (maskA (one i)) (plus (maskC s) (rowsB (other i))) :=
  route_supports s (one_to_C_and_other_rows s i)

theorem pair_XZ (s : Bool) (i : I) :
    Supports (route s) (maskA (other i)) (rowsB (other i)) :=
  route_supports s (pair_to_rows s i)

/-- A pure-A mask misses B after the transformation iff it was uniform.
    Apply independently to X and Z masks of any unframed Pauli. -/
theorem no_residue_iff (s : Bool) (r : Triple) :
    (∀ i j, (route s (maskA r)).B i j = false) ↔ (r = blank ∨ r = full) := by
  rw [mask_formula]
  constructor
  · intro h
    have hc : r = fun _ => p3 r := by
      funext i
      have z : (r i ^^ p3 r) = false := h i 0
      exact (Bool.xor_left_inj (z := p3 r)).mp (z.trans (Bool.xor_self (p3 r)).symm)
    rw [hc]
    cases p3 r
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> intro i j <;> rfl

/-! Adaptive routing. The sign comparison is internal and readable on B. -/

def gA (x : Wires) : Bool := x.A 0 ^^ x.A 1
def gB (x : Wires) : Bool := p3 (x.B 0) ^^ p3 (x.B 1)
def h (x : Wires) : Bool := x.C false 0 ^^ x.C false 1 ^^ x.C true 0 ^^ x.C true 1

private theorem dot_A (x : Wires) : dot x (maskA pair01) = gA x := by
  have ha : pair01 0 = true := rfl
  have hb : pair01 1 = true := rfl
  have hc : pair01 2 = false := rfl
  simp [dot, maskA, pair3, p3, blank, ha, hb, hc, gA]

private theorem dot_B (x : Wires) : dot x (rowsB pair01) = gB x := by
  have ha : pair01 0 = true := rfl
  have hb : pair01 1 = true := rfl
  have hc : pair01 2 = false := rfl
  simp [dot, rowsB, pair3, p3, blank, ha, hb, hc, gB]

private theorem dot_full (x : Wires) : dot x (maskA full) = p3 x.A := by
  simp [dot, maskA, pair3, p3, blank, full]

private theorem dot_C (x : Wires) (s : Bool) : dot x (maskC s) = p3 (x.C s) := by
  cases s <;> simp [dot, maskC, pair3, p3, blank]

theorem first_reads (x : Wires) : gB (first x) = gA x := by
  rw [← dot_B, ← dot_A, ← first_mask, first_Z]

theorem second_preserves (s : Bool) (x : Wires) : gB (second s x) = gB x := by
  have stable : second s (rowsB pair01) = rowsB pair01 := by
    simpa only [route, first_mask] using pair01_to_rows01 s
  rw [← dot_B, ← dot_B x]
  simpa only [stable] using second_Z s x (rowsB pair01)

def controlled (x : Wires) : Wires := second (gB x) x

theorem controlled_involution (x : Wires) : controlled (controlled x) = x := by
  simp only [controlled, second_preserves, second_involution]

theorem controlled_route (x : Wires) : controlled (first x) = route (gA x) x := by
  rw [controlled, first_reads, route]

theorem stable_choice (x : Wires) : gB (controlled (first x)) = gA x := by
  rw [controlled, second_preserves, first_reads]

private theorem gA_complement (x : Wires) : gA (plus x (maskA full)) = gA x := by
  simp only [gA, plus, maskA, full]
  cases x.A 0 <;> cases x.A 1 <;> rfl

theorem controlled_X (x : Wires) : controlled (first (plus x (maskA full))) =
    plus (controlled (first x)) (maskC (gA x)) := by
  rw [controlled_route, gA_complement, route_X, all_to_C, controlled_route]

theorem controlled_Z (x : Wires) : p3 ((controlled (first x)).C (gA x)) = p3 x.A := by
  rw [controlled_route, ← dot_C, ← dot_full, ← all_to_C (gA x), route_Z]

/-! The two gauge coordinates can be swapped by a basis permutation. -/

/-- Toggle gB using B00, and h using C00 and C02. -/
def bump (x : Wires) (d : Bool) : Wires :=
  ⟨x.A,
   fun i j => if i = 0 ∧ j = 0 then x.B i j ^^ d else x.B i j,
   fun t j => if t = false ∧ j ≠ 1 then x.C t j ^^ d else x.C t j⟩

private theorem bump_twice (x : Wires) (d : Bool) : bump (bump x d) d = x := by
  apply wires_ext
  · rfl
  · funext i j
    by_cases e : i = 0 ∧ j = 0 <;> simp [bump, e]
  · funext t j
    by_cases e : t = false ∧ j ≠ 1 <;> simp [bump, e]

private theorem gB_bump (x : Wires) (d : Bool) : gB (bump x d) = (gB x ^^ d) := by
  change ((x.B 0 0 ^^ d) ^^ x.B 0 1 ^^ x.B 0 2 ^^ p3 (x.B 1)) = _
  unfold gB p3
  ac_rfl

private theorem h_bump (x : Wires) (d : Bool) : h (bump x d) = (h x ^^ d) := by
  change ((x.C false 0 ^^ d) ^^ x.C false 1 ^^ x.C true 0 ^^ x.C true 1) = _
  unfold h
  ac_rfl

def exchange (x : Wires) : Wires := bump x (gB x ^^ h x)

theorem exchange_flags (x : Wires) : gB (exchange x) = h x ∧ h (exchange x) = gB x := by
  rw [exchange, gB_bump, h_bump]
  cases gB x <;> cases h x <;> decide

theorem exchange_involution (x : Wires) : exchange (exchange x) = x := by
  change bump (exchange x) (gB (exchange x) ^^ h (exchange x)) = x
  rw [(exchange_flags x).1, (exchange_flags x).2, Bool.xor_comm (h x), exchange, bump_twice]

private theorem h_fullC (x : Wires) (s : Bool) : h (plus x (maskC s)) = h x := by
  cases s <;> simp only [h, plus, maskC] <;>
    cases x.C false 0 <;> cases x.C false 1 <;> cases x.C true 0 <;>
    cases x.C true 1 <;> rfl

theorem exchange_X (x : Wires) (s : Bool) :
    exchange (plus x (maskC s)) = plus (exchange x) (maskC s) := by
  have keep : gB (plus x (maskC s)) = gB x := by
    simp [gB, plus, maskC, blank, p3]
  rw [exchange, keep, h_fullC, exchange]
  apply wires_ext
  · rfl
  · funext i j
    by_cases e : i = 0 ∧ j = 0 <;> simp [bump, plus, e, maskC, blank]
  · funext t j
    by_cases e : t = false ∧ j ≠ 1
    · simp only [bump, plus, ite_eq_left e]
      ac_rfl
    · simp only [bump, plus, ite_eq_right e]

theorem exchange_Z (x : Wires) (s : Bool) :
    p3 ((exchange x).C s) = p3 (x.C s) := by
  cases s
  · let d := gB x ^^ h x
    change ((x.C false 0 ^^ d) ^^ x.C false 1 ^^ (x.C false 2 ^^ d)) = _
    rw [show ((x.C false 0 ^^ d) ^^ x.C false 1 ^^ (x.C false 2 ^^ d)) =
      (p3 (x.C false) ^^ (d ^^ d)) by unfold p3; ac_rfl]
    simp
  · rfl

/-- Actual adaptive encoder. A and B will no longer be needed to decode. -/
def encode (x : Wires) : Wires := exchange (controlled (first x))
def undo (x : Wires) : Wires := first (controlled (exchange x))

theorem undo_encode (x : Wires) : undo (encode x) = x := by
  rw [undo, encode, exchange_involution, controlled_involution, first_involution]

theorem encode_undo (x : Wires) : encode (undo x) = x := by
  rw [encode, undo, first_involution, controlled_involution, exchange_involution]

theorem new_address (x : Wires) : h (encode x) = gA x := by
  rw [encode, (exchange_flags _).2, stable_choice]

theorem encode_X (x : Wires) :
    encode (plus x (maskA full)) = plus (encode x) (maskC (gA x)) := by
  rw [encode, controlled_X, exchange_X]
  rfl

theorem encode_Z (x : Wires) : p3 ((encode x).C (gA x)) = p3 x.A := by
  rw [encode, exchange_Z, controlled_Z]

/-- Boolean exponents of the two signs (-1)^phase. -/
def intakePhase (x : Wires) : Bool := gA x && p3 x.A
def returnPhase (y : Wires) : Bool := h y && p3 (y.C (h y))

theorem correction (x : Wires) : (intakePhase x ^^ returnPhase (encode x)) = false := by
  rw [intakePhase, returnPhase, new_address, encode_Z, Bool.xor_self]

/-- The sign discrepancy when the intake is left uncorrected. -/
theorem intake_obligation (x : Wires) :
    (intakePhase x ^^ intakePhase (plus x (maskA full))) = gA x := by
  rw [intakePhase, intakePhase, gA_complement]
  simp only [p3, plus, maskA, full]
  cases gA x <;> cases x.A 0 <;> cases x.A 1 <;> cases x.A 2 <;> rfl

/-- Read h, move the selected triple to bank false, and keep both banks. -/
def choose (x : Wires) : Wires := ⟨x.A, x.B, fun t => x.C (t ^^ h x)⟩

theorem choose_preserves (x : Wires) : h (choose x) = h x := by
  change (x.C (false ^^ h x) 0 ^^ x.C (false ^^ h x) 1 ^^
    x.C (true ^^ h x) 0 ^^ x.C (true ^^ h x) 1) = h x
  cases e : h x
  · exact e
  · exact (show (x.C true 0 ^^ x.C true 1 ^^ x.C false 0 ^^ x.C false 1) = h x by
      unfold h; ac_rfl).trans e

theorem choose_involution (x : Wires) : choose (choose x) = x := by
  refine wires_ext rfl rfl ?_
  funext t
  change x.C ((t ^^ h (choose x)) ^^ h x) = _
  rw [choose_preserves]
  simp

theorem choose_X (x : Wires) :
    choose (plus x (maskC (h x))) = plus (choose x) (maskC false) := by
  refine wires_ext rfl rfl ?_
  funext t j
  change (plus x (maskC (h x))).C (t ^^ h (plus x (maskC (h x)))) j = _
  rw [h_fullC]
  simp only [choose, plus, maskC]
  cases t <;> cases h x <;> rfl

def deliver (x : Wires) : Wires := choose (encode x)

def Permutation (f : Wires → Wires) : Prop := Function.Injective f ∧ ∀ y, ∃ x, f x = y

theorem delivery_bijective : Permutation deliver := by
  have rev (x : Wires) : undo (choose (deliver x)) = x := by
    rw [deliver, choose_involution, undo_encode]
  constructor
  · intro x y e
    rw [← rev x, e, rev]
  · intro y
    exact ⟨undo (choose y), by rw [deliver, encode_undo, choose_involution]⟩

/-- Full adaptive transfer with the phase correction. Both the routing flag
    and the correction at readout use C alone. -/
theorem settlement : Permutation deliver ∧
    Supports deliver (maskA full) (maskC false) ∧
    (∀ x, (intakePhase x ^^ returnPhase (encode x)) = false) := by
  refine ⟨delivery_bijective, ⟨?_, ?_⟩, correction⟩
  · intro x
    rw [deliver, encode_X, ← new_address, choose_X]
    rfl
  · intro x
    rw [deliver, dot_C, dot_full]
    change p3 ((encode x).C (false ^^ h (encode x))) = p3 x.A
    rw [Bool.false_xor, new_address, encode_Z]

/-! Sharp support of the adaptive Z axis. -/

def addressedZ (y : Wires) : Bool := p3 (y.C (h y))

theorem readout_Z (x : Wires) : addressedZ (encode x) = p3 x.A := by
  rw [addressedZ, new_address, encode_Z]

theorem C_alone {x y : Wires} (same : (encode x).C = (encode y).C) :
    gA x = gA y ∧ p3 x.A = p3 y.A := by
  have addr : h (encode x) = h (encode y) := by rw [h, h, same]
  rw [← new_address x, ← new_address y, ← readout_Z x, ← readout_Z y,
    addressedZ, addressedZ, addr, same]
  exact ⟨rfl, rfl⟩

def toggle (y : Wires) (t : Bool) (j : I) : Wires :=
  ⟨y.A, y.B, fun u k => if u = t ∧ k = j then !y.C u k else y.C u k⟩

theorem toggle_site (y : Wires) (t : Bool) (j : I) :
    (toggle y t j).C t j = !y.C t j ∧
    (∀ u k, u ≠ t ∨ k ≠ j → (toggle y t j).C u k = y.C u k) := by
  constructor
  · simp [toggle]
  · intro u k e
    rcases e with e | e <;> simp [toggle, e]

private def witness (t : Bool) (j : I) : Wires :=
  ⟨blank, fun _ => blank, fun u k =>
    if j = 2 then decide (t = true ∧ u = false ∧ k = 0)
    else decide (t = false ∧ u = true ∧ k = 2)⟩

private theorem witness_changes_Z : ∀ t j, addressedZ (witness t j) ≠
    addressedZ (toggle (witness t j) t j) := by decide

/-- For every potential output site there are two basis inputs with opposite
    logical Z and encoded strings differing only at that one site, even if
    the old A and B slots remain available. The witnesses may change h. -/
theorem no_omission (t : Bool) (j : I) :
    ∃ x y, encode y = toggle (encode x) t j ∧ p3 x.A ≠ p3 y.A := by
  refine ⟨undo (witness t j), undo (toggle (witness t j) t j), ?_⟩
  rw [encode_undo, encode_undo, ← readout_Z, ← readout_Z (undo (toggle _ t j)),
    encode_undo, encode_undo]
  exact ⟨rfl, witness_changes_Z t j⟩

private def baseFlag (s : Bool) : Wires :=
  ⟨blank, fun _ => blank, fun u k => decide (s = true ∧ u = false ∧ k = 0)⟩

/-- A simultaneous flip at the same index of the two banks preserves h. -/
private def pairedFlip (s : Bool) (j : I) : Wires :=
  toggle (toggle (baseFlag s) s j) (!s) j

private theorem flag_witnesses : ∀ s j,
    h (baseFlag s) = s ∧ h (pairedFlip s j) = s ∧
    addressedZ (baseFlag s) ≠ addressedZ (pairedFlip s j) ∧
    (∀ k, k ≠ j → (pairedFlip s j).C s k = (baseFlag s).C s k) := by decide

/-- If h is supplied, a pair from the selected triple still fails. Here
    the other bank is unavailable and may differ between the two inputs. -/
theorem pair_fails_given_address (s : Bool) (j : I) :
    ∃ x y, gA x = s ∧ gA y = s ∧ p3 x.A ≠ p3 y.A ∧
      (∀ k, k ≠ j → (encode y).C s k = (encode x).C s k) := by
  refine ⟨undo (baseFlag s), undo (pairedFlip s j), ?_⟩
  rw [← new_address, ← new_address (undo (pairedFlip s j)),
      ← readout_Z, ← readout_Z (undo (pairedFlip s j)), encode_undo, encode_undo]
  exact flag_witnesses s j

#print axioms G_others
#print axioms G_involution
#print axioms G_equivariant
#print axioms G_X
#print axioms G_Z
#print axioms G_singleton
#print axioms G_complement
#print axioms G_single_XZ
#print axioms wires_ext
#print axioms first_row
#print axioms first_involution
#print axioms first_X
#print axioms first_Z
#print axioms col_uncol
#print axioms uncol_col
#print axioms scatter_gather
#print axioms gather_scatter
#print axioms second_column
#print axioms second_involution
#print axioms second_X
#print axioms second_Z
#print axioms back_route
#print axioms route_back
#print axioms route_X
#print axioms route_Z
#print axioms first_mask
#print axioms second_mask
#print axioms mask_formula
#print axioms all_to_nine
#print axioms nine_to_C
#print axioms all_to_C
#print axioms one_to_C_and_other_rows
#print axioms pair_to_rows
#print axioms pair01_to_rows01
#print axioms route_supports
#print axioms joint_XZ
#print axioms single_XZ
#print axioms pair_XZ
#print axioms no_residue_iff
#print axioms first_reads
#print axioms second_preserves
#print axioms controlled_involution
#print axioms controlled_route
#print axioms stable_choice
#print axioms controlled_X
#print axioms controlled_Z
#print axioms exchange_flags
#print axioms exchange_involution
#print axioms exchange_X
#print axioms exchange_Z
#print axioms undo_encode
#print axioms encode_undo
#print axioms new_address
#print axioms encode_X
#print axioms encode_Z
#print axioms correction
#print axioms intake_obligation
#print axioms choose_preserves
#print axioms choose_involution
#print axioms choose_X
#print axioms delivery_bijective
#print axioms settlement
#print axioms readout_Z
#print axioms C_alone
#print axioms toggle_site
#print axioms no_omission
#print axioms pair_fails_given_address

end Distinctions.Recursion.C17.Change
