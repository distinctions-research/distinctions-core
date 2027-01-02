module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Two adjacent squares at a shared hub.
Physical coordinates (h,a,b,c,d,e) and edges
h-a, a-b, b-c, c-h, a-d, d-e, e-h.
One Turn is four complete hub-to-hub moves.
An experiment chooses such turns externally. No trajectory law assumed. -/
namespace Balance20
abbrev Five (α : Type) := α × α × α × α × α
abbrev Six (α : Type) := α × Five α
abbrev Marks := Five Bool

/- On either side of a bipartite edge the move physically complements
   an incoming bit. In the frames differing by a complement the bit
   appears unchanged. -/
def paint (x c : Bool) : Bool := if c then !x else x

theorem framed_edge (x c : Bool) : paint (!x) (!c) = paint x c := by
  cases x <;> cases c <;> rfl

/-- A completed crossing is a swap of residents. With a hole symbol at
the hub this is also a swap on the framed vacancy slots. -/
inductive Bond where
  | ha | ab | bc | ch | ad | de | eh

open Bond

def step {α} (i : Bond) (v : Six α) : Six α :=
  let (h,a,b,c,d,e) := v
  match i with
  | ha => (a,h,b,c,d,e)
  | ab => (h,b,a,c,d,e)
  | bc => (h,a,c,b,d,e)
  | ch => (c,a,b,h,d,e)
  | ad => (h,d,b,c,a,e)
  | de => (h,a,b,c,e,d)
  | eh => (e,a,b,c,d,h)

inductive Turn where
  | pad | L | R | Ll | Rr

open Turn
def edges : Turn → List Bond
  | pad => [ha,ha,ha,ha]
  | L   => [ha,ab,bc,ch]
  | R   => [ha,ad,de,eh]
  | Ll  => [ch,bc,ab,ha]
  | Rr  => [eh,de,ad,ha]

def rotate {α} (t : Turn) (w : Five α) : Five α :=
  let (a,b,c,d,e) := w
  match t with
  | pad => w
  | L => (b,c,a,d,e)
  | R => (d,b,c,e,a)
  | Ll => (c,a,b,d,e)
  | Rr => (e,b,c,a,d)

def walk {α} (w : Six α) (p : List Bond) := p.foldl (fun u i => step i u) w
def run {α} (w : Five α) (p : List Turn) := p.foldl (fun u i => rotate i u) w

theorem turn {α} (t : Turn) (h : α) (w : Five α) :
    walk (h,w) (edges t) = (h,rotate t w) := by
  cases t <;> rfl

theorem turns {α} (p : List Turn) (h : α) (w : Five α) :
    walk (h,w) (p.flatMap edges) = (h,run w p) := by
  induction p generalizing w with
  | nil => rfl
  | cons t p ih =>
    change walk (h,w) (edges t ++ p.flatMap edges) = (h,run (rotate t w) p)
    have : walk (h,w) (edges t ++ p.flatMap edges) =
            walk (walk (h,w) (edges t)) (p.flatMap edges) := List.foldl_append
    rw [this, turn, ih]

theorem length (p : List Turn) : (p.flatMap edges).length = 4 * p.length := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    have h : (edges t).length = 4 := by cases t <;> rfl
    rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons]
    omega

def wt (w : Marks) : ℕ :=
  let (a,b,c,d,e) := w
  a.toNat + b.toNat + c.toNat + d.toNat + e.toNat

theorem weight_turn (t : Turn) (w : Marks) : wt (rotate t w) = wt w := by
  cases t <;> simp only [wt,rotate] <;> omega

theorem weight (p : List Turn) (w : Marks) : wt (run w p) = wt w := by
  induction p generalizing w with
  | nil => rfl
  | cons t p ih => exact (ih (rotate t w)).trans (weight_turn t w)

def Cell (w : Marks) := {u : Marks // wt u = wt w}
instance (w : Marks) : Fintype (Cell w) := by unfold Cell; infer_instance

set_option maxHeartbeats 2000000 in
theorem cell_bound (w : Marks) : Fintype.card (Cell w) ≤ 10 := by
  have h : wt w < 6 := by
    rcases w with ⟨a,b,c,d,e⟩
    simp only [wt]
    have ha := Bool.toNat_le a
    have hb := Bool.toNat_le b
    have hc := Bool.toNat_le c
    have hd := Bool.toNat_le d
    have he := Bool.toNat_le e
    omega
  let j : Fin 6 := ⟨wt w,h⟩
  have hc : ∀ k : Fin 6, Fintype.card {u : Marks // wt u = k.val} ≤ 10 := by
    decide +kernel
  exact hc j

/-- Explicit certificates of the 60 routes, each padded to 6 turns. -/
def words : List (List Turn) := [
  [pad, pad, pad, pad, pad, pad],
  [L, pad, pad, pad, pad, pad],
  [R, pad, pad, pad, pad, pad],
  [Ll, pad, pad, pad, pad, pad],
  [Rr, pad, pad, pad, pad, pad],
  [L, R, pad, pad, pad, pad],
  [L, Rr, pad, pad, pad, pad],
  [R, L, pad, pad, pad, pad],
  [R, Ll, pad, pad, pad, pad],
  [Ll, R, pad, pad, pad, pad],
  [Ll, Rr, pad, pad, pad, pad],
  [Rr, L, pad, pad, pad, pad],
  [Rr, Ll, pad, pad, pad, pad],
  [L, R, L, pad, pad, pad],
  [L, R, Ll, pad, pad, pad],
  [L, Rr, L, pad, pad, pad],
  [L, Rr, Ll, pad, pad, pad],
  [R, L, R, pad, pad, pad],
  [R, L, Rr, pad, pad, pad],
  [R, Ll, R, pad, pad, pad],
  [R, Ll, Rr, pad, pad, pad],
  [Ll, R, L, pad, pad, pad],
  [Ll, R, Ll, pad, pad, pad],
  [Ll, Rr, L, pad, pad, pad],
  [Ll, Rr, Ll, pad, pad, pad],
  [Rr, L, R, pad, pad, pad],
  [Rr, L, Rr, pad, pad, pad],
  [Rr, Ll, R, pad, pad, pad],
  [Rr, Ll, Rr, pad, pad, pad],
  [L, R, L, R, pad, pad],
  [L, R, L, Rr, pad, pad],
  [L, R, Ll, R, pad, pad],
  [L, R, Ll, Rr, pad, pad],
  [L, Rr, L, R, pad, pad],
  [L, Rr, L, Rr, pad, pad],
  [L, Rr, Ll, R, pad, pad],
  [L, Rr, Ll, Rr, pad, pad],
  [R, L, R, L, pad, pad],
  [R, L, Rr, L, pad, pad],
  [R, L, Rr, Ll, pad, pad],
  [R, Ll, R, L, pad, pad],
  [R, Ll, R, Ll, pad, pad],
  [R, Ll, Rr, L, pad, pad],
  [Ll, R, L, R, pad, pad],
  [Ll, R, L, Rr, pad, pad],
  [Ll, R, Ll, R, pad, pad],
  [Ll, Rr, L, R, pad, pad],
  [Ll, Rr, Ll, R, pad, pad],
  [Ll, Rr, Ll, Rr, pad, pad],
  [Rr, L, R, Ll, pad, pad],
  [Rr, L, Rr, L, pad, pad],
  [Rr, Ll, R, L, pad, pad],
  [Rr, Ll, Rr, Ll, pad, pad],
  [L, R, L, R, L, pad],
  [L, R, Ll, Rr, L, pad],
  [L, Rr, L, Rr, L, pad],
  [L, Rr, Ll, R, L, pad],
  [R, L, Rr, Ll, R, pad],
  [R, Ll, Rr, L, R, pad],
  [L, R, Ll, Rr, L, R]]

abbrev Code := Fin 60
def route (i : Code) : List Turn := words.get i
def tags (i : Code) := run (0,1,2,3,4) (route i)

theorem cost (i : Code) : ((route i).flatMap edges).length = 24 := by
  have hs : ∀ k : Code, (route k).length = 6 := by decide +kernel
  rw [length,hs]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem separation : Function.Injective tags := by
  have h : ∀ i j : Code, tags i = tags j → i = j := by decide +kernel
  exact fun {i j} => h i j

variable {m : ℕ}
abbrev Input (m : ℕ) := Fin m → Code
abbrev Pattern (m : ℕ) := Fin m → Marks
abbrev Jobs (m : ℕ) := Fin m → Five ℕ

def outcome (w : Pattern m) (r : Input m) : Pattern m :=
  fun i => run (w i) (route (r i))
def assigned (r : Input m) : Jobs m := fun i => tags (r i)

theorem distinct : Function.Injective (@assigned m) := by
  intro f g he
  funext i
  exact separation (congrFun he i)

theorem total (n : ℕ) : Fintype.card (Input n) = 60^n := by
  simp [Input, Code]

abbrev Visible (w : Pattern m) := (i : Fin m) → Cell (w i)
def view (w : Pattern m) (r : Input m) : Visible w :=
  fun i => ⟨outcome w r i, weight _ _⟩

theorem view_bound (w : Pattern m) : Fintype.card (Visible w) ≤ 10^m := by
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _i : Fin m, (10 : ℕ) := Finset.prod_le_prod (fun i _ => cell_bound (w i))
    _ = _ := by simp

variable {Aux : Type} [Fintype Aux]
abbrev Good (w : Pattern m) (hint : Input m → Aux)
    (reader : Pattern m → Aux → Jobs m) :=
  {r : Input m // reader (outcome w r) (hint r) = assigned r}

theorem success_bound (w : Pattern m) (hint : Input m → Aux)
    (reader : Pattern m → Aux → Jobs m) :
    Fintype.card (Good w hint reader) ≤ (∏ i : Fin m, Fintype.card (Cell (w i))) *
      Fintype.card Aux := by
  let f : Good w hint reader → Visible w × Aux := fun x => (view w x.val, hint x.val)
  have hf : Function.Injective f := by
    intro a b e
    have h1 : view w a.val = view w b.val := congrArg Prod.fst e
    have h2 : hint a.val = hint b.val := congrArg Prod.snd e
    have h3 : outcome w a.val = outcome w b.val := by
      funext i
      exact congrArg Subtype.val (congrFun h1 i)
    apply Subtype.ext
    apply distinct
    rw [← a.property, ← b.property, h3, h2]
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod,Fintype.card_pi] at h
  exact h

theorem sixfold (w : Pattern m) (hint : Input m → Aux)
    (reader : Pattern m → Aux → Jobs m) :
    Fintype.card (Good w hint reader) * 6^m ≤ Fintype.card (Input m) * Fintype.card Aux := by
  have h := success_bound w hint reader
  have hv := view_bound w
  rw [Fintype.card_pi] at hv
  calc
    _ ≤ (10^m * Fintype.card Aux) * 6^m :=
      Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_right _ hv))
    _ = _ := by rw [Nat.mul_right_comm, ← Nat.mul_pow,total]

theorem exact_cost (w : Pattern m) (hint : Input m → Aux)
    (reader : Pattern m → Aux → Jobs m)
    (ok : ∀ r, reader (outcome w r) (hint r) = assigned r) : 6^m ≤ Fintype.card Aux := by
  have h := sixfold w hint reader
  have ht : Fintype.card (Input m) ≤ Fintype.card (Good w hint reader) :=
    Fintype.card_le_of_injective (fun r => (⟨r,ok r⟩ : Good w hint reader))
      (fun _ _ h => congrArg Subtype.val h)
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ ht).trans h)
    (by rw [total]; exact Nat.pow_pos (by decide))

end Balance20
#print axioms Balance20.framed_edge
#print axioms Balance20.turn
#print axioms Balance20.turns
#print axioms Balance20.length
#print axioms Balance20.weight_turn
#print axioms Balance20.weight
#print axioms Balance20.cell_bound
#print axioms Balance20.cost
#print axioms Balance20.separation
#print axioms Balance20.distinct
#print axioms Balance20.total
#print axioms Balance20.view_bound
#print axioms Balance20.success_bound
#print axioms Balance20.sixfold
#print axioms Balance20.exact_cost
