module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting sign fields with prescribed square parities

An array with side length n + 1 has n² elementary squares. A true
parity marks a square with an odd number of true corners. Fix those
n² parities arbitrarily. Exactly 2n + 1 boundary bits remain free.
-/

noncomputable section
namespace Distinctions.Observer.RenewalParity

abbrev Grid (n : ℕ) := Fin (n + 1) → Fin (n + 1) → Bool
abbrev Squares (n : ℕ) := Fin n → Fin n → Bool
abbrev Boundary (n : ℕ) := (Fin (n + 1) → Bool) × (Fin n → Bool)

variable {n : ℕ}

def boundary (x : Grid n) : Boundary n := (x 0, fun i => x i.succ 0)

def parity (x : Grid n) : Squares n := fun i j =>
  x i.castSucc j.castSucc ^^ x i.castSucc j.succ ^^ x i.succ j.castSucc ^^ x i.succ j.succ

def encode (x : Grid n) : Boundary n × Squares n := (boundary x, parity x)

/-- Three earlier corners predict the last one up to one innovation bit. -/
theorem recover (x : Grid n) (i j : Fin n) :
    x i.succ j.succ =
    (x i.castSucc j.castSucc ^^ x i.castSucc j.succ ^^ x i.succ j.castSucc ^^ parity x i j) := by
  unfold parity
  rw [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

theorem predict (x : Grid n) (i j : Fin n) (h : parity x i j = false) :
    x i.succ j.succ =
    (x i.castSucc j.castSucc ^^ x i.castSucc j.succ ^^ x i.succ j.castSucc) := by
  rw [recover x i j,h,Bool.xor_false]

theorem unique_grid {x y : Grid n} (hb : boundary x = boundary y)
    (hp : parity x = parity y) : x = y := by
  funext i
  induction i using Fin.induction with
  | zero => exact congrArg Prod.fst hb
  | succ i hi =>
    funext j
    induction j using Fin.induction with
    | zero => exact congrFun (congrArg Prod.snd hb) i
    | succ j hj =>
      rw [recover x i j,recover y i j,hi,hj,hp]

theorem boundary_card (n : ℕ) : Fintype.card (Boundary n) = 2 ^ (2*n + 1) := by
  simp only [Boundary,Fintype.card_prod,Fintype.card_pi_const,Fintype.card_bool,← pow_add]
  congr 1
  ring

theorem encode_bijective (n : ℕ) : Function.Bijective (encode (n := n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y h
    exact unique_grid (congrArg Prod.fst h) (congrArg Prod.snd h)
  · rw [Fintype.card_prod,boundary_card]
    simp only [Grid,Squares,Fintype.card_pi_const,Fintype.card_bool,← pow_mul,← pow_add]
    congr 1
    ring

def coordinates (n : ℕ) : Grid n ≃ Boundary n × Squares n :=
  Equiv.ofBijective encode (encode_bijective n)

abbrev Field (p : Squares n) := {x : Grid n // parity x = p}

def freeBoundary (p : Squares n) : Field p ≃ Boundary n where
  toFun x := boundary x.val
  invFun b := ⟨(coordinates n).symm (b,p), congrArg Prod.snd ((coordinates n).apply_symm_apply (b,p))⟩
  left_inv x := by
    apply Subtype.ext
    change (coordinates n).symm (boundary x.val,p) = x.val
    exact (congrArg (fun q => (coordinates n).symm (boundary x.val,q)) x.property.symm).trans
      ((coordinates n).symm_apply_apply x.val)
  right_inv b := congrArg Prod.fst ((coordinates n).apply_symm_apply (b,p))

theorem field_card (p : Squares n) : Fintype.card (Field p) = 2 ^ (2*n + 1) :=
  (Fintype.card_congr (freeBoundary p)).trans (boundary_card n)

end Distinctions.Observer.RenewalParity
