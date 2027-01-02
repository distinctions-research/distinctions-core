module

public import Std

@[expose] public section

namespace Distinctions.C19
inductive Tree
| leaf (x : Bool)
| fork (x : Bool) (l r : Tree)
open Tree

def input : Tree → Bool
| leaf x | fork x _ _ => x

def command : Tree → Bool
| leaf _ => false
| fork _ _ _ => true

def out : Tree → Bool
| leaf x => x
| fork x l r => x ^^ input l ^^ input r

def last : Tree → Bool
| leaf x => x
| fork _ _ r => last r

def lawful : Tree → Prop
| leaf _ => True
| fork x l r => lawful l ∧ lawful r ∧ command l = out (fork x l r) ∧ command r = last l

def forks : Tree → Nat
| leaf _ => 0
| fork _ l r => 1 + forks l + forks r

def log : Tree → List Bool
| leaf x => [x]
| fork x l r => out (fork x l r) :: (log l ++ log r)

def bits : List Bool → Nat
| [] => 0
| x::xs => x.toNat + bits xs

def parity : List Bool → Bool
| [] => false
| x::xs => x ^^ parity xs

theorem bits_add (xs ys : List Bool) : bits (xs ++ ys) = bits xs + bits ys := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih => simp [bits, ih, Nat.add_assoc]

theorem parity_add (xs ys : List Bool) : parity (xs ++ ys) = (parity xs ^^ parity ys) := by
  induction xs with
  | nil => simp [parity]
  | cons x xs ih => simp [parity, ih]

theorem cancel_three (x a b : Bool) : ((x ^^ a ^^ b) ^^ (a ^^ b)) = x := by
  cases x <;> cases a <;> cases b <;> decide

theorem tree_parity (t : Tree) : parity (log t) = input t := by
  induction t with
  | leaf x => simp [log, parity, input]
  | fork x l r il ir => rw [log, parity, parity_add, il, ir, out]; exact cancel_three x (input l) (input r)

theorem size (t : Tree) : (log t).length = 2 * forks t + 1 := by
  induction t with
  | leaf x => simp [log, forks]
  | fork x l r il ir => simp only [log, List.length_cons, List.length_append, forks]; omega

theorem count (t : Tree) (h : lawful t) :
    forks t + (last t).toNat = (command t).toNat + bits (log t) := by
  induction t with
  | leaf x => simp [forks,last,command,log,bits]
  | fork x l r il ir =>
    obtain ⟨hl,hr,el,er⟩ := h
    have L := il hl
    have R := ir hr
    rw [el] at L
    rw [er] at R
    simp only [last, log, bits, bits_add, command, forks, Bool.toNat_true]
    omega

theorem odd (xs : List Bool) : (parity xs).toNat = bits xs % 2 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [parity, bits]
    cases e : parity xs <;> rw [e] at ih <;> cases x <;> simp at * <;> omega

theorem timing (t : Tree) (h : lawful t) :
    input t = (last t ^^ decide ((((log t).length - 1) / 2 - (command t).toNat) % 2 = 1)) := by
  have C := count t h
  have O := odd (log t)
  rw [tree_parity] at O
  have D : (command t).toNat ≤ forks t := by
    cases t <;> simp [command, forks] <;> omega
  rw [size]
  cases ea : input t <;> cases eb : last t <;> rw [ea] at O <;> rw [eb] at C <;>
    simp at * <;> omega

def effect (x a b : Bool) := (x ^^ a ^^ b, a, a ^^ b)
theorem undo (q x a b : Bool) :
    (q ^^ a ^^ a, (effect x a b).1 ^^ a ^^ b, (a ^^ b) ^^ (a ^^ b)) = (q,x,false) := by
  cases q <;> cases x <;> cases a <;> cases b <;> decide

theorem correction (q x : Bool) (l r : Tree) :
    let a := parity (log l)
    let b := parity (log r)
    (q ^^ input l ^^ a, out (fork x l r) ^^ a ^^ b,
      (input l ^^ input r) ^^ (a ^^ b)) = (q,x,false) := by
  simp only [tree_parity, out]
  exact undo q x (input l) (input r)

#print axioms bits_add
#print axioms parity_add
#print axioms cancel_three
#print axioms tree_parity
#print axioms size
#print axioms count
#print axioms odd
#print axioms timing
#print axioms undo
#print axioms correction

def short (r : Bool) : Tree := fork r (leaf false) (leaf r)
def long (r : Bool) : Tree := fork (!r) (short false) (leaf r)
def witness (s r : Bool) := if s = r then short r else long r

theorem classes (s r : Bool) :
    let t := witness s r
    lawful t ∧ command t = true ∧ parity (log t) = s ∧ last t = r ∧
    (log t).length = (if s = r then 3 else 5) := by
  cases s <;> cases r <;> simp [witness, short, long, lawful, last, command, out, input, log, parity]

theorem correction_unique (a b c d : Bool) :
    (a, a ^^ b) = (c, c ^^ d) ↔ (a,b) = (c,d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

#print axioms classes
#print axioms correction_unique
end Distinctions.C19
