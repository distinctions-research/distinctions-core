module

public import Std

@[expose] public section

namespace Witness
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

abbrev Site := Fin 5
def V : List Site := [0,1,2,3,4]
def E : List (Site × Site) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def flags (f : Site → Site → Bool) : Nat :=
  E.foldl (fun n ij => 2*n + if f ij.1 ij.2 then 1 else 0) 0
def hits (a : Site × Site) : Nat :=
  flags fun i j => i != a.1 && i != a.2 && j != a.1 && j != a.2
def cut (a : Site × Site) : Nat :=
  flags fun i j => (i == a.1 || i == a.2) ^^ (j == a.1 || j == a.2)
def two (n : Nat) : Bool := (n &&& (n-1)) != 0
def left (m a b : Nat) : Nat := m ^^^ (m &&& (a ||| b))

-- Every 2|3 cut has two surviving edges, even before choosing the extra hidden one.
theorem no_split : (E.map cut).all (fun m =>
   (E.map hits).all fun a => (E.map hits).all fun b => two (left m a b)) = true := by
  decide +kernel

-- A seal marks at least two bonds. Only one can be out of sight.
theorem three_seals : (E.map hits).all (fun a => two a) = true := by decide +kernel

def pulse (m : Nat) (i : Site) := m.testBit i.val
def same (m : Nat) (x y : Site) := pulse m x == pulse m y
def merge (m : Nat) (i : Site) :=
  same m (i+3) (i+2) && !same m (i+3) (i+1) && same m (i+1) (i+4)
def split (m : Nat) (i : Site) :=
  !same m (i+3) (i+1) && !same m (i+3) (i+2) && same m (i+2) i
def count (m : Nat) := (V.filter (merge m)).length + (V.filter (split m)).length
def one (i : Site) : Nat := 2^i.val
def together (i : Site) : Nat := one (i+1) + one (i+4)
def mix (m : Nat) (i : Site) := m ^^^ (together i + one (i+3))
def divide (m : Nat) (i : Site) := m ^^^ (one (i+3) + one (i+2) + one i)
def normal (m : Nat) := V.any fun i =>
    m == one i || m == 31 - one i || m == together i || m == 31 - together i

theorem settled : (List.range 32).all (fun m =>
    if m == 0 || m == 31 then count m == 0 else
    (count m == (if normal m then 1 else 2)) &&
    (V.all fun i => (!merge m i || normal (mix m i)) &&
                    (!split m i || normal (divide m i)))) = true := by decide +kernel
theorem phase : V.all (fun i =>
    merge (together i) i && mix (together i) i == one (i+3) &&
    split (one (i+3)) i && divide (one (i+3)) i == together (i+1) &&
    i == i+3+2) = true := by decide +kernel

def covered (i : Site) (s : Bool) (a : Site × Site) : Bool :=
  let body := if s then [i+3,i+2,i] else [i+1,i+4,i+3]
  body.contains a.1 && body.contains a.2

def window (m : Nat) (q : Nat) (a : Site × Site) : Bool :=
  (List.range m).any fun k => covered (Fin.ofNat 5 ((q+k)/2)) ((q+k)%2 == 1) a

theorem fresh : ((List.range 10).all fun q => E.all (window 7 q)) = true ∧
   ((List.range 10).all fun q => E.all (window 6 q)) = false := by decide +kernel
end Witness
#print axioms Witness.no_split
#print axioms Witness.three_seals
#print axioms Witness.settled
#print axioms Witness.phase
#print axioms Witness.fresh
