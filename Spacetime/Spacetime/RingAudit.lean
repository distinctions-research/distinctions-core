module

public import Std

@[expose] public section

namespace RingAudit
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
abbrev I := Fin 5
abbrev C := Fin 6
abbrev D := Fin 3
def old (s : Bool) (i : I) : I :=
  if s && i == 2 then 0 else if s && i == 4 then 3 else i+1
def swap (c : C) (i : I) : I :=
  if c == 5 then i else
  let k : I := ⟨c.val % 5, Nat.mod_lt _ (by decide)⟩
  if i == k+1 then k+4 else if i == k+4 then k+1 else i

def edge (c : C) (z : Bool) (i j : I) : Bool :=
  let a := swap c i
  let b := swap c j
  (i != j) && ((a+2 == b || b+2 == a) ^^ (z ^^ (c != 5)))

def step (c : C) (s : Bool) : C :=
  if s then ([1,2,4,0,5,3] : List C)[c.val]!
  else ([4,0,1,2,3,5] : List C)[c.val]!

def digit (c : C) (z : Bool) (i : I) : D :=
  let f := fun j => edge c z i (i+j)
  if f 1 == f 2 then 0 else if f 1 == f 3 then 1 else 2
def recode (i : I) (d : D) : D :=
  if i == 0 || i == 3 then 0-d else if i == 4 then 1-d else 2-d
def read (b e : D) : C :=
  if b == 2 then (if e == 2 then 5 else 1) else
  if b == 1 then (if e == 0 then 2 else 0) else (if e == 2 then 4 else 3)
def advise (c : C) (z : Bool) : Bool :=
  if c == 5 then z else if z then c == 4 else c == 0 || c == 2
def settle : Nat → C → Bool → Bool
  | 0, c,z => c == 5 && !z
  | n+1, c,z =>
      let s := advise c z
      settle n (step c s) (z ^^ s)
def possible : Nat → C → Bool → Bool
  | 0, c,z => c == 5 && !z
  | n+1, c,z => possible n (step c false) z || possible n (step c true) (!z)

theorem geometry : ∀ (c : C) (z s : Bool) (i j : I),
    edge (step c s) (z ^^ s) i j = edge c z (old s i) (old s j) := by decide +kernel
theorem rows : ∀ (c : C) (z s : Bool) (i : I),
    digit (step c s) (z ^^ s) i =
    (if s then recode (old s i) (digit c z (old s i)) else digit c z (old s i)) := by
  decide +kernel
theorem exposure : ∀ (c : C) (z : Bool),
    read (digit c z 1) (digit c z 4) = c := by decide +kernel
theorem repair : ∀ (c : C) (z : Bool), settle 5 c z = true := by decide +kernel
theorem sharp : possible 4 (step 5 true) true = false := by decide +kernel
end RingAudit
#print axioms RingAudit.geometry
#print axioms RingAudit.rows
#print axioms RingAudit.exposure
#print axioms RingAudit.repair
#print axioms RingAudit.sharp
