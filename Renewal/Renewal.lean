module

public import Std

@[expose] public section

/- Finite and counting reductions. Hilbert space rank, trace estimates,
   and the optimization over coherent instruments are in the paper. -/
namespace Junction
theorem minimum (m r k : Nat) (size : m = 2*r+k) (h : 0 < k) (b : k < r) :
    m ≥ 5 ∧ (m=5 → r=2 ∧ k=1) := by omega

inductive State where | o0 | o1 | f0 | f1 | delayed
 deriving DecidableEq, Repr
open State
def hit (a : State) (s : Bool) : State :=
 match a,s with
 | o0, _ => f0
 | o1, _ => f1
 | f0, false | f1,true => delayed
 | f0,true => o0
 | f1,false => o1
 | delayed,false => o0
 | delayed,true => o1
def rev : State → State
 | o0 => f0
 | o1 => f1
 | f0 => o0
 | f1 => o1
 | delayed => delayed
def pass : State → Nat
 | o0 | o1 => 1
 | _ => 0
def budget : State → Nat
 | f0 | f1 => 2
 | delayed => 1
 | _ => 0
def occupied : State → Nat
 | o0 | o1 => 0
 | _ => 1

theorem reverse (a : State) (s : Bool) : rev (hit (rev (hit a s)) s) = a := by
  cases a <;> cases s <;> rfl
theorem wears (a : State) (s : Bool) : pass a + pass (hit a s) ≤ 1 := by
  cases a <;> cases s <;> decide
theorem restores (a : State) (s t : Bool) :
    1 ≤ pass a + pass (hit a s) + pass (hit (hit a s) t) := by
  cases a <;> cases s <;> cases t <;> decide
theorem potentials (a : State) (s : Bool) :
    budget (hit a s) + 1 ≤ budget a + 3 * pass a ∧
    occupied a + 2 * pass a ≤ occupied (hit a s) + 1 := by
  cases a <;> cases s <;> decide

def services : State → List Bool → Nat
 | _,[] => 0
 | a,s::ss => pass a + services (hit a s) ss
theorem accumulated (xs : List Bool) (a : State) :
    xs.length ≤ 3 * services a xs + budget a ∧
    2 * services a xs + occupied a ≤ xs.length + 1 := by
  induction xs generalizing a with
  | nil => cases a <;> decide
  | cons s ss ih =>
    have h := ih (hit a s)
    have p := potentials a s
    simp only [services,List.length_cons]
    omega
theorem every_word (xs : List Bool) (a : State) :
    xs.length ≤ 3 * services a xs + 2 ∧ 2 * services a xs ≤ xs.length + 1 := by
  have h := accumulated xs a
  have b : budget a ≤ 2 := by cases a <;> decide
  omega
theorem six_shorts : 3^6+1=730 ∧ (3^6+1)*4096=365*(2*4^6) := by decide
theorem strength : 3*33>80 ∧ 3*29>80 ∧ 3*7>20 := by decide
-- (1+1/sqrt 2)*sqrt 5 / 40 > 4/45 by 1/sqrt 2 > 2/3 and sqrt 5 > 11/5.
theorem threshold : 2*2^2<3^2 ∧ 11^2<5*5^2 ∧ (3+2)*11*45 > 4*3*5*40 := by decide

end Junction


/-! Finite role-switching orbit. No probabilistic or operator formalization. -/
namespace TwoJobs
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
structure Cell where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq
def collide (x : Cell) : Cell :=
  if x.a = x.b then ⟨x.d,x.c,x.a,x.b⟩ else ⟨x.c,x.d,x.a,x.b⟩
def rev (x : Cell) : Cell :=
  if x.a = x.b then ⟨x.b,x.a,x.c,x.d⟩ else ⟨x.b,x.a,x.d,x.c⟩
theorem rev_involutive (x : Cell) : rev (rev x) = x := by
  cases x with
  | mk a b c d =>
    by_cases e : a = b
    · simp [rev,e]
    · simp [rev,e,Ne.symm e]
def row (t i : Nat) : Cell :=
  if i = 0 then
    if t=0 ∨ t=3 then ⟨0,0,0,1⟩ else ⟨1,1,2,0⟩
  else if i=1 then
    if t<2 then ⟨1,0,0,1⟩ else ⟨0,1,1,0⟩
  else if i=2 then
    if t=0 ∨ t=3 then ⟨1,1,0,2⟩ else ⟨0,0,1,0⟩
  else if t<2 then ⟨2,0,1,0⟩ else ⟨0,2,0,1⟩
def assemble (l r : Cell) : Cell := ⟨l.a,r.b,l.c,r.d⟩
def step (x : Nat → Cell) (i : Nat) : Cell :=
  assemble (collide (x ((i+3)%4))) (collide (x ((i+1)%4)))
theorem orbit : ∀ t i : Fin 4, step (row t.val) i.val = row ((t.val+1)%4) i.val := by
  decide +kernel
theorem color_change : ∀ t i : Fin 4, i.val % 2 = 0 →
    (row t.val i.val).a ≠ (row ((t.val+2)%4) i.val).a := by decide +kernel
theorem schedule : ∀ t i : Fin 4,
    (row t.val i.val).a = (row t.val i.val).b ↔ i.val % 2 = 0 := by decide +kernel
def omitted (x : Cell) : Cell := ⟨x.c,x.d,x.a,x.b⟩
def broken (t i : Nat) : Cell :=
  let x := omitted (row t i)
  let z := collide (row t ((i+2)%4))
  assemble (collide (assemble z x)) (collide (assemble x z))
theorem pivotal : ∀ t i : Fin 4, i.val % 2 = 0 →
    (broken t.val i.val).a ≠ (broken t.val i.val).b := by decide +kernel
theorem binary_impossible (l r f h : Fin 2) (b : l ≠ r)
    (left : f ≠ l) (right : h ≠ r) : f = r ∧ h = l := by omega
theorem raw_count : 2*(3-1)^2*(3-2)*3^2 = (72:Nat) ∧ 72*729 = 8*3^8 := by decide
theorem qutrit : 22*4 > 81 ∧ 16*4 < 81 ∧ 2*4 < 9 ∧ (22+2*16)*9=2*81*3 := by decide
theorem spin : 3*4^2+1*3^2=57 ∧ 3*4^2-3*3^2=21 := by decide
end TwoJobs


/- Closed vacancy hopping. Selected finite and arithmetic reductions.
The Hamiltonian, angular sectors and propagation are studied on paper. -/
namespace ClosedVacancy
set_option maxHeartbeats 5000000
abbrev moment (n s k : Nat) := (2*k*s) % n = (k*k) % n

theorem size4 : ∀ s k : Fin 4, moment 4 s k → k.val = 0 ∨ k.val = 2 := by
  decide +kernel
theorem size5 : ∀ s k : Fin 5, moment 5 s k → moment 5 s (2*k.val) → k.val = 0 := by
  decide +kernel
theorem size7 : ∀ s k : Fin 7, moment 7 s k → moment 7 s (3*k.val) → k.val = 0 := by
  decide +kernel
theorem residues5 : ∀ k : Fin 5, k.val^5 % 5 = k.val := by decide +kernel
theorem residues7 : ∀ k : Fin 7, k.val^7 % 7 = k.val := by decide +kernel

-- Four-site doubled roots, checked on residue representatives.
theorem evenRoots : ∀ x : Fin 8, x.val % 2 = 0 →
    x.val^3 % 8 = 0 ∧ x.val^2 % 8 = (2*x.val) % 8 := by decide +kernel
theorem oddRoots : ∀ x : Fin 8, x.val % 2 = 1 →
    x.val^3 % 8 = x.val ∧ x.val^2 % 8 = 1 := by decide +kernel
theorem incompatible (s1 s2 s3 : Nat)
    (even3 : s3 % 8 = 0) (even2 : s2 % 8 = (2*s1) % 8)
    (odd3 : s3 % 8 = s1 % 8) (odd2 : s2 % 8 = 4) : False := by
  omega

-- Half-filling transfer and intervention at a selected date.
theorem good : 3*3 > 8 ∧ 3*15 > 44 := by decide
theorem failed : 3*195 < 776 ∧ 3*19 < 68 := by decide
theorem unknownCut : (16*4+28*4+19 = 195) ∧ 4*(16+80+17+81) = 776 := by decide
theorem randomTime : 4+4+7 = 15 ∧ 2*(2+4+7+9) = 44 := by decide
theorem arrival (m k : Nat) (h : k ≤ m) :
    3 * (3 * (m-k)) > 4*m ↔ 9*k < 5*m := by omega
theorem pellOdd (p q : Nat) (hp : p % 2 = 1) (hq : q % 2 = 1) :
    (2*p+3*q) % 2 = 1 ∧ (p+2*q) % 2 = 1 := by omega

-- 4/9 - 4π/(71+41√3) > 1/3 by π < 22/7, √3 > 17/10.
theorem approxWindow : 71^2+2=3*41^2 ∧ 36*22*10 < 7*(710+41*17) := by decide

end ClosedVacancy


/-! Finite reductions on three spin halves. C = Z - Z⁻¹ is the real
integer matrix before multiplying by i/√3. H = S13 - S23 precedes division
by √3. The complex spectral argument and the representation theory are
outside these finite checks. -/
namespace MovingInstrument
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Word := Bool × Bool × Bool
def cycle (w : Word) : Word := (w.2.1,w.2.2,w.1)
def flip (w : Word) : Word := (w.2.1,w.1,w.2.2)
def rotate (r : Fin 3) (w : Word) : Word :=
  if r = 0 then w else if r = 1 then cycle w else cycle (cycle w)
def move (b : Bool) (r : Fin 3) (w : Word) : Word :=
  rotate r (if b then flip w else w)
abbrev Matrix8 := Word → Word → Int
def el (u v : Word) : Int := if u = v then 1 else 0
def C (u v : Word) : Int := el u (cycle v) - el u (cycle (cycle v))
def H (u v : Word) : Int :=
  el u (v.2.2,v.2.1,v.1) - el u (v.1,v.2.2,v.2.1)
def mm (A B : Matrix8) (u v : Word) : Int :=
  let z := fun w => A u w * B w v
  z (false,false,false) + z (false,false,true) +
  z (false,true,false) + z (false,true,true) +
  z (true,false,false) + z (true,false,true) +
  z (true,true,false) + z (true,true,true)

theorem cubic_chirality : ∀ u v : Word,
    mm (mm C C) C u v = -3 * C u v := by
  intro u v
  rcases u with ⟨x,y,z⟩
  rcases v with ⟨s,t,w⟩
  revert x y z s t w
  decide +kernel

theorem change_of_hand : ∀ (b : Bool) (r : Fin 3) (u v : Word),
    C (move b r u) (move b r v) = (if b then -1 else 1) * C u v := by
  intro b r u v
  revert r b
  rcases u with ⟨x,y,z⟩
  rcases v with ⟨s,t,w⟩
  revert x y z s t w
  decide +kernel

theorem two_site_trace_zero : ∀ x y z w : Bool,
    C (false,x,y) (false,z,w) + C (true,x,y) (true,z,w) = 0 := by
  decide +kernel

theorem pulse_square : ∀ u v : Word,
    mm H H u v = -(mm C C u v) := by
  intro u v
  rcases u with ⟨x,y,z⟩
  rcases v with ⟨s,t,w⟩
  revert x y z s t w
  decide +kernel

theorem exchange_odd_pulse : ∀ u v : Word, H (flip u) (flip v) = -H u v := by
  intro u v
  rcases u with ⟨x,y,z⟩
  rcases v with ⟨s,t,w⟩
  revert x y z s t w
  decide +kernel

def job (b : Bool) (x : Nat × Nat) := if b then x.swap else x
theorem cumulative_recovery (b change : Bool) (x : Nat × Nat) :
    job (b ^^ change) (job change (job b x)) = x := by
  cases x; cases b <;> cases change <;> rfl

end MovingInstrument
