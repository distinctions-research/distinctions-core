module

public import Std

@[expose] public section

/-!
Selected checks for hot/Hot.md. The quantum operator statements, occupation
law, limits and entropy bounds are written arguments.
-/
namespace ReturnHome23.Hot

abbrev Grade := Fin 5

def outA (a b : Grade) := 2*a+b
def outB (a b : Grade) := 2*a+3*b

theorem inverseA : ∀ a b : Grade, outA (outA a b) (outB a b) = a := by decide
theorem inverseB : ∀ a b : Grade, outB (outA a b) (outB a b) = b := by decide

theorem freshA : ∀ a b c : Grade, outA a b = outA a c → b=c := by decide
theorem freshB : ∀ a b c : Grade, outB a b = outB c b → a=c := by decide

theorem birthA : ∀ a b : Grade, a≠0 → outA a b=0 → b≠0 ∧ outB a b≠0 := by decide
theorem birthB : ∀ a b : Grade, b≠0 → outB a b=0 → a≠0 ∧ outA a b≠0 := by decide

def grades : List Grade := [0,1,2,3,4]
def pairs := grades.flatMap (fun a => grades.map (fun b => (a,b)))
def fresh := pairs.filter fun p => p.1 != 0 && p.2 != 0
def triples := fresh.filter fun p => outA p.1 p.2 == 0 || outB p.1 p.2 == 0

theorem births : pairs.length=25 ∧ fresh.length=16 ∧ triples.length=8 := by decide

def encode (x y z : Bool) := (x ^^ y ^^ z, x ^^ y, x ^^ z)
def decode (w : Bool × Bool × Bool) :=
  (w.1 ^^ w.2.1 ^^ w.2.2, w.1 ^^ w.2.2, w.1 ^^ w.2.1)

theorem codeInverse : ∀ x y z, decode (encode x y z)=(x,y,z) := by decide

theorem codeFlip : ∀ x y z, encode (!x) y z =
    (!(encode x y z).1, !(encode x y z).2.1, !(encode x y z).2.2) := by decide

theorem codeParity : ∀ x y z,
    (encode x y z).1 ^^ (encode x y z).2.1 ^^ (encode x y z).2.2 = x := by decide

theorem successive : outA 1 3 = 0 ∧ outA (outA 1 3) 2 = 2 := by decide

#print axioms inverseA
#print axioms inverseB
#print axioms freshA
#print axioms freshB
#print axioms birthA
#print axioms birthB
#print axioms births
#print axioms codeInverse
#print axioms codeFlip
#print axioms codeParity
#print axioms successive

end ReturnHome23.Hot
