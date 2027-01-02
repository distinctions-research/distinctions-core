module

public import Std

@[expose] public section

/-! ReturnHome XVIII. Scalar algebra for the binary comparison rigidity proof.
The qubit mechanics, interchange of physical carriers and passage to the
commuting hidden eigenbasis are hypotheses upstream of this certificate. -/
namespace ReturnHome18.Qubits
open Lean.Grind
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1000000

variable {K : Type} [CommRing K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- Probability of missing a target bit when p is the probability of output 1. -/
def miss (x : Bool) (p : K) := if x then 1-p else p

/-- The four entries are f(00), f(01), f(10), f(11) in that order.
Both arguments matter. -/
def essential (a b c d : Bool) : Prop :=
  (a ≠ c ∨ b ≠ d) ∧ (a ≠ b ∨ c ≠ d)

def parity (a b c d : Bool) : Prop :=
  (a = false ∧ b = true ∧ c = true ∧ d = false) ∨
  (a = true ∧ b = false ∧ c = false ∧ d = true)

/-- Tracial balance plus fewer than one expected mistake across four
equiprobable rows forces parity up to complementation. -/
theorem tracial (a b c d : Bool) (p q r s : K)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hr : 0 ≤ r ∧ r ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1)
    (fair : p+q+r+s = 2) (genuine : essential a b c d)
    (good : miss a p + miss b q + miss c r + miss d s < 1) :
    parity a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [miss, essential, parity] at good genuine ⊢ <;> grind

/-- Outputting the first bit approximates AND with exactly one error. -/
theorem threshold :
    essential false false false true ∧ ¬parity false false false true ∧
    (0:K)+0+1+1 = 2 ∧
    miss false (0:K)+miss false 0+miss false 1+miss true 1 = 1 := by
  simp [essential, parity, miss]
  grind

/-- A row with the wrong hidden sign has the complementary parity target
compared with the other row in its pair. -/
def mixed (h p q : K) := (1-h)*p + h*(1-q)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pair (h p q : K) :
    mixed h p q + mixed h q p = (1-2*h)*(p+q)+2*h := by
  unfold mixed
  grind

/-- p,q,r,s are per-row errors for pure hidden labels. h is the hidden
write error, d the pure mean error and e the actual mean error. -/
theorem compose (h p q r s d e : K)
    (pureMean : 4*d = p+q+r+s)
    (actualMean : 4*e = mixed h p q + mixed h q p + mixed h r s + mixed h s r) :
    e = h+d-2*h*d := by
  have first := pair h p q
  have second := pair h r s
  have m : 4*e = (1-2*h)*(p+q+r+s) + 4*h := by grind
  rw [← pureMean] at m
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem factors (h d e : K) (form : e=h+d-2*h*d) :
    (1-2*h)*(1-2*d)=1-2*e := by grind

theorem bothSmall (h d e : K) (form : e=h+d-2*h*d)
    (ordered : 2*h ≤ 1) (beatsChance : 2*e < 1) :
    2*h < 1 ∧ 2*d < 1 := by
  have m := factors h d e form
  have hd : 2*d < 1 := by
    by_cases ok : 2*d < 1
    · exact ok
    have := mul_nonneg (show 0 ≤ 1-2*h by grind) (show 0 ≤ 2*d-1 by grind)
    grind
  by_cases ok : 2*h < 1
  · exact ⟨ok,hd⟩
  have eq : 1-2*h = 0 := by grind
  rw [eq] at m
  grind

theorem sqNonneg (x : K) : 0 ≤ x^2 := by
  by_cases nx : 0 ≤ x
  · have := mul_nonneg nx nx
    grind
  have := mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
  grind

theorem rootBound (h d e z : K) (form : e=h+d-2*h*d)
    (ordered : 2*h ≤ 1) (beatsChance : 2*e < 1)
    (root : z^2=1-2*e) :
    h+d ≤ 1-z := by
  obtain ⟨sh,sd⟩ := bothSmall h d e form ordered beatsChance
  have gap : (1-h-d)^2-z^2=(h-d)^2 := by grind
  have lower := sqNonneg (h-d)
  by_cases ok : h+d ≤ 1-z
  · exact ok
  have := mul_pos (show 0 < z-(1-h-d) by grind) (show 0 < z+(1-h-d) by grind)
  grind

/-- x is the absolute overlap with the correct joint column. h and d
are the two errors. The witness lists masses on the other three outputs. -/
def Column (x h d : K) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧
  ∃ a b c : K, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
     x^2+a+b+c=1 ∧ h=a+c ∧ d=b+c

theorem columnBound (x h d : K) (data : Column x h d) :
    2*(1-x) ≤ 2*(h+d) := by
  obtain ⟨lo,hi,a,b,c,_,_,_,_,_,_⟩ := data
  have := mul_nonneg lo (show 0 ≤ 1-x by grind)
  grind

/-- dist is normalized squared Frobenius distance after column phase
alignment. z can in particular be the nonnegative root of 1-2e. -/
theorem rigidity (a b c f i j k l p q r s h d e z dist : K)
    (col₀ : Column a i p) (col₁ : Column b j q)
    (col₂ : Column c k r) (col₃ : Column f l s)
    (hiddenMean : 4*h=i+j+k+l)
    (pureMean : 4*d=p+q+r+s)
    (actualMean : 4*e = mixed h p q + mixed h q p + mixed h r s + mixed h s r)
    (ordered : 2*h ≤ 1) (beatsChance : 2*e < 1)
    (root : z^2=1-2*e) (distance : 4*dist=2*(4-a-b-c-f)) :
    dist ≤ 2*(1-z) := by
  have form := compose h p q r s d e pureMean actualMean
  have bound := rootBound h d e z form ordered beatsChance root
  have b₀ := columnBound a i p col₀
  have b₁ := columnBound b j q col₁
  have b₂ := columnBound c k r col₂
  have b₃ := columnBound f l s col₃
  grind

theorem perfect (h d : K) (form : 0=h+d-2*h*d)
    (lo : 0 ≤ h) (hi : 2*h ≤ 1) (ld : 0 ≤ d) :
    h=0 ∧ d=0 := by
  have := rootBound h d 0 1 form hi (by grind) (by grind)
  grind

/-- Real-coordinate four-sign square identity for the hidden qubit. -/
def energy (x y z : K) :=
  (x+y+z)^2+(x-y-z)^2+(-x+y-z)^2+(-x-y+z)^2

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem fourSigns (x y z : K) : energy x y z = 4*(x^2+y^2+z^2) := by
  unfold energy
  grind

/-- The three coordinates of the four signed Bloch vectors have total
squared length at most four. Nonzero write implies strict contraction. -/
theorem contract (x y z a b c p q r : K)
    (budget : energy x a p + energy y b q + energy z c r ≤ 4)
    (write : 0 < x^2+y^2+z^2) :
    x^2+y^2+z^2+(a^2+b^2+c^2) ≤ 1 ∧ a^2+b^2+c^2 < 1 := by
  rw [fourSigns, fourSigns, fourSigns] at budget
  have sp := sqNonneg p
  have sq := sqNonneg q
  have sr := sqNonneg r
  grind

#print axioms tracial
#print axioms threshold
#print axioms pair
#print axioms compose
#print axioms factors
#print axioms bothSmall
#print axioms sqNonneg
#print axioms rootBound
#print axioms columnBound
#print axioms rigidity
#print axioms perfect
#print axioms fourSigns
#print axioms contract
end ReturnHome18.Qubits
