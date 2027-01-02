module

public import Std

@[expose] public section

/-!
# ReturnHome XII. Positive comparison tests on a parallel bundle

An encounter changes its target by a ternary reflection.
First derive the certificate with elementary identities for this operation.
Then prove that the certified property is actual independence of differences
over the three-element field, in an arbitrary set of coordinates.
-/
namespace ReturnHome.Birth

set_option maxHeartbeats 2000000

/-- The Steiner identities used in the proof. -/
structure Reflection (A : Type) where
  via : A → A → A
  sym : ∀ x y, via x y = via y x
  self : ∀ x, via x x = x
  undo : ∀ x y, via (via x y) y = x

namespace Reflection
variable {A : Type} (r : Reflection A)

theorem inject (x y z : A) : r.via x y = r.via x z ↔ y = z := by
  rw [r.sym x y, r.sym x z]
  constructor
  · intro h
    simpa only [r.undo] using congrArg (fun a => r.via a x) h
  · rintro rfl
    rfl

theorem active (x y : A) : r.via x y ≠ x ↔ x ≠ y := by
  unfold Ne
  rw [← r.inject x x y, r.self]
  exact ne_comm

theorem returned (x y z : A) : r.via (r.via x y) z = y ↔ x = z := by
  have p : r.via (r.via x y) x = y := by rw [r.sym x y, r.undo]
  rw [← r.inject (r.via x y) x z,p,eq_comm]

/-- A genuine change of one of the two participants in the stated direction. -/
def paired (d : Bool) (x y : A) : A × A :=
  if d then (r.via x y,y) else (x,r.via y x)

theorem paired_iff (d : Bool) (x y : A) :
    r.paired d x y ≠ (x,y) ↔ x ≠ y := by
  cases d
  · simp [paired,r.active,ne_comm]
  · simp [paired,r.active]

/-- All four contacts change the participants. The outside directions are free.
The second changes participant 1 via 3. The third changes participant 1 via 2. -/
def four (d e : Bool) (x y z : A) : Prop :=
  let (p,q) := r.paired d x y
  (p,q) ≠ (x,y) ∧
  r.via p z ≠ p ∧
  r.via (r.via p z) q ≠ r.via p z ∧
  r.paired e q z ≠ (q,z)

/-- A triangle that does not fit on a single three-point line. -/
def offLine (x y z : A) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ r.via x y ≠ z

theorem four_iff (d e : Bool) (x y z : A) :
    r.four d e x y z ↔ r.offLine x y z := by
  unfold four offLine
  dsimp only
  rw [r.paired_iff, r.active, r.active, r.paired_iff]
  cases d
  · simp only [paired, Bool.false_eq_true, ↓reduceIte,r.sym y x,Ne,r.inject]
    grind
  · simp only [paired, ↓reduceIte,Ne,r.returned]
    grind

end Reflection

abbrev F := Fin 3
def turn (x y : F) : F := 2 * (x + y)

def scalar : Reflection F where
  via := turn
  sym := by decide
  self := by decide
  undo := by decide

/-- Offsets need no distinguished basis or dimension in the theorem. -/
def vector (I : Type) : Reflection (I → F) where
  via x y i := turn (x i) (y i)
  sym x y := funext (fun i => scalar.sym (x i) (y i))
  self x := funext (fun i => scalar.self (x i))
  undo x y := funext (fun i => scalar.undo (x i) (y i))


/-- A linear relation between y−x and z−x in one coordinate. -/
def total (a b x y z : F) : F := a * (y - x) + b * (z - x)

/-- The eight nonzero coefficient pairs have four distinct kernels. -/
theorem kernels : ∀ a b : F, (a = 0 ∧ b = 0) ∨
    (∀ x y z, total a b x y z = 0 ↔ x = y) ∨
    (∀ x y z, total a b x y z = 0 ↔ x = z) ∨
    (∀ x y z, total a b x y z = 0 ↔ y = z) ∨
    (∀ x y z, total a b x y z = 0 ↔ turn x y = z) := by decide

theorem kernel₁ : ∀ x y z, total 1 0 x y z = 0 ↔ x = y := by decide
theorem kernel₂ : ∀ x y z, total 0 1 x y z = 0 ↔ x = z := by decide
theorem kernel₃ : ∀ x y z, total 1 2 x y z = 0 ↔ y = z := by decide
theorem kernel₄ : ∀ x y z, total 1 1 x y z = 0 ↔ turn x y = z := by decide

variable {I : Type}

def rankTwo (x y z : I → F) : Prop :=
  ∀ a b : F, (∀ i, total a b (x i) (y i) (z i) = 0) → a = 0 ∧ b = 0

theorem rankTwo_iff (x y z : I → F) :
    rankTwo x y z ↔ (vector I).offLine x y z := by
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro eq
      have hx := h 1 0 (fun i => (kernel₁ _ _ _).mpr (congrFun eq i))
      exact (by decide : (1:F) ≠ 0) hx.1
    · intro eq
      have hx := h 0 1 (fun i => (kernel₂ _ _ _).mpr (congrFun eq i))
      exact (by decide : (1:F) ≠ 0) hx.2
    · intro eq
      have hx := h 1 2 (fun i => (kernel₃ _ _ _).mpr (congrFun eq i))
      exact (by decide : (1:F) ≠ 0) hx.1
    · intro eq
      have hx := h 1 1 (fun i => (kernel₄ _ _ _).mpr (congrFun eq i))
      exact (by decide : (1:F) ≠ 0) hx.1
  · rintro ⟨h₁,h₂,h₃,h₄⟩ a b eq
    rcases kernels a b with h|h|h|h|h
    · exact h
    · exact False.elim (h₁ (funext fun i => (h _ _ _).mp (eq i)))
    · exact False.elim (h₂ (funext fun i => (h _ _ _).mp (eq i)))
    · exact False.elim (h₃ (funext fun i => (h _ _ _).mp (eq i)))
    · exact False.elim (h₄ (funext fun i => (h _ _ _).mp (eq i)))

theorem four_iff_rankTwo (d e : Bool) (x y z : I → F) :
    (vector I).four d e x y z ↔ rankTwo x y z :=
  ((vector I).four_iff d e x y z).trans (rankTwo_iff x y z).symm

#print axioms four_iff_rankTwo

/-! The lower bound. Each directed word of length three admits a dependent input. -/

abbrev Triple (A : Type) := A × A × A

/-- All six possible directed changes on three carriers. -/
def applyOne {A : Type} (r : Reflection A) (i : Fin 6) (s : Triple A) : Triple A :=
  let (x,y,z) := s
  match i with
  | 0 => (r.via x y,y,z)
  | 1 => (x,r.via y x,z)
  | 2 => (r.via x z,y,z)
  | 3 => (x,y,r.via z x)
  | 4 => (x,r.via y z,z)
  | 5 => (x,y,r.via z y)

/-- Three productive contacts, with each update feeding the next. -/
abbrev three {A : Type} (r : Reflection A) (i j k : Fin 6) (s : Triple A) : Prop :=
  let u := applyOne r i s
  let v := applyOne r j u
  u ≠ s ∧ v ≠ u ∧ applyOne r k v ≠ v

instance (i j k : Fin 6) (s : Triple F) : Decidable (three scalar i j k s) := by
  dsimp only [three]
  infer_instance

theorem small_words : ∀ i j k : Fin 6,
    three scalar i j k (0,1,2) ∨ three scalar i j k (0,0,1) ∨
    three scalar i j k (0,1,0) ∨ three scalar i j k (1,0,0) := by
  decide

def constantTriple (I : Type) (s : Triple F) : Triple (I → F) :=
  (fun _ => s.1,fun _ => s.2.1, fun _ => s.2.2)

theorem lift_step (I : Type) (i : Fin 6) (s : Triple F) :
    applyOne (vector I) i (constantTriple I s) =
    constantTriple I (applyOne scalar i s) := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl

theorem inject_triple [Nonempty I] : Function.Injective (constantTriple I) := by
  intro s t h
  obtain ⟨i⟩ := ‹Nonempty I›
  exact congrArg (fun v : Triple (I → F) => (v.1 i,v.2.1 i,v.2.2 i)) h

theorem constant_dependent (I : Type) (x y z : F) :
    ¬ rankTwo (fun _ : I => x) (fun _ => y) (fun _ => z) := by
  rw [rankTwo_iff]
  intro h
  have all : ∀ x y z : F, x = y ∨ x = z ∨ y = z ∨ turn x y = z := by decide
  rcases all x y z with h'|h'|h'|h'
  · exact h.1 (funext fun _ => h')
  · exact h.2.1 (funext fun _ => h')
  · exact h.2.2.1 (funext fun _ => h')
  · exact h.2.2.2 (funext fun _ => h')

theorem short_witness (I : Type) [Nonempty I] (i j k : Fin 6) :
    ∃ x y z : I → F, ¬ rankTwo x y z ∧ three (vector I) i j k (x,y,z) := by
  obtain ⟨s,h⟩ : ∃ s : Triple F, three scalar i j k s := by
    rcases small_words i j k with h|h|h|h
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
  refine ⟨_,_,_,constant_dependent I s.1 s.2.1 s.2.2,?_⟩
  change three (vector I) i j k (constantTriple I s)
  dsimp only [three]
  rw [lift_step,lift_step,lift_step]
  exact ⟨mt (fun e => inject_triple e) h.1, mt (fun e => inject_triple e) h.2.1, mt (fun e => inject_triple e) h.2.2⟩

#print axioms short_witness

/-! Recoil on a parallel pair and interference of the three possible matchings. -/

def shift (x u : I → F) (i : I) : F := x i + u i
def minus (u : I → F) (i : I) : F := 2 * u i

/-- One summand of the recoil operator, with a fixed increment. -/
def kick (u : I → F) (s : (I → F) × (I → F)) : (I → F) × (I → F) :=
  (shift s.1 u, shift s.2 (minus u))

theorem minus_twice (u : I → F) : minus (minus u) = u := by
  have p : ∀ x : F, 2 * (2*x) = x := by decide
  exact funext fun i => p (u i)

theorem undo_kick (u : I → F) (s : (I → F) × (I → F)) :
    kick (minus u) (kick u s) = s := by
  have ab : ∀ x y : F, (x + y) + 2*y = x := by decide
  have ba : ∀ x y : F, (x + 2*y) + 2*(2*y) = x := by decide
  exact Prod.ext (funext fun i => ab (s.1 i) (u i)) (funext fun i => ba (s.2 i) (u i))

theorem stable_sum (u : I → F) (s : (I → F) × (I → F)) :
    shift (kick u s).1 (kick u s).2 = shift s.1 s.2 := by
  have p : ∀ x y v : F, (x+v)+(y+2*v) = x+y := by decide
  exact funext fun i => p (s.1 i) (s.2 i) (u i)

/-- A recoil increment is zero exactly when the two identical operations remain equal. -/
theorem kicked_equal (x u : I → F) :
    (kick u (x,x)).1 = (kick u (x,x)).2 ↔ u = (fun _ => 0) := by
  have p : ∀ a v : F, a+v = a+2*v ↔ v = 0 := by decide
  constructor
  · intro h
    exact funext fun i => (p (x i) (u i)).mp (congrFun h i)
  · intro h
    exact funext fun i => (p (x i) (u i)).mpr (congrFun h i)

theorem translated_rank (x u v : I → F) :
    rankTwo x (shift x u) (shift x v) ↔
    u ≠ (fun _ => 0) ∧ v ≠ (fun _ => 0) ∧ u ≠ v ∧ minus u ≠ v := by
  have a : ∀ x u : F, x = x + u ↔ u = 0 := by decide
  have b : ∀ x u v : F, x + u = x + v ↔ u = v := by decide
  have c : ∀ x u v : F, turn x (x + u) = x + v ↔ 2 * u = v := by decide
  have p (w : I → F) : x = shift x w ↔ w = (fun _ => 0) := by
    simp only [funext_iff,shift,a]
  have q : shift x u = shift x v ↔ u = v := by
    simp only [funext_iff,shift,b]
  have s : (vector I).via x (shift x u) = shift x v ↔ minus u = v := by
    simp only [funext_iff,shift,minus,vector,c]
  rw [rankTwo_iff]
  simp only [Reflection.offLine,Ne,p,q,s]

/-- A candidate pairing is compatible with opposite recoil if each pair sums to twice x. -/
def balances (x a b : I → F) := shift a b = shift x x

def compatible (x a b c d : I → F) := balances x a b ∧ balances x c d

theorem three_matchings (x u v : I → F) :
    let a := shift x u
    let b := shift x (minus u)
    let c := shift x v
    let d := shift x (minus v)
    compatible x a b c d ∧
    (compatible x a c b d ↔ minus u = v) ∧
    (compatible x a d b c ↔ u = v) := by
  have z : ∀ x u : F, (x+u)+(x+2*u) = x+x := by decide
  have a : ∀ x u v : F, (x+u)+(x+v) = x+x ↔ 2*u = v := by decide
  have b : ∀ x u v : F, (x+2*u)+(x+2*v) = x+x ↔ 2*u = v := by decide
  have c : ∀ x u v : F, (x+u)+(x+2*v) = x+x ↔ u = v := by decide
  have d : ∀ x u v : F, (x+2*u)+(x+v) = x+x ↔ u = v := by decide
  dsimp only
  have p (w : I → F) : balances x (shift x w) (shift x (minus w)) :=
    funext fun i => z (x i) (w i)
  refine ⟨⟨p u,p v⟩,?_,?_⟩
  · unfold compatible balances
    rw [funext_iff,funext_iff,funext_iff]
    simp only [shift,minus,b,a,and_self]
  · unfold compatible balances
    rw [funext_iff,funext_iff,funext_iff]
    simp only [shift,minus,d,c,and_self]

#print axioms undo_kick
#print axioms stable_sum
#print axioms kicked_equal
#print axioms translated_rank
#print axioms three_matchings

theorem nonzero_direction (u : I → F) (h : u ≠ fun _ => 0) : minus u ≠ u := by
  have c : ∀ x : F, 2*x = x → x = 0 := by decide
  intro e
  exact h (funext fun i => c (u i) (congrFun e i))

section Multiplicity
variable [DecidableEq (I → F)]

def balancedBit (x a b c d : I → F) : Nat :=
  if shift a b = shift x x ∧ shift c d = shift x x then 1 else 0

def matchingCount (x u v : I → F) : Nat :=
  let a := shift x u
  let b := shift x (minus u)
  let c := shift x v
  let d := shift x (minus v)
  balancedBit x a b c d + balancedBit x a c b d + balancedBit x a d b c

def independent (u v : I → F) : Bool := decide (u ≠ v ∧ minus u ≠ v)

theorem interpretation (x u v : I → F) (hu : u ≠ fun _ => 0) (hv : v ≠ fun _ => 0) :
    independent u v = true ↔ rankTwo x (shift x u) (shift x v) := by
  simp only [translated_rank,independent,decide_eq_true_eq]
  exact ⟨fun h => ⟨hu,hv,h⟩, fun h => h.2.2⟩

/-- The number of compatible unordered matchings, not counting order of contacts. -/
theorem number_matchings (x u v : I → F) (hu : u ≠ fun _ => 0) :
    matchingCount x u v = if independent u v then 1 else 2 := by
  obtain ⟨p,q,s⟩ := three_matchings x u v
  unfold compatible balances at p q s
  simp only [matchingCount,balancedBit,ite_eq_left p,q,s,independent,decide_eq_true_eq]
  have t := nonzero_direction u hu
  split <;> split <;> split <;> grind

end Multiplicity

namespace Plane
abbrev V := Bool → F
def zero : V := fun _ => 0

instance : DecidableEq V :=
  fun x y =>
    if h : x false = y false ∧ x true = y true then
      isTrue (funext fun b => by cases b; exact h.1; exact h.2)
    else isFalse fun e => h ⟨congrFun e false, congrFun e true⟩

def point (a b : F) : V := fun i => if i then b else a

def increments : List V :=
  ((List.finRange 3).flatMap fun a => (List.finRange 3).map fun b => point a b).filter
    fun v => decide (v ≠ zero)

theorem represents (x : V) : x ∈ increments ↔ x ≠ zero := by
  have p : ∀ a b : F, point a b ∈ increments ↔ point a b ≠ zero := by decide
  have h : point (x false) (x true) = x := by
    funext i
    cases i <;> rfl
  simpa only [h] using p (x false) (x true)

theorem once : increments.Nodup ∧ increments.length = 8 := by decide

def assignments := increments.flatMap fun u => increments.map fun v => (u,v)

/-- For each of the three matchings and each pair of increments, count either
one ordered assignment or its compatible-matching multiplicity. With the latter
choice, an endpoint with multiplicity m receives m additions of m. -/
def weight (coherent rank : Bool) : Nat :=
  3 * (assignments.map fun uv =>
    if independent uv.1 uv.2 = rank then
      if coherent then matchingCount zero uv.1 uv.2
      else 1
    else 0).sum

theorem table :
    weight false false = 48 ∧ weight false true = 144 ∧
    weight true false = 96 ∧ weight true true = 144 := by decide

theorem ratios :
    4 * weight false true = 3 * (weight false true + weight false false) ∧
    5 * weight true true = 3 * (weight true true + weight true false) := by
  obtain ⟨a,b,c,d⟩ := table
  rw [a,b,c,d]
  decide

#print axioms number_matchings
#print axioms interpretation
#print axioms represents
#print axioms once
#print axioms table
#print axioms ratios
end Plane
end ReturnHome.Birth
