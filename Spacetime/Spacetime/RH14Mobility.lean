module

public import Std

@[expose] public section

/-!
Partner order, a common ternary convention and the mixing rule are supplied.
No preferred sign is an argument of the finite rule. Joint reflection and
independent reflections are distinguished explicitly.
-/

namespace ReturnHome.Mobility

set_option maxHeartbeats 1000000
abbrev D := Fin 3
abbrev Pair := D × D

def neg (z : Pair) : Pair := (-z.1, -z.2)
def mix (z : Pair) : Pair := (z.1+z.2, z.1-z.2)
def undo (z : Pair) : Pair := neg (mix z)
def reversor (z : Pair) : Pair := (z.1, z.1-z.2)

theorem joint : ∀ z : Pair, mix (neg z) = neg (mix z) := by
  simp only [Prod.forall]
  decide

theorem square : ∀ z : Pair, mix (mix z) = neg z := by
  simp only [Prod.forall]
  decide

theorem fourth : ∀ z : Pair, mix (mix (mix (mix z))) = z := by
  simp only [Prod.forall]
  decide

theorem nonzero_order : ∀ z : Pair, z ≠ (0,0) →
    mix z ≠ z ∧ mix (mix z) ≠ z ∧ mix (mix (mix z)) ≠ z := by
  simp only [Prod.forall]
  decide

theorem inverse : ∀ z : Pair, undo (mix z) = z ∧ mix (undo z) = z := by
  simp only [Prod.forall]
  decide

theorem bijective : Function.Injective mix ∧ Function.Surjective mix :=
  ⟨(show Function.LeftInverse undo mix from fun z => (inverse z).1).injective,
    fun z => ⟨undo z, (inverse z).2⟩⟩

/-- Time reversal here is different from global sign reversal. -/
theorem reverse : ∀ z : Pair, reversor (reversor z) = z ∧
    reversor (mix (reversor z)) = undo z := by
  simp only [Prod.forall]
  decide

/-- A single nonzero seed activates both partners for one event.
Their next meeting under the same isolated rule leaves just one active. -/
theorem activation : ∀ x : D,
    mix (x,0) = (x,x) ∧ mix (0,x) = (x,-x) ∧
    mix (x,x) = (-x,0) ∧ mix (x,-x) = (0,-x) := by decide

theorem fixed_iff_zero : ∀ x : D, x = -x ↔ x = 0 := by decide

/-- A deterministic equivariant assignment at a symmetric input is silent. -/
theorem symmetric_data {A : Type} (mirror : A → A) (f : A → D)
    (eqv : ∀ a, f (mirror a) = -f a) (a : A) (ha : mirror a = a) : f a = 0 := by
  apply (fixed_iff_zero _).mp
  simpa only [ha] using eqv a

/-- The two nonzero masses agree even for a stochastic output kernel. -/
theorem symmetric_weights {A K : Type} (mirror : A → A) (p : A → D → K)
    (eqv : ∀ a x, p (mirror a) x = p a (-x)) (a : A) (ha : mirror a = a) :
    p a 1 = p a 2 := by
  have h := eqv a 1
  rw [ha] at h
  exact h

def flipSecond (z : Pair) : Pair := (z.1,-z.2)

/-- Independent reflection at a blank destination would block transmission. -/
theorem independent_obstruction (f : Pair → Pair)
    (eqv : ∀ z, f (flipSecond z) = flipSecond (f z)) (x : D) :
    (f (x,0)).2 = 0 := by
  apply (fixed_iff_zero _).mp
  have h := congrArg Prod.snd (eqv (x,0))
  rw [show flipSecond (x,0) = (x,0) from (show ∀ a : D, flipSecond (a,0) = (a,0) by decide) x] at h
  exact h

/-- A reversible rule obeying literal exchange of the two registers cannot
produce the same nonzero sign on both from a single input. -/
theorem exchange_obstruction (f : Pair → Pair) (inj : Function.Injective f)
    (eqv : ∀ z, f z.swap = (f z).swap) (x y : D)
    (dup : f (x,0) = (y,y)) : x = 0 := by
  have h : (x,0).swap = (x,0) := inj (by rw [eqv,dup]; rfl)
  exact congrArg Prod.snd h

/-! Payloads are arbitrary basis labels on triples. -/
abbrev Triple (A : Type) := D → A
abbrev Load (A : Type) := Triple A × Triple A
abbrev State (A : Type) := Pair × Load A
variable {A : Type}

def shift (x : D) (p : Triple A) : Triple A := fun j => p (j-x)
def mirror (p : Triple A) : Triple A := fun j => p (-j)
def route (z : Pair) (p : Load A) : Load A := (shift z.1 p.1, shift z.2 p.2)
def reflect (q : State A) : State A := (neg q.1, mirror q.2.1, mirror q.2.2)

theorem reflect_shift (x : D) (p : Triple A) :
    mirror (shift x p) = shift (-x) (mirror p) := by
  funext j
  exact congrArg p ((show ∀ a b : D, -a-b = -(a- -b) by decide) j x)

theorem cancel_route (z : Pair) (p : Load A) : route (neg z) (route z p) = p := by
  have h : ∀ a b : D, a- -b-b = a := by decide
  apply Prod.ext
  · funext j; exact congrArg p.1 (h j z.1)
  · funext j; exact congrArg p.2 (h j z.2)

theorem cancel_route' (z : Pair) (p : Load A) : route z (route (neg z) p) = p := by
  have h : ∀ a b : D, a-b- -b = a := by decide
  apply Prod.ext
  · funext j; exact congrArg p.1 (h j z.1)
  · funext j; exact congrArg p.2 (h j z.2)

def move (q : State A) : State A := (mix q.1, route (mix q.1) q.2)
def retreat (q : State A) : State A := (undo q.1, route (neg q.1) q.2)

theorem inverse_move (q : State A) : retreat (move q) = q ∧ move (retreat q) = q := by
  simp only [move, retreat, (inverse _).1, (inverse _).2, cancel_route, cancel_route', true_and]

theorem bijective_move :
    Function.Injective (@move A) ∧ Function.Surjective (@move A) :=
  ⟨(show Function.LeftInverse retreat (@move A) from fun z => (inverse_move z).1).injective,
    fun z => ⟨retreat z, (inverse_move z).2⟩⟩

theorem joint_move (q : State A) : move (reflect q) = reflect (move q) := by
  simp only [move, reflect, route, joint, reflect_shift]
  rfl

/-- The isolated pair's motion is a change of coordinates over the finite
direction cycle. This makes the zero net displacement after four explicit. -/
def offset (z : Pair) : Pair := ((mix z).1-z.1,(mix z).2-z.2)
def dress (z : Pair) (p : Load A) : State A := (z,route (offset z) p)

theorem dress_onto (q : State A) : ∃ z p, dress z p = q := by
  exact ⟨q.1,route (neg (offset q.1)) q.2, by rw [dress, cancel_route']⟩

theorem offset_identity : ∀ (z : Pair) (j : D),
    j-(mix z).1-(offset z).1 = j-(offset (mix z)).1 ∧
    j-(mix z).2-(offset z).2 = j-(offset (mix z)).2 := by
  simp only [Prod.forall]
  decide

theorem dress_move (z : Pair) (p : Load A) : move (dress z p) = dress (mix z) p := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · funext j; exact congrArg p.1 (offset_identity z j).1
  · funext j; exact congrArg p.2 (offset_identity z j).2

theorem fourth_move (q : State A) : move (move (move (move q))) = q := by
  obtain ⟨z,p,rfl⟩ := dress_onto q
  rw [dress_move,dress_move,dress_move,dress_move,fourth]

def reverseLoad (q : State A) : State A :=
  dress (reversor q.1) (route (neg (offset q.1)) q.2)

theorem reverse_dress (z : Pair) (p : Load A) :
    reverseLoad (dress z p) = dress (reversor z) p := by
  change dress (reversor z) (route (neg (offset z)) (route (offset z) p)) = _
  rw [cancel_route]

theorem reverse_move (q : State A) : reverseLoad (reverseLoad q) = q ∧
    reverseLoad (move (reverseLoad q)) = retreat q := by
  obtain ⟨z,p,rfl⟩ := dress_onto q
  rw [reverse_dress, reverse_dress, (reverse _).1, dress_move,
    reverse_dress, (reverse _).2]
  refine ⟨rfl, bijective_move.1 ?_⟩
  rw [dress_move, (inverse _).2, (inverse_move _).2]

/-! Two Fourier labels also admit a symmetric **phase** gate, a different
operation from mixing them. Its label exponent for either conditional
translation is the same. No roots of unity or dynamics are postulated here. -/
theorem mutual_exponent : ∀ x y : D,
    x*y = y*x ∧ (-x)*(-y) = x*y ∧ (0:D)*y = 0 ∧ (x≠0 → x*x=1) := by decide

theorem mutual_character {K : Type} (χ : D → K) (x y j : D) :
    χ (y*(j-x)) = χ (y*j-x*y) ∧ χ (x*(j-y)) = χ (x*j-x*y) := by
  have h : ∀ a b c : D, b*(c-a) = b*c-a*b ∧ a*(c-b) = a*c-a*b := by decide
  exact ⟨congrArg χ (h x y j).1,congrArg χ (h x y j).2⟩

#print axioms joint
#print axioms square
#print axioms fourth
#print axioms nonzero_order
#print axioms inverse
#print axioms bijective
#print axioms reverse
#print axioms activation
#print axioms fixed_iff_zero
#print axioms symmetric_data
#print axioms symmetric_weights
#print axioms independent_obstruction
#print axioms exchange_obstruction
#print axioms reflect_shift
#print axioms cancel_route
#print axioms cancel_route'
#print axioms inverse_move
#print axioms bijective_move
#print axioms joint_move
#print axioms dress_onto
#print axioms offset_identity
#print axioms dress_move
#print axioms fourth_move
#print axioms reverse_dress
#print axioms reverse_move
#print axioms mutual_exponent
#print axioms mutual_character

end ReturnHome.Mobility
