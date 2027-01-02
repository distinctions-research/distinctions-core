module

public import Std

@[expose] public section

namespace Distinctions.C21

-- A Boolean mask sends true to the negative sign. The vertex list is
-- unrestricted; the simple graph application enumerates each vertex once.
variable {V : Type}
def sign (b : Bool) : Int := if b then -1 else 1

def isum : List V → (V → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + isum xs f

def count : List V → (V → Bool) → Nat
  | [], _ => 0
  | x :: xs, c => (c x).toNat + count xs c

theorem sum_congr (xs : List V) (f g : V → Int)
    (h : ∀ x ∈ xs, f x = g x) : isum xs f = isum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    rw [isum,isum,h x (Or.inl rfl),ih (fun y hy => h y (Or.inr hy))]

theorem sum_plus (xs : List V) (f g : V → Int) :
    isum xs (fun x => f x + g x) = isum xs f + isum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [isum,ih]; omega

theorem sum_scale (xs : List V) (k : Int) (f : V → Int) :
    isum xs (fun x => k * f x) = k * isum xs f := by
  induction xs with
  | nil => simp [isum]
  | cons x xs ih => simp only [isum,ih,Int.mul_add]

theorem transpose (xs ys : List V) (f : V → V → Int) :
    isum xs (fun x => isum ys (f x)) =
    isum ys (fun y => isum xs (fun x => f x y)) := by
  induction xs with
  | cons x xs ih =>
    rw [isum, ih]
    exact (sum_plus ys (f x) (fun y => isum xs (fun z => f z y))).symm
  | nil =>
    change 0 = isum ys (fun _ => 0)
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [isum,Int.zero_add]; exact ih

theorem antisym (xs : List V) (f : V → V → Int)
    (h : ∀ x y, f x y = -f y x) : isum xs (fun x => isum xs (f x)) = 0 := by
  have t := transpose xs xs f
  have q : ∀ y, isum xs (fun x => f x y) = (-1) * isum xs (f y) := by
    intro y
    rw [← sum_scale]
    apply sum_congr
    intro x _
    rw [h x y, Int.neg_one_mul]
  simp only [q, sum_scale] at t
  omega

theorem signed_count (xs : List V) (c : V → Bool) :
    isum xs (fun x => sign (c x)) = (xs.length : Int) - 2 * count xs c := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : c x <;> simp only [isum, ih, count, h, List.length_cons] <;>
      simp [sign] <;> omega

theorem count_mono (xs : List V) (c d : V → Bool)
    (h : ∀ x ∈ xs, c x = true → d x = true) : count xs c ≤ count xs d := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    have ht := ih (fun y hy => h y (Or.inr hy))
    have hx := h x (Or.inl rfl)
    cases h1 : c x <;> cases h2 : d x <;> simp_all [count] <;> omega

variable (E : V → V → Bool) (c : V → Bool)

def edgeTerm (x y : V) : Int := if E x y then sign (c x) - sign (c y) else 0
def lap (xs : List V) (x : V) := isum xs (edgeTerm E c x)
def degree (xs : List V) (x : V) := count xs (fun y => E x y && (c x ^^ c y))
def eigen (xs : List V) (t : Int) :=
  ∀ x ∈ xs, lap E c xs x = t * sign (c x)

theorem local_identity (xs : List V) (x : V) :
    lap E c xs x = 2 * (degree E c xs x : Int) * sign (c x) := by
  induction xs with
  | nil => simp [lap,degree,count,isum]
  | cons y ys ih =>
    unfold lap degree at *
    simp only [isum,count,ih,edgeTerm]
    cases he : E x y <;> cases hx : c x <;> cases hy : c y <;>
      simp [sign] <;> omega

theorem spectral_criterion (xs : List V) (t : Int) :
    eigen E c xs t ↔ ∀ x ∈ xs, 2 * (degree E c xs x : Int) = t := by
  constructor
  · intro h x hx
    have e := h x hx
    rw [local_identity] at e
    cases h1 : c x <;> simpa [h1,sign] using e
  · intro h x hx
    rw [local_identity, h x hx]

theorem zero_sum (xs : List V) (h : ∀ x y, E x y = E y x) :
    isum xs (lap E c xs) = 0 := by
  apply antisym xs (edgeTerm E c)
  intro x y
  unfold edgeTerm
  rw [h x y]
  cases E y x <;> simp <;> omega

theorem balanced (xs : List V) (t : Int) (ht : t ≠ 0)
    (h : ∀ x y, E x y = E y x) (e : eigen E c xs t) :
    2 * count xs c = xs.length := by
  have u := zero_sum E c xs h
  have m := sum_congr xs (lap E c xs) (fun x => t * sign (c x)) e
  rw [u,sum_scale,signed_count] at m
  have k := (Int.mul_eq_zero.mp m.symm).resolve_left ht
  omega

def nonconstant (xs : List V) := ∃ x ∈ xs, ∃ y ∈ xs, c x ≠ c y
-- Connectivity in the cut formulation, every nontrivial cut has an edge.
def connected (xs : List V) :=
  ∀ m : V → Bool, nonconstant m xs →
    ∃ x ∈ xs, ∃ y ∈ xs, E x y = true ∧ m x ≠ m y

theorem count_pos (xs : List V) (d : V → Bool) (y : V)
    (hy : y ∈ xs) (hd : d y = true) : 0 < count xs d := by
  induction xs with
  | nil => simp at hy
  | cons x xs ih =>
    rcases List.mem_cons.mp hy with h | h
    · rw [h] at hd
      simp [count, hd]; omega
    · have := ih h
      rw [count]
      omega

theorem positive_mode (xs : List V) (t : Int) (conn : connected E xs)
    (nc : nonconstant c xs) (e : eigen E c xs t) : 0 < t := by
  obtain ⟨x,hx,y,hy,edge,diff⟩ := conn c nc
  have hd : (E x y && (c x ^^ c y)) = true := by
    cases ex : c x <;> cases ey : c y <;> simp_all
  have m : 0 < degree E c xs x := count_pos xs _ y hy hd
  have h := (spectral_criterion E c xs t).mp e x hx
  omega

theorem uniform_cut (xs : List V) (t : Int) (conn : connected E xs)
    (nc : nonconstant c xs) :
    eigen E c xs t ↔
    ∃ k : Nat, 0 < k ∧ t = 2 * (k : Int) ∧ ∀ x ∈ xs, degree E c xs x = k := by
  constructor
  · intro h
    have pos := positive_mode E c xs t conn nc h
    obtain ⟨x,hx,_⟩ := nc
    have h₀ := (spectral_criterion E c xs t).mp h
    have h₁ := h₀ x hx
    refine ⟨degree E c xs x, by omega, h₁.symm, ?_⟩
    intro y hy
    have := h₀ y hy
    omega
  · rintro ⟨k,_,ht,hk⟩
    apply (spectral_criterion E c xs t).mpr
    intro x hx
    rw [hk x hx, ht]

theorem half_overlap (xs : List V) (t : Int) (A B : V → Bool)
    (sym : ∀ x y, E x y = E y x) (conn : connected E xs)
    (nc : nonconstant c xs) (e : eigen E c xs t)
    (locality : ∀ x ∈ xs, c x = true → (A x && B x) = true) :
    xs.length ≤ 2 * count xs (fun x => A x && B x) := by
  have ht := positive_mode E c xs t conn nc e
  have h := balanced E c xs t (by omega) sym e
  have m := count_mono xs c (fun x => A x && B x) locality
  omega

-- A cyclic word is represented on its infinite periodic lift.
def periodic (f : Nat → Bool) (n : Nat) := ∀ i, f (i+n) = f i
def parallelSign (f : Nat → Bool) (flip : Bool) :=
  ∀ i, f (i+1) = (f i ^^ flip)
def carried (b flip : Bool) (i : Nat) := if i % 2 = 0 then b else b ^^ flip

theorem carried_edge (b flip : Bool) : parallelSign (carried b flip) flip := by
  intro i
  by_cases h : i%2 = 0
  · simp [carried,h,show (i+1)%2 ≠ 0 by omega]
  · simp [carried,h,show (i+1)%2 = 0 by omega]

theorem propagate (f : Nat → Bool) (flip : Bool) (h : parallelSign f flip) :
    ∀ i, f i = carried (f 0) flip i := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih => rw [h i,carried_edge (f 0) flip i,ih]

theorem closes (f : Nat → Bool) (flip : Bool) (h : parallelSign f flip) (n : Nat) :
    periodic f n ↔ flip = false ∨ n % 2 = 0 := by
  have path := propagate f flip h
  constructor
  · intro closed
    have e := closed 0
    rw [Nat.zero_add,path n] at e
    by_cases hn : n%2 = 0
    · exact Or.inr hn
    · left
      cases flip with
      | false => rfl
      | true => cases e₀ : f 0 <;> simp [carried,hn,e₀] at e
  · intro cond i
    rw [path (i+n),path i]
    rcases cond with hf|hn
    · simp [carried,hf]
    · simp [carried,show (i+n)%2=i%2 by omega]

theorem sign_cycle (flip : Bool) (n : Nat) :
    (∃ f : Nat → Bool, parallelSign f flip ∧ periodic f n) ↔
    flip = false ∨ n % 2 = 0 := by
  constructor
  · rintro ⟨f,h,e⟩
    exact (closes f flip h n).mp e
  · intro cond
    exact ⟨carried false flip, carried_edge false flip,
      (closes _ _ (carried_edge false flip) n).mpr cond⟩

def crossing (x y z : Bool) := (x ^^ y).toNat + (y ^^ z).toNat
def ringMode (f : Nat → Bool) (k : Nat) :=
  ∀ i, crossing (f i) (f (i+1)) (f (i+2)) = k

theorem crossing_rules (x y z : Bool) :
    (crossing x y z = 0 ↔ x = y ∧ y = z) ∧
    (crossing x y z = 1 ↔ z = !x) ∧
    (crossing x y z = 2 ↔ y = !x ∧ z = !y) ∧
    crossing x y z ≤ 2 := by
  cases x <;> cases y <;> cases z <;> decide

theorem mode_zero (f : Nat → Bool) :
    ringMode f 0 ↔ parallelSign f false := by
  constructor
  · intro h i
    have e := ((crossing_rules _ _ _).1.mp (h i)).1
    simpa using e.symm
  · intro h i
    apply (crossing_rules _ _ _).1.mpr
    constructor
    · simpa using (h i).symm
    · simpa using (h (i+1)).symm

theorem mode_one (f : Nat → Bool) :
    ringMode f 1 ↔ ∀ i, f (i+2) = !(f i) := by
  constructor
  · exact fun h i => (crossing_rules _ _ _).2.1.mp (h i)
  · exact fun h i => (crossing_rules _ _ _).2.1.mpr (h i)

theorem mode_two (f : Nat → Bool) :
    ringMode f 2 ↔ parallelSign f true := by
  constructor
  · intro h i
    have e := ((crossing_rules _ _ _).2.2.1.mp (h i)).1
    simpa using e
  · intro h i
    apply (crossing_rules _ _ _).2.2.1.mpr
    constructor
    · simpa using (h i)
    · simpa using (h (i+1))

theorem one_length (f : Nat → Bool) (n : Nat)
    (m : ringMode f 1) (p : periodic f n) : n % 4 = 0 := by
  let g := fun i => f (2*i)
  have s : parallelSign g true := by
    intro i
    simp only [g]
    rw [show 2*(i+1)=2*i+2 by omega,(mode_one f).mp m (2*i)]
    simp
  have cp : periodic g n := by
    intro i
    simp only [g]
    rw [show 2*(i+n)=2*i+n+n by omega,p,p]
  have even := (closes g true s n).mp cp
  simp at even
  have half : periodic g (n/2) := by
    intro i
    simp only [g]
    rw [show 2*(i+n/2)=2*i+n by omega,p]
  have e := (closes g true s (n/2)).mp half
  simp at e
  omega

def doubleRun (i : Nat) := carried false true (i/2)

theorem one_witness (n : Nat) (hn : n%4=0) :
    ringMode doubleRun 1 ∧ periodic doubleRun n := by
  constructor
  · apply (mode_one _).mpr
    intro i
    unfold doubleRun
    rw [show (i+2)/2=i/2+1 by omega,carried_edge false true (i/2)]
    simp
  · intro i
    simp only [doubleRun,carried,show (i+n)/2%2=i/2%2 by omega]

theorem ring_classification (n k : Nat) :
    (∃ f : Nat → Bool, ringMode f k ∧ periodic f n) ↔
       k = 0 ∨ (k = 1 ∧ n % 4 = 0) ∨ (k = 2 ∧ n % 2 = 0) := by
  constructor
  · rintro ⟨f,m,p⟩
    have h := (crossing_rules (f 0) (f 1) (f 2)).2.2.2
    rw [m 0] at h
    by_cases hk : k = 0
    · exact Or.inl hk
    right
    by_cases hk' : k = 1
    · subst k; exact Or.inl ⟨rfl, one_length f n m p⟩
    have e : k=2 := by omega
    subst k
    have even := (closes f true ((mode_two f).mp m) n).mp p
    exact Or.inr ⟨rfl,by simpa using even⟩
  · rintro (rfl|⟨rfl,hn⟩|⟨rfl,hn⟩)
    · exact ⟨fun _ => false,fun _ => rfl,fun _ => rfl⟩
    · exact ⟨doubleRun,one_witness n hn⟩
    · obtain ⟨f,h,p⟩ := (sign_cycle true n).mpr (Or.inr hn)
      exact ⟨f,(mode_two f).mpr h,p⟩

-- Integer part of the doublet span test. k is strictly between zero and
-- n/2. Vanishing sine is equivalent to divisibility of 4k by n.
theorem missed_doublet (n k : Nat) (hk : 0 < k) (h : 2*k < n) :
    n ∣ 4*k ↔ n = 4*k := by
  constructor
  · rintro ⟨m,hm⟩
    have hm₂ : m < 2 := by
      apply Classical.byContradiction; intro hn
      have u := Nat.mul_le_mul_left n (show 2 ≤ m by omega)
      omega
    have h1 : m = 1 := by
      by_cases m0 : m = 0
      · rw [m0,Nat.mul_zero] at hm
        omega
      · omega
    rw [h1,Nat.mul_one] at hm
    exact hm.symm
  · intro hn
    rw [hn]; exact Nat.dvd_refl _

theorem missed_iff_paired (n : Nat) (hn : 3 ≤ n) :
    (∃ k : Nat, 0 < k ∧ 2*k < n ∧ n ∣ 4*k) ↔
    (∃ f : Nat → Bool, ringMode f 1 ∧ periodic f n) := by
  rw [ring_classification]
  constructor
  · rintro ⟨k,hk,h2,h4⟩
    have e := (missed_doublet n k hk h2).mp h4
    omega
  · intro q
    refine ⟨n/4, by omega, by omega, ?_⟩
    exact (missed_doublet n (n/4) (by omega) (by omega)).mpr (by omega)

theorem opposite_sources (i : Nat) (even : i % 2 = 0) :
    doubleRun i = doubleRun (i+1) ∧
    doubleRun (i+2) = doubleRun (i+3) ∧ doubleRun (i+2) = !(doubleRun i) := by
  have h := (mode_one doubleRun).mp (one_witness 4 rfl).1
  have g : doubleRun i = doubleRun (i+1) := by
    simp only [doubleRun,show (i+1)/2=i/2 by omega]
  exact ⟨g, by rw [h i,h (i+1),g],h i⟩

theorem count_complement (xs : List V) (d : V → Bool) :
    count xs d + count xs (fun i => !(d i)) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : d x <;> simp [count,h] <;> omega

theorem exterior_both (xs : List V) (d body : V → Bool)
    (equal : 2*count xs d = xs.length) (small : 2*count xs body < xs.length) :
    ∀ b : Bool, ∃ x ∈ xs, body x = false ∧ d x = b := by
  intro b
  have more : ∀ s : V → Bool, 2 * count xs s = xs.length →
      ∃ x ∈ xs, body x = false ∧ s x = true := by
    intro s hs
    apply Classical.byContradiction; intro no
    have sub : ∀ x ∈ xs, s x = true → body x = true := by
      intro x hx h
      cases g : body x
      · exact False.elim (no ⟨x,hx,g,h⟩)
      · rfl
    have m := count_mono xs s body sub
    omega
  cases b with
  | true => exact more d equal
  | false =>
    have e := count_complement xs d
    obtain ⟨x,hx,bx,dx⟩ := more (fun y => !(d y)) (by omega)
    exact ⟨x,hx,bx,by simpa using dx⟩

#print axioms sum_congr
#print axioms sum_plus
#print axioms sum_scale
#print axioms transpose
#print axioms antisym
#print axioms signed_count
#print axioms count_mono
#print axioms local_identity
#print axioms spectral_criterion
#print axioms zero_sum
#print axioms balanced
#print axioms count_pos
#print axioms positive_mode
#print axioms uniform_cut
#print axioms half_overlap
#print axioms carried_edge
#print axioms propagate
#print axioms closes
#print axioms sign_cycle
#print axioms crossing_rules
#print axioms mode_zero
#print axioms mode_one
#print axioms mode_two
#print axioms one_length
#print axioms one_witness
#print axioms ring_classification
#print axioms missed_doublet
#print axioms missed_iff_paired
#print axioms opposite_sources
#print axioms count_complement
#print axioms exterior_both
end Distinctions.C21
