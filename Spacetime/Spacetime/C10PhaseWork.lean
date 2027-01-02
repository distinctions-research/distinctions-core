module

public import Init

@[expose] public section

/-!
# Recursion C10 — the phase a fresh job can detect

A graph is a finite list of pairs. Each occurrence contributes one controlled Z
on the associated qubits. The chosen edge is counted in both orientations.
Only its multiplicity in the two lists is restricted. All other incidences,
including shared vertices, are arbitrary. Bit words are functions on sites.

The main conclusion is an integer form of the normalized trace bound for these
diagonal signs. It assumes a supplied enumeration of all words, once each.
No analytic statement about quantum channels or a Hamiltonian is formalized.
-/

namespace Distinctions.Recursion.C10
universe u
variable {V : Type u}

abbrev Graph (V : Type u) := List (V × V)
abbrev Word (V : Type u) := V → Bool

def sign (b : Bool) : Int := if b then -1 else 1

theorem sign_xor (a b : Bool) :
    sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> decide

def edgeBit (e : V × V) (x : Word V) : Bool := x e.1 && x e.2

def exponent : Graph V → Word V → Bool
  | [], _ => false
  | e :: g, x => edgeBit e x ^^ exponent g x

def phase (g : Graph V) (x : Word V) : Int := sign (exponent g x)

theorem phase_nil (x : Word V) : phase [] x = 1 := rfl

theorem phase_cons (e : V × V) (g : Graph V) (x : Word V) :
    phase (e :: g) x = sign (x e.1 && x e.2) * phase g x := by
  simp only [phase, exponent, edgeBit, sign_xor]

def relative (g h : Graph V) (x : Word V) : Int := phase g x * phase h x

def mixed (f : Bool → Bool → Bool) : Bool :=
  (f false false ^^ f false true) ^^ (f true false ^^ f true true)

private theorem shuffle : ∀ a b c d : Bool,
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide

theorem mixed_xor (f g : Bool → Bool → Bool) :
    mixed (fun a b => f a b ^^ g a b) = (mixed f ^^ mixed g) := by
  simp only [mixed]
  rw [shuffle (f false false) (g false false), shuffle (f true false) (g true false)]
  exact shuffle _ _ _ _

def four (f : Bool → Bool → Int) : Int :=
  f false false + f false true + f true false + f true true

private theorem odd_aux :
    ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = true →
    (sign a + sign b + sign c + sign d).natAbs = 2 := by decide

theorem odd_four (f : Bool → Bool → Bool) (odd : mixed f = true) :
    (four (fun a b => sign (f a b))).natAbs = 2 :=
  odd_aux _ _ _ _ odd

variable [DecidableEq V]

def hit (i j : V) (e : V × V) : Bool :=
  decide ((e.1 = i ∧ e.2 = j) ∨ (e.1 = j ∧ e.2 = i))

def put (i j : V) (x : Word V) (a b : Bool) (k : V) : Bool :=
  if k = i then a else if k = j then b else x k

theorem mixed_edge (i j : V) (hij : i ≠ j) (e : V × V) (x : Word V) :
    mixed (fun a b => edgeBit e (put i j x a b)) = hit i j e := by
  rcases e with ⟨v,w⟩
  by_cases vi : v = i <;> by_cases vj : v = j <;>
    by_cases wi : w = i <;> by_cases wj : w = j <;>
      simp_all [mixed, edgeBit, put, hit, Ne.symm hij]

theorem mixed_graph (i j : V) (hij : i ≠ j) (g : Graph V) (x : Word V) :
    mixed (fun a b => exponent g (put i j x a b)) =
      decide (g.countP (hit i j) % 2 = 1) := by
  induction g with
  | nil => simp [mixed, exponent]
  | cons e g ih =>
    simp only [exponent, mixed_xor, mixed_edge i j hij, ih, List.countP_cons]
    cases h : hit i j e
    · simp
    · rw [Bool.eq_iff_iff]
      simp
      omega

/-- A different edge in two simple undirected graphs, in either order. -/
def Differs (i j : V) (g h : Graph V) : Prop :=
  (g.countP (hit i j) = 1 ∧ h.countP (hit i j) = 0) ∨
  (g.countP (hit i j) = 0 ∧ h.countP (hit i j) = 1)

theorem mixed_difference (i j : V) (hij : i ≠ j) (g h : Graph V)
    (hd : Differs i j g h) (x : Word V) :
    mixed (fun a b => exponent g (put i j x a b) ^^
                        exponent h (put i j x a b)) = true := by
  rw [mixed_xor, mixed_graph i j hij, mixed_graph i j hij]
  rcases hd with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [a,b]

/-- Count negative relative signs over the four assignments. -/
def negatives (f : Bool → Bool → Int) : Nat :=
  [f false false, f false true, f true false, f true true].count (-1)

private theorem negatives_aux :
    ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = true →
      [sign a, sign b, sign c, sign d].count (-1) = 1 ∨
      [sign a, sign b, sign c, sign d].count (-1) = 3 := by decide

theorem one_or_three (i j : V) (hij : i ≠ j) (g h : Graph V)
    (hd : Differs i j g h) (x : Word V) :
    negatives (fun a b => relative g h (put i j x a b)) = 1 ∨
    negatives (fun a b => relative g h (put i j x a b)) = 3 := by
  have hm := negatives_aux _ _ _ _ (mixed_difference i j hij g h hd x)
  simpa only [negatives, relative, phase, sign_xor] using hm

/-- In each four-word fiber, one or three of the signs disagree. -/
theorem four_abs_two (i j : V) (hij : i ≠ j) (g h : Graph V)
    (hd : Differs i j g h) (x : Word V) :
    (four (fun a b => relative g h (put i j x a b))).natAbs = 2 := by
  have hm := odd_four _ (mixed_difference i j hij g h hd x)
  simpa only [relative, phase, sign_xor] using hm

/-- Toggle masks give a reordering of the same four assignments at each word. -/
def flipPair (i j : V) (a b : Bool) (x : Word V) : Word V :=
  put i j x (x i ^^ a) (x j ^^ b)

theorem flip_involution (i j : V) (hij : i ≠ j) (a b : Bool) (x : Word V) :
    flipPair i j a b (flipPair i j a b x) = x := by
  funext v
  by_cases vi : v = i
  · subst v
    cases a <;> simp [flipPair, put]
  by_cases vj : v = j
  · subst v
    cases b <;> simp [flipPair, put, Ne.symm hij]
  · simp [flipPair, put, vi, vj]

theorem four_reorder (f : Bool → Bool → Int) (a b : Bool) :
    four (fun c d => f (a ^^ c) (b ^^ d)) = four f := by
  cases a <;> cases b <;> simp [four] <;> omega

theorem four_flip (i j : V) (hij : i ≠ j) (g h : Graph V)
    (hd : Differs i j g h) (x : Word V) :
    (four (fun a b => relative g h (flipPair i j a b x))).natAbs = 2 := by
  have hr := four_reorder (fun c d => relative g h (put i j x c d)) (x i) (x j)
  simp only [flipPair]
  rw [hr, four_abs_two i j hij g h hd x]

private theorem nodup_invol {A : Type u} (f : A → A) (hf : ∀ x, f (f x) = x)
    (xs : List A) (hn : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons y xs ih =>
    rcases List.nodup_cons.mp hn with ⟨h1,h2⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h2⟩
    intro mem
    rcases List.mem_map.mp mem with ⟨z,hz,he⟩
    have eq : z = y := by
      calc
        z = f (f z) := (hf _).symm
        _ = f (f y) := congrArg f he
        _ = y := hf _
    exact h1 (eq ▸ hz)

private theorem perm_sum {xs ys : List Int} (hp : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction hp with
  | nil => rfl
  | cons x hp ih => simp [ih]
  | swap x y zs => simp only [List.sum_cons]; omega
  | trans _ _ h1 h2 => exact Eq.trans h1 h2

/-- The integer diagonal trace on a supplied list of computational words. -/
def traceOn (g h : Graph V) (xs : List (Word V)) : Int :=
  (xs.map (relative g h)).sum

theorem flip_trace (i j : V) (hij : i ≠ j) (g h : Graph V)
    (xs : List (Word V)) (once : xs.Nodup) (allWords : ∀ x, x ∈ xs)
    (a b : Bool) :
    (xs.map (fun x => relative g h (flipPair i j a b x))).sum =
      traceOn g h xs := by
  have twice := flip_involution i j hij a b
  have perm : (xs.map (flipPair i j a b)).Perm xs := by
    apply (List.perm_ext_iff_of_nodup (nodup_invol _ twice xs once) once).mpr
    intro x
    exact ⟨fun _ => allWords _, fun _ =>
      List.mem_map.mpr ⟨flipPair i j a b x, allWords _, twice x⟩⟩
  have eq := perm_sum (perm.map (relative g h))
  simpa only [traceOn, List.map_map, Function.comp_def] using eq

private theorem sum_four {A : Type u} (f : Bool → Bool → A → Int)
    (xs : List A) :
    (xs.map (fun x => four (fun a b => f a b x))).sum =
      four (fun a b => (xs.map (f a b)).sum) := by
  induction xs with
  | nil => simp [four]
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.map_cons, List.sum_cons, four]
    omega

private theorem sum_abs_two {A : Type u} (f : A → Int) (hf : ∀ x, (f x).natAbs = 2)
    (xs : List A) :
    (xs.map f).sum.natAbs ≤ 2 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have t := Int.natAbs_add_le (f x) (xs.map f).sum
    rw [hf] at t
    omega

/-- For a complete enumeration of computational words without repetitions,
twice the absolute trace of the relative sign is at most the dimension.
For positive dimension this is precisely the normalized bound 1/2. -/
theorem twice_abs_trace_le (i j : V) (hij : i ≠ j) (g h : Graph V)
    (hd : Differs i j g h) (xs : List (Word V))
    (once : xs.Nodup) (allWords : ∀ x, x ∈ xs) :
    2 * (traceOn g h xs).natAbs ≤ xs.length := by
  let f := fun a b x => relative g h (flipPair i j a b x)
  have bound := sum_abs_two _ (four_flip i j hij g h hd) xs
  have eq := sum_four f xs
  rw [eq] at bound
  simp only [f, flip_trace i j hij g h xs once allWords, four] at bound
  omega

/-- Orientation-free graph membership suffices when the present edge
occurs at most once. Other edges require no simplicity assumption. -/
theorem differs_of_present_absent (i j : V) (g h : Graph V)
    (single : g.countP (hit i j) ≤ 1)
    (present : (i,j) ∈ g ∨ (j,i) ∈ g)
    (absent : (i,j) ∉ h ∧ (j,i) ∉ h) : Differs i j g h := by
  have pos : 0 < g.countP (hit i j) := by
    apply List.countP_pos_iff.mpr
    rcases present with forward | back
    · exact ⟨(i,j), forward, by simp [hit]⟩
    · exact ⟨(j,i), back, by simp [hit]⟩
  left
  refine ⟨by omega, List.countP_eq_zero.mpr ?_⟩
  rintro ⟨v,w⟩ mem he
  simp only [hit, decide_eq_true_eq] at he
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact absent.1 mem
  · exact absent.2 mem

/-- A two-site enumeration witnesses sharpness. -/
def twoSites : List (Word Bool) :=
  [fun _ => false, fun b => b, fun b => !b, fun _ => true]

theorem twoSites_once : twoSites.Nodup := by
  simp [twoSites, funext_iff]

theorem twoSites_complete (x : Word Bool) : x ∈ twoSites := by
  simp [twoSites, funext_iff]
  cases x false <;> cases x true <;> simp

theorem bound_attained :
    Differs false true [(true,false)] [] ∧
    2 * (traceOn [(true,false)] [] twoSites).natAbs = twoSites.length := by
  unfold Differs
  decide


def incident (i : V) (e : V × V) : Bool := decide (e.1 = i ∨ e.2 = i)

def Perfect (g : Graph V) : Prop :=
  (∀ e ∈ g, e.1 ≠ e.2) ∧ ∀ i, g.countP (incident i) = 1

theorem count_hit_le_incident (i j : V) (g : Graph V) :
    g.countP (hit i j) ≤ g.countP (incident i) := by
  induction g with
  | nil => simp
  | cons e g ih =>
    rw [List.countP_cons, List.countP_cons]
    by_cases he : hit i j e = true
    · have hi : incident i e = true := by
        simp only [hit, decide_eq_true_eq] at he
        simp only [incident, decide_eq_true_eq]
        rcases he with ⟨a,_⟩ | ⟨_,a⟩
        · exact Or.inl a
        · exact Or.inr a
      simp [he, hi, ih]
    · simp only [ite_eq_right he]
      omega

/-- For a perfect matching and any comparison graph missing one of its
unordered pairs, the bound follows directly from the incidence condition. -/
theorem matching_bound (i j : V) (g h : Graph V) (pg : Perfect g)
    (edge : (i,j) ∈ g) (absent : (i,j) ∉ h ∧ (j,i) ∉ h)
    (xs : List (Word V)) (once : xs.Nodup) (allWords : ∀ x, x ∈ xs) :
    2 * (traceOn g h xs).natAbs ≤ xs.length := by
  have hs : g.countP (hit i j) ≤ 1 := by
    have hc := count_hit_le_incident i j g
    rw [pg.2 i] at hc
    exact hc
  exact twice_abs_trace_le i j (pg.1 _ edge) g h
    (differs_of_present_absent i j g h hs (Or.inl edge) absent) xs once allWords

/- Distinct perfect matchings already attain the bound on four sites. -/
namespace Sharp
abbrev Site := Bool × Bool
def horizontal : Graph Site :=
  [((false,false),(false,true)), ((true,false),(true,true))]
def vertical : Graph Site :=
  [((false,false),(true,false)), ((false,true),(true,true))]

theorem horizontal_perfect : Perfect horizontal := by
  constructor
  · simp [horizontal]
  · rintro ⟨a,b⟩
    cases a <;> cases b <;> decide

theorem vertical_perfect : Perfect vertical := by
  constructor
  · simp [vertical]
  · rintro ⟨a,b⟩
    cases a <;> cases b <;> decide

def join (u v : Word Bool) (s : Site) : Bool :=
  if s.1 then v s.2 else u s.2

def cube : List (Word Site) :=
  twoSites.flatMap (fun u => twoSites.map (join u))

theorem cube_complete (x : Word Site) : x ∈ cube := by
  apply List.mem_flatMap.mpr
  refine ⟨fun b => x (false,b), twoSites_complete _, List.mem_map.mpr ?_⟩
  refine ⟨fun b => x (true,b), twoSites_complete _, ?_⟩
  funext s
  rcases s with ⟨a,b⟩
  cases a <;> rfl

private theorem reflect_nodup {A B : Type} (f : A → B) (xs : List A)
    (hs : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.nodup_cons] at hs
    exact List.nodup_cons.mpr
      ⟨fun h => hs.1 (List.mem_map.mpr ⟨a,h,rfl⟩), ih hs.2⟩

def bits (x : Word Site) : Bool × Bool × Bool × Bool :=
  (x (false,false),x (false,true),x (true,false),x (true,true))

theorem cube_once : cube.Nodup := by
  apply reflect_nodup bits
  decide

theorem perfect_sharp :
    Differs (false,false) (false,true) horizontal vertical ∧
    cube.length = 16 ∧ traceOn horizontal vertical cube = 8 := by
  unfold Differs
  decide

end Sharp

/-
The signed permutation rule below is expressed in a basis adapted to the
record projectors. "active" is the selected active ray. "reject" denotes
each basis vector orthogonal to that ray in the two-active subspace.
"mixed" denotes any inert remaining basis vector. Additional indices in
these two spectator sectors are unchanged, so they are suppressed.
The third Boolean of a Work value tracks an overall minus sign.
-/
namespace Gate
abbrev Work := Bool × Bool × Bool

def swap (w : Work) : Work := (w.2.1, w.1, w.2.2)

def scale (negative : Bool) (w : Work) : Work :=
  (w.1, w.2.1, (negative ^^ w.2.2))

def cz (w : Work) : Work := scale (w.1 && w.2.1) w

def fswap : Work → Work
  | (true, true, s) => (true, true, !s)
  | (true, false, s) => (false, true, s)
  | (false, true, s) => (true, false, s)
  | (false, false, s) => (false, false, s)

theorem scale_sign (s : Bool) (w : Work) :
    sign (scale s w).2.2 = sign s * sign w.2.2 := sign_xor _ _

theorem fswap_factors (w : Work) :
    fswap w = cz (swap w) ∧ fswap w = swap (cz w) := by
  rcases w with ⟨x,y,s⟩
  cases x <;> cases y <;> cases s <;> decide

theorem closing (w : Work) : cz (fswap w) = swap w ∧ fswap (cz w) = swap w := by
  rcases w with ⟨x,y,s⟩
  cases x <;> cases y <;> cases s <;> decide

inductive Role where
  | ready
  | active
  | reject
  | mixed
  deriving DecidableEq

abbrev State := Role × Work

/-- The two signs specify phase conventions on participating and rejected
blocks, respectively. Setting the first false and varying the second realizes
the two fixed sign choices for rejection. -/
def U (passSign rejectSign : Bool) : State → State
  | (.ready,w) => (.active,scale passSign (fswap w))
  | (.active,w) => (.ready,scale passSign (cz w))
  | (.reject,w) => (.reject,scale rejectSign w)
  | (.mixed,w) => (.mixed,w)

def squareAction : State → State
  | (.ready,w) => (.ready,swap w)
  | (.active,w) => (.active,swap w)
  | (.reject,w) => (.reject,w)
  | (.mixed,w) => (.mixed,w)

theorem U_squared (p r : Bool) (v : State) :
    U p r (U p r v) = squareAction v := by
  rcases v with ⟨role,x,y,s⟩
  cases role <;> cases p <;> cases r <;> cases x <;> cases y <;> cases s <;> decide

theorem U_fourth (p r : Bool) (v : State) :
    U p r (U p r (U p r (U p r v))) = v := by
  rw [U_squared, U_squared]
  rcases v with ⟨role,x,y,s⟩
  cases role <;> rfl

/-- Rejection signs can even differ between opening and closing. -/
theorem ready_return (r₁ r₂ : Bool) (w : Work) :
    U false r₂ (U false r₁ (.ready,w)) = (.ready,swap w) := by
  rcases w with ⟨x,y,s⟩
  cases x <;> cases y <;> cases s <;> rfl

end Gate

#print axioms sign_xor
#print axioms phase_nil
#print axioms phase_cons
#print axioms mixed_xor
#print axioms odd_four
#print axioms mixed_edge
#print axioms mixed_graph
#print axioms mixed_difference
#print axioms one_or_three
#print axioms four_abs_two
#print axioms flip_involution
#print axioms four_reorder
#print axioms four_flip
#print axioms flip_trace
#print axioms twice_abs_trace_le
#print axioms differs_of_present_absent
#print axioms twoSites_once
#print axioms twoSites_complete
#print axioms bound_attained
#print axioms count_hit_le_incident
#print axioms matching_bound
#print axioms Sharp.horizontal_perfect
#print axioms Sharp.vertical_perfect
#print axioms Sharp.cube_complete
#print axioms Sharp.cube_once
#print axioms Sharp.perfect_sharp
#print axioms Gate.scale_sign
#print axioms Gate.fswap_factors
#print axioms Gate.closing
#print axioms Gate.U_squared
#print axioms Gate.U_fourth
#print axioms Gate.ready_return

end Distinctions.Recursion.C10
