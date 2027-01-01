module

public import Std

@[expose] public section

/- Seven ports. Std only. The signed angle calculations here are for integer
ticks with arbitrary scale, so also for finite rational data after scaling.
The continuous circle, gap/cover correspondence and analytic parameters
remain written arguments. In particular the lemmas on the uniquely forced
insertion, rotations, and one-coordinate contingencies need no real analysis. -/
namespace SevenPorts

-- An insertion into one of the six gaps leaves five gaps unchanged.
def Insertable {A : Type} [LT A] (g : A) (gap : Fin 6 → A) (i : Fin 6) :=
    ∀ j, j ≠ i → gap j < g

theorem unique_slot {A : Type} [LT A] {g : A} {gap : Fin 6 → A}
    (long : ¬ ∀ j, gap j < g) {i j : Fin 6}
    (p : Insertable g gap i) (q : Insertable g gap j) : i=j := by
  apply Classical.byContradiction
  intro ne
  apply long
  intro t
  by_cases ht : t = i
  · subst t
    exact q i ne
  · exact p t ht

theorem six_gaps (g C : Int) (gap : Fin 6 → Int)
    (size : 6*g ≤ C) (circle : gap 0+gap 1+gap 2+gap 3+gap 4+gap 5=C) :
    ¬ ∀ j, gap j < g := by
  intro h
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  have := h 4
  have := h 5
  omega

-- One replacement at a time suffices, even when the choice sets vary.
theorem all_choices {A : Fin 7 → Type} {B : Type}
    (order : ((i : Fin 7) → A i) → B)
    (single : ∀ x y i, (∀ j, j ≠ i → x j = y j) → order x = order y)
    (x y : (i : Fin 7) → A i) : order x = order y := by
  let sel (n : Nat) : (i : Fin 7) → A i :=
      fun i => if i.val < n then y i else x i
  have chain : ∀ n, n ≤ 7 → order (sel 0) = order (sel n) := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      refine (ih (by omega)).trans (single _ _ ⟨n, by omega⟩ ?_)
      intro j hj
      have ne : j.val ≠ n := fun he => hj (Fin.ext he)
      simp only [sel]
      split <;> split <;> first | rfl | omega
  have s : sel 0 = x := by funext i; simp [sel]
  have t : sel 7 = y := by funext i; simp [sel,i.isLt]
  simpa only [s,t] using chain 7 (Nat.le_refl _)

-- Oriented cyclic order has seven choices of origin. Every successor-
-- preserving wiring is a rotation, and such wirings compose_ports and commute.
def Oriented (p : Fin 7 → Fin 7) := ∀ i, p (i+1) = p i + 1
def rot (r : Fin 7) (i : Fin 7) := i + r

private def idx (i : Nat) : Fin 7 := ⟨i%7, Nat.mod_lt i (by decide)⟩

theorem oriented_rot (p : Fin 7 → Fin 7) (hp : Oriented p) :
    p = rot (p 0) := by
  have step : ∀ n : Nat, n < 7 → p (idx n) = rot (p 0) (idx n) := by
    intro n hn
    induction n with
    | zero => exact (show ∀ i : Fin 7, i = rot i (idx 0) by decide) (p 0)
    | succ n ih =>
      have inc : idx (n+1) = idx n + 1 := by
        apply Fin.ext
        simp [idx,Fin.add_def]
      rw [inc,hp,ih (by omega)]
      exact (show ∀ i r : Fin 7, rot r i + 1 = rot r (i+1) by decide) _ _
  funext i
  have e : idx i.val = i := by
    apply Fin.ext
    simp [idx,Nat.mod_eq_of_lt i.isLt]
  simpa only [e] using step i.val i.isLt

theorem compose_ports {p q : Fin 7 → Fin 7} (hp : Oriented p) (hq : Oriented q) :
    Oriented (p ∘ q) := by
  intro i
  simp [Function.comp_apply,hp i,hq i,hp (q i)]

theorem loop_commute {p q : Fin 7 → Fin 7} (hp : Oriented p) (hq : Oriented q) :
    p ∘ q = q ∘ p := by
  rw [oriented_rot p hp, oriented_rot q hq]
  funext i
  exact (show ∀ r s j : Fin 7, rot r (rot s j) = rot s (rot r j) by decide) _ _ i

theorem no_fixed {p : Fin 7 → Fin 7} (hp : Oriented p) (i : Fin 7) (hi : p i=i) :
    p = id := by
  obtain ⟨r,hr⟩ : ∃ r, p = rot r := ⟨_,oriented_rot p hp⟩
  rw [hr] at hi ⊢
  funext j
  exact (show ∀ r i j : Fin 7, rot r i = i → rot r j = j by decide) r i j hi

-- Lower and upper lifts of all choices at each port. Each upper at
-- the next port is strictly within g of the preceding lower.
def SevenSum (f : Fin 7 → Int) :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

theorem diameter_budget (lo hi : Fin 7 → Int) (C g : Int)
    (next : ∀ i : Fin 7, hi (i+1) + (if i=6 then C else 0) - lo i < g) :
    SevenSum hi - SevenSum lo < 7*g-C := by
  have h0 : hi 1 - lo 0 < g := by simpa using next 0
  have h1 : hi 2 - lo 1 < g := by simpa using next 1
  have h2 : hi 3 - lo 2 < g := by simpa using next 2
  have h3 : hi 4 - lo 3 < g := by simpa using next 3
  have h4 : hi 5 - lo 4 < g := by simpa using next 4
  have h5 : hi 6 - lo 5 < g := by simpa using next 5
  have h6 : hi 0+C-lo 6 < g := by simpa using next 6
  unfold SevenSum
  omega

theorem mean_bounds (x y : Fin 7 → Int) (h : ∀ i, x i ≤ y i) :
    SevenSum x ≤ SevenSum y := by
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  have := h 4
  have := h 5
  have := h 6
  unfold SevenSum
  omega

-- Rotating the lifted cycle once adds exactly C to the sum. The
-- rotation formula uses an unbounded number of whole-port shifts.
def advance (C : Int) (x : Fin 7 → Int) (i : Fin 7) : Int :=
  x (i+1) + if i=6 then C else 0

theorem advance_sum (C : Int) (x : Fin 7 → Int) :
    SevenSum (advance C x) = SevenSum x + C := by
  unfold SevenSum
  simp [advance]
  omega

def rotate (C : Int) (x : Fin 7 → Int) : Nat → Fin 7 → Int
 | 0 => x
 | r+1 => advance C (rotate C x r)

theorem rotate_sum (C : Int) (x : Fin 7 → Int) (r : Nat) :
    SevenSum (rotate C x r) = SevenSum x + (r:Int)*C := by
  induction r with
  | zero => simp [rotate]
  | succ r ih =>
    rw [rotate,advance_sum,ih, Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_assoc]

-- A is the common offset on the lifted matching, e.g. half a turn
-- plus an integral number of full turns. The formula avoids division.
theorem wire_means (C A : Int) (u v : Fin 7 → Int) (r : Nat)
    (wire : ∀ i, rotate C v r i = u i + A) :
    SevenSum v - SevenSum u = 7*A - (r:Int)*C := by
  have eq : SevenSum (rotate C v r) = SevenSum u + 7*A := by
    unfold SevenSum
    simp only [wire]
    omega
  rw [rotate_sum] at eq
  omega

-- Two adjacent oriented lifts in corresponding positions have unequal
-- offsets by less than one turn. Congruent offsets must then coincide.
theorem constant_offset {x y x' y' C : Int} (x0 : x<x') (x1 : x'<x+C)
    (y0 : y<y') (y1 : y'<y+C)
    (sep : y-x=y'-x' ∨ y-x+C≤y'-x' ∨ y'-x'+C≤y-x) :
    y-x=y'-x' := by omega

-- Multiply local phases by 14. L and U are lower and upper sums of
-- port centers. h7 = 7*g-C and the quantities e and f are link sums.
theorem midpoint_error {L U L' U' h7 e f D : Int}
    (span : U-L<h7) (span' : U'-L'<h7)
    (atU : L≤e ∧ e≤U) (atV : L'≤f ∧ f≤U') (wire : f-e=D) :
    -2*h7 < (L'+U')-(L+U)-2*D ∧ (L'+U')-(L+U)-2*D < 2*h7 := by omega

-- Converse local construction. Work in a scale where p is 1/7 turn.
-- A lift is doubled to keep both half corrections integral.
theorem equal_spacing {p g x y : Int} (x0 : -(g-p)<x) (x1 : x<g-p)
    (y0 : -(g-p)<y) (y1 : y<g-p) (size : g<2*p) :
    0 < 2*p+y-x ∧ 2*p+y-x < 2*g := by omega

theorem split_residual {u v D x : Int} (res : v-u-D=x) :
    (2*v-x)-(2*u+x) = 2*D := by omega

-- For a loop of length L with strict edge tolerances h. In the
-- converse use L-times finer ticks, taking all residuals equal.
theorem accumulate {h : Int} (xs : List Int)
    (ok : ∀ x ∈ xs, -h<x ∧ x<h) (nonempty : xs ≠ []) :
    -(xs.length:Int)*h < xs.sum ∧ xs.sum < (xs.length:Int)*h := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    have one := ok x (by simp)
    by_cases he : xs = []
    · subst xs
      simpa [Int.neg_mul] using one
    have tail := ih (fun y hy => ok y (by simp [hy])) he
    simp only [List.length_cons,List.sum_cons,Int.natCast_succ,Int.neg_mul,Int.add_mul,Int.one_mul] at *
    omega

theorem equal_residuals (L : Nat) (R h : Int)
    (small : -(L:Int)*h<R ∧ R<(L:Int)*h) :
    (List.replicate L R).sum = (L:Int)*R ∧
    ∀ x ∈ List.replicate L R, -((L:Int)*h)<x ∧ x<(L:Int)*h := by
  constructor
  · clear small
    induction L with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ,List.sum_cons,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]
      omega
  · intro x hx
    have hx' := (List.mem_replicate.mp hx).2
    rw [hx']
    simpa [Int.neg_mul] using small

-- Quantifier exchange used by the local contingency requirement.
-- At a fixed time the usable link in each selection can depend on the
-- entire selection. There must nevertheless be one label every one
-- of whose incident links is usable at that time.
theorem independent_contingencies {A : Fin 7 → Type}
    (ok : ∀ i, A i → Prop) :
    (∀ x : (i : Fin 7) → A i, ∃ i, ok i (x i)) ↔ (∃ i, ∀ z, ok i z) := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have misses (i : Fin 7) : ∃ z, ¬ ok i z := by
      apply Classical.byContradiction
      intro he
      exact hn ⟨i,fun z => Classical.byContradiction (fun hz => he ⟨z,hz⟩)⟩
    let x : (i : Fin 7) → A i := fun i => Classical.choose (misses i)
    obtain ⟨i,hi⟩ := h x
    exact (Classical.choose_spec (misses i)) hi
  · rintro ⟨i,hi⟩ x
    exact ⟨i,hi _⟩

def Along : List (Fin 7 → Fin 7) → (Fin 7 → Fin 7)
  | [] => id
  | p :: ps => Along ps ∘ p

theorem path_order (ps : List (Fin 7 → Fin 7)) (ok : ∀ p ∈ ps, Oriented p) :
    Oriented (Along ps) := by
  induction ps with
  | nil => intro i; rfl
  | cons p ps ih =>
    exact compose_ports (ih (fun q hq => ok q (by simp [hq]))) (ok p (by simp))

theorem path_rotation (ps : List (Fin 7 → Fin 7)) (ok : ∀ p ∈ ps, Oriented p) :
    ∃ r, Along ps = rot r := ⟨_, oriented_rot _ (path_order ps ok)⟩

-- A nonzero rotation on seven labels is transitive and the
-- generator can be chosen to realize any oriented origin.
def power (r : Fin 7) : Nat → Fin 7 → Fin 7
 | 0 => id
 | n+1 => rot r ∘ power r n

theorem nontrivial_transitive (r : Fin 7) (hr : r≠0) (i j : Fin 7) :
    ∃ n : Fin 7, power r n.val i = j := by
  have h : ∀ r i j : Fin 7, r=0 ∨ power r 0 i = j ∨ power r 1 i = j ∨
      power r 2 i = j ∨ power r 3 i = j ∨ power r 4 i = j ∨ power r 5 i = j ∨
      power r 6 i = j := by decide
  rcases h r i j with h|h|h|h|h|h|h|h
  · contradiction
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨4,h⟩
  · exact ⟨5,h⟩
  · exact ⟨6,h⟩

end SevenPorts
