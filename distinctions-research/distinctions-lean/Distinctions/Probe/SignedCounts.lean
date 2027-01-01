module

public import Distinctions.Probe.Cubic
public import Distinctions.Probe.Counts
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# Signed-count bounds by telescoping over suffixes

The unexpanded suffix is retained throughout. This gives exactly
the combinatorial coefficient in One Local Probe §6. Reversing the
word and flipping all signs suffice for the two symmetrizations.
-/

noncomputable section
namespace Distinctions.Probe.Counts
variable {G X : Type*} [Group G]

def step (r : X → G) (x : X × Bool) := if x.2 then r x.1 else (r x.1)⁻¹

def word (r : X → G) (xs : List (X × Bool)) :=
  (xs.map fun x => orient (step r x)).prod

theorem allowed (r : X → G) (x : X × Bool) : Allowed r (step r x) :=
  ⟨x.1, by unfold step; split <;> simp⟩

theorem short_word {r : X → G} {m : ℕ} {xs : List (X × Bool)} (h : xs.length ≤ m) :
    Short r m (word r xs).1 ∧ Short r m (word r xs).2 := by
  induction xs generalizing m with
  | nil => exact ⟨.nil,.nil⟩
  | cons x xs ih =>
    cases m with
    | zero => simp at h
    | succ m =>
      have ht := ih (Nat.le_of_succ_le_succ h)
      simp only [word,List.map_cons,List.prod_cons,Prod.fst_mul,Prod.snd_mul,orient]
      exact ⟨.cons (allowed r x) ht.1, .cons (allowed r x).inv ht.2⟩

def cost (m : ℕ) : ℝ :=
  (m.choose 2 : ℝ)/2 + 3/2*m.choose 3 + m.choose 4

variable {r : X → G} {F : G → ℝ} {η p : ℝ} {m : ℕ} (E : Experiment r F p η m)

def diff (r : X → G) (x : X × Bool) := D (orient (step r x))

theorem diff_cons (P : G × G → ℝ) (x : X × Bool) (xs : List (X × Bool)) :
    P (word r (x :: xs)) = diff r x P (word r xs) + P (word r xs) := by
  simp [word,diff,D]

include E

theorem Experiment.second (x y : X × Bool) :
    |diff r y (diff r x (avg F)) 1 -
      2*(sign x.2 * sign y.2 * kernel F r p x.1 y.1)| ≤ η/2 := by
  rcases x with ⟨i,s⟩
  rcases y with ⟨j,t⟩
  have h := abs_le.mp (E.bound.pair (a:=r i) (b:=r j)
    ⟨i,Or.inl rfl⟩ ⟨j,Or.inl rfl⟩)
  have h₁ := E.reverse (r i)
  have h₂ := E.reverse (r j)
  have h₃ := E.flat i
  have h₄ := E.flat j
  have h₀ := E.dark
  cases s <;> cases t <;>
    simp only [diff, step, D, orient, avg, Prod.fst_mul, Prod.snd_mul, Prod.fst_one, Prod.snd_one,
      kernel, inv_inv, mul_one, sign_true, sign_false, Bool.false_eq_true, if_false, if_true] at h ⊢ <;>
    rw [abs_le] <;> constructor <;> linarith

theorem Experiment.triples (x y z : X × Bool) (xs : List (X × Bool))
    (hl : xs.length ≤ m + 1) :
    |diff r z (diff r y (diff r x (avg F))) (word r xs)| ≤ (3/2 + xs.length)*η := by
  induction xs with
  | nil => simpa [diff,word] using E.bound.triple (allowed r x) (allowed r y) (allowed r z)
  | cons u xs ih =>
    specialize ih (by simp only [List.length_cons] at hl; omega)
    rw [diff_cons (diff r z (diff r y (diff r x (avg F)))),List.length_cons,Nat.cast_add,Nat.cast_one]
    have h := E.bound.paired (allowed r x) (allowed r y) (allowed r z) (allowed r u) (word r xs)
      (short_word (r:=r) (m:=m) (xs:=xs) (by simpa using hl)).1
      (short_word (r:=r) (m:=m) (xs:=xs) (by simpa using hl)).2
    refine (abs_add_le _ _).trans ((add_le_add h ih).trans ?_)
    exact le_of_eq (by ring)

theorem Experiment.pairs (x y : X × Bool) (xs : List (X × Bool))
    (hl : xs.length ≤ m + 2) :
    |diff r y (diff r x (avg F)) (word r xs) -
      2*(sign x.2 * sign y.2 * kernel F r p x.1 y.1)| ≤
        (1/2 + 3/2*xs.length + xs.length.choose 2)*η := by
  induction xs with
  | nil => simpa [word,div_eq_mul_inv,mul_comm η] using E.second x y
  | cons z xs ih =>
    specialize ih (by simp only [List.length_cons] at hl; omega)
    rw [diff_cons (diff r y (diff r x (avg F))),add_sub_assoc,List.length_cons,Nat.choose_succ_succ,Nat.choose_one_right]
    push_cast
    refine (abs_add_le _ _).trans ((add_le_add (E.triples x y z xs (by simpa using hl)) ih).trans ?_)
    exact le_of_eq (by ring)

theorem Experiment.singles (x : X × Bool) (xs : List (X × Bool))
    (hl : xs.length ≤ m + 3) :
    |diff r x (avg F) (word r xs) - (p + 2*row (kernel F r p) x xs)| ≤
        ((xs.length:ℝ)/2 + 3/2*xs.length.choose 2 + xs.length.choose 3)*η := by
  induction xs with
  | nil =>
    have h : F (step r x) = p := by unfold step; split <;> simp [E.reverse, E.flat]
    simp [diff,D,word,avg,orient,E.reverse,E.dark,h]
  | cons y xs ih =>
    specialize ih (by simp only [List.length_cons] at hl; omega)
    rw [diff_cons (diff r x (avg F)),row_cons,List.length_cons,Nat.choose_succ_succ,Nat.choose_succ_succ,
      Nat.choose_one_right]
    push_cast
    have h := abs_le.mp (E.pairs x y xs (by simpa using hl))
    rw [abs_le] at ih ⊢
    constructor <;> linarith

/-- At most four experimental words, regardless of the length of the list. -/
theorem Experiment.signed_counts (xs : List (X × Bool))
    (hl : xs.length ≤ m + 4) :
    |avg F (word r xs) - quad (kernel F r p) xs| ≤ cost xs.length * η := by
  induction xs with
  | nil => simp [avg,word,E.dark,cost]
  | cons x xs ih =>
    specialize ih (by simp only [List.length_cons] at hl; omega)
    rw [diff_cons (avg F),quad_cons E.symmetric,E.diag,List.length_cons]
    unfold cost at ih ⊢
    rw [Nat.choose_succ_succ,Nat.choose_succ_succ,Nat.choose_succ_succ,Nat.choose_one_right]
    push_cast
    have h := abs_le.mp (E.singles x xs (by simpa using hl))
    rw [abs_le] at ih ⊢
    constructor <;> linarith

end Distinctions.Probe.Counts
