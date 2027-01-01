module

public import Distinctions.Observer.WitnessTurnPopulation

@[expose] public section

/-!
# Matching the two legs by padding on the left

The parity equation determines each new column from its two initial
bits. The second bit controls the far end unless the last date is a
multiple of three. In that case we prepend shorter reflected columns
until the forced-turn argument applies to the enlarged trapezoid.
-/

namespace Distinctions.Observer.WitnessTurn.Route.Trip

abbrev Row := ℕ → Bool

def Adjacent (a b : Row) : Prop :=
  ∀ t, (a t ^^ a (t+1)) = (b t ^^ b (t+1) ^^ b (t+2))

def Strip (e : Field) (k : ℕ) := ∀ j, j < k → Adjacent (e j) (e (j+1))

/-- Match reflected values and clear any unpaired middle bit. -/
structure Mirror (b : Row) (n : ℕ) : Prop where
  pair : ∀ i j, i+j = n → b i = b j
  center : ∀ i, i+i = n → b i = false

def integrate (b : Row) : Row
  | 0 => false
  | t+1 => integrate b t ^^ (b t ^^ b (t+1) ^^ b (t+2))

/-- Integrate a column to its left and choose the additive constant at the middle. -/
theorem prepend {b : Row} {n : ℕ} (h : Mirror b (n+1)) :
    ∃ a, Adjacent a b ∧ Mirror a n := by
  let a : Row := fun t => integrate b t ^^ integrate b (n/2)
  have recu : Adjacent a b := by
    intro t
    unfold a
    rw [show integrate b (t+1) = (integrate b t ^^ (b t ^^ b (t+1) ^^ b (t+2))) from rfl]
    exact (show ∀ x y z : Bool, (x ^^ z ^^ (x ^^ y ^^ z)) = y by decide) _ _ _
  have pairs (i j : ℕ) (eq : i+j = n) (le : i ≤ j) : a i = a j := by
    induction j using Nat.strong_induction_on generalizing i with
    | h j ih =>
      by_cases r : i = j
      · rw [r]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      have left := recu i
      by_cases close : i = k
      · subst k
        rw [h.pair (i+2) i (by omega), h.center (i+1) (by omega)] at left
        exact (show ∀ x y z : Bool, (x ^^ y) = (z ^^ false ^^ z) → x = y by decide) _ _ _ left
      have right := recu k
      rw [h.pair k (i+2) (by omega), h.pair (k+1) (i+1) (by omega),
        h.pair (k+2) i (by omega), ← ih k (by omega) (i+1) (by omega) (by omega)] at right
      exact (show ∀ x y z r s u : Bool, (x ^^ y) = (r ^^ s ^^ u) →
        (y ^^ z) = (u ^^ s ^^ r) → x = z by decide) _ _ _ _ _ _ left right
  refine ⟨a,recu,?_,?_⟩
  · intro i j eq
    rcases le_total i j with le|le
    · exact pairs i j eq le
    · exact (pairs j i (by omega) le).symm
  · intro i eq
    unfold a
    rw [show n / 2 = i by omega, Bool.xor_self]

def Window (e : Field) (n k : ℕ) : Prop := ∀ j, j < k → ∀ t, t < n+j →
  (e j t ^^ e j (t+1)) = (e (j+1) t ^^ e (j+1) (t+1) ^^ e (j+1) (t+2))

/-- At the exceptional lengths the second endpoint is already determined. -/
theorem forced {e : Field} {k n m r : ℕ} (hs : Window e n k) (sym : Mirror (e 0) n)
    (width : k+r = m) (size : n+k = 3*m)
    (paired : ∀ j, j < k → e j 0 = e j (n+j)) :
    e k 0 = e k (n+k) := by
  induction r generalizing e k n with
  | zero =>
    have eq : n = 2*k := by omega
    subst n
    exact legs hs paired
  | succ r ih =>
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨a,ha,ma⟩ := prepend sym
    let f : Field := fun j => Nat.casesOn j a e
    have h : Window f s (k+1) := by
      intro j hj t ht
      cases j with
      | zero => exact ha t
      | succ j => exact hs j (by omega) t (by omega)
    have pair : ∀ j, j < k+1 → f j 0 = f j (s+j) := by
      intro j hj
      cases j with
      | zero => exact ma.pair _ _ (by omega)
      | succ j =>
        rw [show s+(j+1) = s+1+j by omega]
        exact paired j (by omega)
    have eq := ih h ma (by omega) (by omega) pair
    rw [show s+(k+1) = s+1+k by omega] at eq
    exact eq


def follow (a : Row) (x : Bool) : Row
  | 0 => x
  | 1 => false
  | t+2 => a t ^^ a (t+1) ^^ (follow a x t ^^ follow a x (t+1))

def beat (t : ℕ) : Bool := decide (t % 3 ≠ 0)

theorem rhythm (t : ℕ) : (beat t ^^ beat (t+1) ^^ beat (t+2)) = false := by
  have h : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases h with h|h|h
  · rw [beat,beat,beat,h,show (t+1)%3 = 1 by omega,show (t+2)%3 = 2 by omega]
    decide
  · rw [beat,beat,beat,h,show (t+1)%3 = 2 by omega,show (t+2)%3 = 0 by omega]
    decide
  · rw [beat,beat,beat,h,show (t+1)%3 = 0 by omega,show (t+2)%3 = 1 by omega]
    decide

/-- The homogeneous correction 011011… changes the last bit exactly when
the last date is nonzero modulo three. -/
theorem choose_row (a : Row) (x y : Bool) (n : ℕ) :
    ∃ b, Adjacent a b ∧ b 0 = x ∧ (n % 3 ≠ 0 → b n = y) := by
  let b := follow a x
  have h : Adjacent a b := by
    intro t
    change (a t ^^ a (t+1)) = (b t ^^ b (t+1) ^^
      (a t ^^ a (t+1) ^^ (b t ^^ b (t+1))))
    exact (show ∀ r s : Bool, r = (s ^^ (r ^^ s)) by decide) _ _
  by_cases eq : b n = y
  · exact ⟨b,h,rfl,fun _ => eq⟩
  refine ⟨fun t => b t ^^ beat t,?_,?_,?_⟩
  · intro t
    rw [h t]
    exact (show ∀ a b c p q r : Bool, (p ^^ q ^^ r) = false →
      (a ^^ b ^^ c) = (a ^^ p ^^ (b ^^ q) ^^ (c ^^ r)) by decide) _ _ _ _ _ _ (rhythm t)
  · change (x ^^ false) = x
    exact Bool.xor_false _
  · intro nz
    change (b n ^^ beat n) = y
    rw [beat,decide_eq_true nz]
    exact (show ∀ r s : Bool, r ≠ s → (r ^^ true) = s by decide) _ _ eq

/-- The wait, all near bits and every nonresonant far bit can be prescribed. -/
theorem fill (k n : ℕ) (a x y : Row) :
    ∃ e, Strip e k ∧ e 0 = a ∧ ∀ j, 0 < j → j ≤ k →
      e j 0 = x j ∧ ((n+j) % 3 ≠ 0 → e j (n+j) = y j) := by
  choose f h using fun (j : ℕ) (b : Row) => choose_row b (x j) (y j) (n+j)
  let e : Field := Nat.rec a (fun j b => f (j+1) b)
  refine ⟨e, fun j _ => (h (j+1) (e j)).1, rfl, ?_⟩
  rintro (_|j) pos _
  · omega
  · exact (h (j+1) (e j)).2

theorem joined {e : Field} {d : ℕ} (hs : Law e d) (sym : Mirror (e 0) (2*d))
    (regular : ∀ j, 0 < j → j ≤ d → (2*d+j)%3 ≠ 0 → e j 0 = e j (2*d+j)) :
    ∀ j, j ≤ d → e j 0 = e j (2*d+j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro le
    by_cases z : j = 0
    · subst j
      exact sym.pair _ _ (by omega)
    by_cases m : (2*d+j)%3 = 0
    · exact forced (r := (2*d+j)/3 - j) (m := (2*d+j)/3)
        (fun i hi => hs i (by omega)) sym (by omega) (by omega)
        (fun i hi => ih i hi (by omega))
    exact regular j (by omega) le m

def wait (d t : ℕ) : Bool := decide (t = 0 ∨ t = 2*d)

theorem wait_mirror (d : ℕ) (pos : 0 < d) : Mirror (wait d) (2*d) := by
  constructor
  · intro i j eq
    unfold wait
    simp only [decide_eq_decide]
    omega
  · intro i eq
    exact decide_eq_false (by omega)

theorem itinerary (d : ℕ) (pos : 0 < d) : ∃ e, Strip e d ∧ Qualifies e d := by
  let x : Row := fun j => decide (j = d)
  obtain ⟨e,h,first,rest⟩ := fill d (2*d) (wait d) x x
  have same := joined (e := e) (d := d) (fun j hj t _ => h j hj t) (first.symm ▸ wait_mirror d pos) (by
    intro j hj le nz
    exact (rest j hj le).1.trans ((rest j hj le).2 nz).symm)
  refine ⟨e,h,pos,?_,?_,?_,?_,?_,?_⟩
  · rw [← same d le_rfl,(rest d pos le_rfl).1]
    exact decide_eq_true rfl
  · rw [first]
    exact decide_eq_true (Or.inr rfl)
  · rw [first]
    exact decide_eq_true (Or.inl rfl)
  · intro t ht lt
    rw [first]
    exact decide_eq_false (by omega)
  · intro j hj lt
    rw [← same j lt.le,(rest j hj lt.le).1]
    exact decide_eq_false lt.ne
  · intro j hj lt
    rw [(rest j hj lt.le).1]
    exact decide_eq_false lt.ne

end Distinctions.Observer.WitnessTurn.Route.Trip
