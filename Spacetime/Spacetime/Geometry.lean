module

public import Std

@[expose] public section

namespace Next.Geometry
variable {I : Type}
def linked (e : I → I → Prop) (x a b : I) : Prop :=
  (e x a ∧ e x b) ∨ (e x a ∧ e a b) ∨ (e x b ∧ e a b)
def atMostTwo (e : I → I → Prop) :=
  ∀ v i j k, e v i → e v j → e v k → i = j ∨ i = k ∨ j = k
def noSquare (e : I → I → Prop) :=
  ∀ x y a b, x ≠ y → a ≠ b → e x a → e x b → e y a → e y b → False

/-- Connecting both triples through a common pair in a simple ring
larger than four forces the pair to be the center of a length-three path. -/
theorem straight {e : I → I → Prop}
    (sym : ∀ u v, e u v → e v u)
    (deg : atMostTwo e) (sq : noSquare e)
    {x y a b : I} (xy : x ≠ y) (ab : a ≠ b)
    (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b)
    (p : linked e x a b) (q : linked e y a b) :
    e a b ∧ ((e x a ∧ e y b) ∨ (e x b ∧ e y a)) := by
  have mid : e a b := by
    apply Classical.byContradiction
    intro wrong
    have bad := sq x y a b xy ab
    simp only [linked] at p q
    grind
  have exA : ¬ (e x a ∧ e y a) := by
    rintro ⟨u,v⟩
    have same := deg a x y b (sym x a u) (sym y a v) mid
    grind
  have exB : ¬ (e x b ∧ e y b) := by
    rintro ⟨u,v⟩
    have same := deg b x y a (sym x b u) (sym y b v) (sym a b mid)
    grind
  simp only [linked] at p q
  grind

/-- Integer lift of a recurrent walk in one orientation. -/
theorem trapped (n t : Nat) : (3*t % (3*n)) % 3 = 0 := by
  rw [Nat.mul_mod_mul_left]
  omega

theorem visits (n j : Nat) (_pos : 0 < n) (r : n % 3 ≠ 0) (lt : j < n) :
    ∃ t : Nat, t < n ∧ 3*t % n = j := by
  have b : ∃ k : Nat, k < 3 ∧ (j+n*k) % 3 = 0 := by
    by_cases z : j%3 = 0
    · exact ⟨0,by decide, by simpa using z⟩
    by_cases s : (j+n)%3 = 0
    · exact ⟨1,by decide, by simpa using s⟩
    have h₁ : j%3 = 1 ∨ j%3 = 2 := by omega
    have h₂ : n%3 = 1 ∨ n%3 = 2 := by omega
    rcases h₁ with h|h <;> rcases h₂ with u|u <;> exact ⟨2,by decide,by omega⟩
  obtain ⟨k,hk,div⟩ := b
  have bound : j+n*k < 3*n := by
    have m := Nat.mul_le_mul_left n (show k ≤ 2 by omega)
    omega
  have ident : 3*((j+n*k)/3) = j+n*k := by omega
  refine ⟨(j+n*k)/3, by omega, ?_⟩
  rw [ident, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
#print axioms straight
#print axioms trapped
#print axioms visits
end Next.Geometry
