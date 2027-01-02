module

public import Std

@[expose] public section

/-! The lower bound from distinct observable poles. The input identity
is equality of rational responses after clearing denominators. -/
namespace ReturnHome17.Count
open Lean.Grind
set_option maxHeartbeats 1000000

variable {K : Type} [Field K]

def den (t : K) : List K → K
  | [] => 1
  | a :: xs => (a+t)*den t xs

def num (r : K → K) (t : K) : List K → K
  | [] => 0
  | a :: xs => r a*den t xs+(a+t)*num r t xs

def full (r : K → K) (a b t : K) (xs : List K) :=
  (a+b*t)*den t xs - num r t xs

theorem hit (x : K) (xs : List K) : den (-x) xs=0 ↔ x ∈ xs := by
  induction xs with
  | nil => simp only [den,List.not_mem_nil]; grind
  | cons a xs ih =>
    rw [den,List.mem_cons]
    grind

theorem visible (x : K) (xs : List K) (r : K → K)
    (hd : xs.Nodup) (pos : r x ≠ 0) (hx : x ∈ xs) : num r (-x) xs ≠ 0 := by
  induction xs with
  | nil => exact absurd hx (List.not_mem_nil)
  | cons a xs ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp hd
    rw [num]
    rcases List.mem_cons.mp hx with eq | inside
    · subst a
      have nz : den (-x) xs ≠ 0 := fun h => ne ((hit x xs).mp h)
      grind
    · have e : x ≠ a := by intro h; rw [← h] at ne; exact ne inside
      have p := (hit x xs).mpr inside
      have q := ih nd inside
      grind

theorem active (x : K) (xs : List K) (r : K → K) (a b : K)
    (hd : xs.Nodup) (pos : r x ≠ 0) (hx : x ∈ xs) :
    full r a b (-x) xs ≠ 0 := by
  have e := visible x xs r hd pos hx
  unfold full
  rw [(hit x xs).mpr hx]
  grind

theorem subset (xs ys : List K) (r s : K → K) (a b c d : K)
    (hd : xs.Nodup) (pos : ∀ x ∈ xs, r x ≠ 0)
    (eq : ∀ t, full r a b t xs*den t ys=full s c d t ys*den t xs) :
    xs ⊆ ys := by
  intro x hx
  have e := active x xs r a b hd (pos x hx) hx
  have z := eq (-x)
  rw [(hit x xs).mpr hx] at z
  apply (hit x ys).mp
  grind

theorem lower (xs ys : List K) (r s : K → K) (a b c d : K)
    (hd : xs.Nodup) (pos : ∀ x ∈ xs, r x ≠ 0)
    (eq : ∀ t, full r a b t xs*den t ys=full s c d t ys*den t xs) :
    xs.length ≤ ys.length :=
  hd.length_le_of_subset (subset xs ys r s a b c d hd pos eq)

theorem same_support (xs ys : List K) (r s : K → K) (a b c d : K)
    (hd : xs.Nodup) (pos : ∀ x ∈ xs, r x ≠ 0)
    (he : ys.Nodup) (ok : ∀ y ∈ ys, s y ≠ 0)
    (eq : ∀ t, full r a b t xs*den t ys=full s c d t ys*den t xs) :
    xs.length=ys.length ∧ (∀ x, x ∈ xs ↔ x ∈ ys) := by
  have fg := subset xs ys r s a b c d hd pos eq
  have gf := subset ys xs s r c d a b he ok (fun t => (eq t).symm)
  exact ⟨Nat.le_antisymm (hd.length_le_of_subset fg) (he.length_le_of_subset gf),
    fun _ => ⟨fun e => fg e, fun e => gf e⟩⟩

/-- An unreduced symmetric tridiagonal recurrence. Nonzero squared
couplings prohibit two consecutive zero principal minors at the same t. -/
theorem chain (t : K) (a b p : Nat → K) (n : Nat)
    (h : p 0=1) (hn : ∀ j, b j ≠ 0)
    (rec : ∀ j, p (j+2)=(a j+t)*p (j+1)-b j^2*p j) :
    p n ≠ 0 ∨ p (n+1) ≠ 0 := by
  induction n with
  | zero => left; grind
  | succ k ih =>
    by_cases z : p (k+1)=0
    · right
      have e := ih.resolve_right (fun u => u z)
      have w := hn k
      rw [rec k,z]
      grind
    · exact Or.inl z

#print axioms hit
#print axioms visible
#print axioms active
#print axioms subset
#print axioms lower
#print axioms same_support
#print axioms chain
end ReturnHome17.Count
