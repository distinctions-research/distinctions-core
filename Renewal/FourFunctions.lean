module

public import Std

@[expose] public section

/-!
# A four-functions inequality for sums over subgraphs

Each list entry is an independent choice, with natural weights off and on.
Lists can repeat edges. A face specifies the parts shared by two choices
and the two lists of additional entries. All weights are unnormalized.
-/
namespace HistoryLattice

theorem sum_of_cross {x y z w : Nat} (hx : x ≤ z) (hy : y ≤ z) (hp : x*y ≤ z*w) :
    x+y ≤ z+w := by
  by_cases hz : z = 0
  · omega
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < z)
  have h := Nat.mul_le_mul_right (z-y) hx
  rw [Nat.mul_sub,Nat.mul_sub] at h
  have h₁ := Nat.mul_le_mul_left x hy
  have h₂ := Nat.mul_le_mul_left z hy
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm x z] at *
  omega

theorem two_terms {a b c d r s t u : Nat}
    (aa : a*c ≤ r*t) (ab : a*d ≤ r*u)
    (ba : b*c ≤ r*u) (bb : b*d ≤ s*u) :
    (a+b)*(c+d) ≤ (r+s)*(t+u) := by
  have cross : (a*d)*(b*c) ≤ (r*u)*(s*t) := by
    calc
      _ = (a*c)*(b*d) := by ac_rfl
      _ ≤ (r*t)*(s*u) := Nat.mul_le_mul aa bb
      _ = _ := by ac_rfl
  have h := sum_of_cross ab ba cross
  simp only [Nat.add_mul,Nat.mul_add]
  omega

variable {α : Type}

def Face (a b c d : List α) : Prop := ∃ x y : List α,
    a.Perm (x++c) ∧ b.Perm (y++c) ∧ d.Perm ((x++y)++c)

variable {a b c d : List α}

theorem Face.left (h : Face a b c d) (e : α) : Face (e::a) b c (e::d) := by
  obtain ⟨x,y,u,v,w⟩ := h
  exact ⟨e::x,y,u.cons e,v,w.cons e⟩

theorem Face.right (h : Face a b c d) (e : α) : Face a (e::b) c (e::d) := by
  obtain ⟨x,y,u,v,w⟩ := h
  refine ⟨x,e::y,u,v.cons e,?_⟩
  simp only [List.append_assoc,List.cons_append] at w ⊢
  exact (w.cons e).trans List.perm_middle.symm

theorem Face.both (h : Face a b c d) (e : α) : Face (e::a) (e::b) (e::c) (e::d) := by
  obtain ⟨x,y,u,v,w⟩ := h
  exact ⟨x,y,(u.cons e).trans List.perm_middle.symm,
    (v.cons e).trans List.perm_middle.symm,(w.cons e).trans List.perm_middle.symm⟩

def foldBit (off on : Nat) (e : α) (f : List α → Nat) (l : List α) :=
  off * f l + on * f (e::l)

def partition (off on : Nat) : List α → (List α → Nat) → Nat
  | [], f => f []
  | e::es, f => partition off on es (foldBit off on e f)

theorem scale {a b c d x y : Nat} (h : a*b ≤ c*d) :
    (x*a)*(y*b) ≤ (x*c)*(y*d) := by
  calc
    _ = x*y*(a*b) := by ac_rfl
    _ ≤ x*y*(c*d) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

theorem four (off on : Nat) (es : List α) (f g h k : List α → Nat)
    (sq : ∀ a b c d, Face a b c d → f a * g b ≤ h c * k d) :
    partition off on es f * partition off on es g ≤
    partition off on es h * partition off on es k := by
  induction es generalizing f g h k with
  | nil => exact sq [] [] [] [] ⟨[],[],.refl _,.refl _,.refl _⟩
  | cons e es ih =>
    simp only [partition]
    apply ih
    intro a b c d p
    unfold foldBit
    apply two_terms (scale (sq _ _ _ _ p)) (scale (sq _ _ _ _ (p.right e))) _
      (scale (sq _ _ _ _ (p.both e)))
    calc
      _ = (off*f (e::a)) * (on*g b) := by ac_rfl
      _ ≤ _ := scale (sq _ _ _ _ (p.left e))

end HistoryLattice
