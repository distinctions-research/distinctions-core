module

public import Std

@[expose] public section

/-!
Inspection in common integral units. M is total mass, P the mass of
unlike exits. E and O are squared even and odd components. The trace
identity and the reduction to real skew planes are proved on paper.
-/
namespace ContinuationBound

structure Inspection (M P E O : Int) : Prop where
  mass : 0 < M
  even : 0 ≤ E
  odd : 0 ≤ O
  contraction : E+O ≤ M
  signs : M-2*P = E-O

variable {M P E O : Int}

theorem deficit (h : Inspection M P E O) : 2*(M-P) = (M-E-O)+2*E := by
  have := h.signs
  omega

theorem advantage (h : Inspection M P E O) : M < 2*P ↔ E < O := by
  have := h.signs
  omega

theorem perfect (h : Inspection M P E O) : P=M ↔ E=0 ∧ O=M := by
  have := h.signs
  have := h.contraction
  have := h.even
  omega

theorem plane {a d : Int} (ha : 0 ≤ a) (hd : a ≤ d) :
    (d-a)*(d-a) ≤ d*d-a*a := by
  have h := Int.mul_nonneg ha (show 0 ≤ d-a by omega)
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm d a] at *
  omega

def radial (d : Int) : List Int → Int
  | [] => 0
  | a::l => 2*((d-a)*(d-a)) + radial d l

def energy : List Int → Int
  | [] => 0
  | a::l => 2*(a*a) + energy l

theorem plane_sum (d : Int) (l : List Int) (hl : ∀ a ∈ l, 0 ≤ a ∧ a ≤ d) :
    radial d l + energy l ≤ 2*(l.length : Int)*(d*d) := by
  induction l with
  | nil => simp [radial, energy]
  | cons a l ih =>
    have aux := hl a (by simp)
    have := plane aux.1 aux.2
    specialize ih (fun x hx => hl x (by simp [hx]))
    simp only [radial, energy, List.length_cons, Int.natCast_add, Int.natCast_one,
      Int.mul_add, Int.mul_one, Int.add_mul]
    omega

theorem stability (h : Inspection M P E O) (d spare : Int) (l : List Int)
    (hl : ∀ a ∈ l, 0 ≤ a ∧ a ≤ d)
    (hm : M=2*(l.length : Int)*(d*d)+spare) (ho : O=energy l) :
    E + radial d l + spare ≤ 2*(M-P) := by
  have := plane_sum d l hl
  have := h.signs
  omega

theorem ceiling (h : Inspection M P E O) (spare : Int) (unused : O+spare ≤ M) :
    2*P ≤ 2*M-spare := by
  have := h.signs
  have := h.even
  omega

theorem odd_example : Inspection 6 5 0 4 ∧ 6 < 2*5 ∧ (5:Int) ≠ 6 := by
  exact ⟨⟨by decide,by decide,by decide,by decide,by decide⟩,by decide,by decide⟩

end ContinuationBound
