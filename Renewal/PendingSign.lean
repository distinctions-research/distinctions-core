module

public import Lifetime

@[expose] public section

/-!
# Which pending records support a continuing edit?

Write M for the squared norm of the identity, B for the difference
of the two effects, and C for its reversal. Use real coordinates
after clearing denominators. In the endpoint pairing model, the
numerator of the continuation probability is M - ⟨B,C⟩ over 2M.
The pairing law, reversal isometry and norm bound are inputs.
In classical coordinates, repeated labels implement rational mass.
-/
namespace PendingSign
open Seed
variable {V : Type} {xs : List V} {B C : V → Int} {M : Int}

def hits (xs : List V) (M : Int) (B C : V → Int) := M - pair xs B C

theorem deficit (M : Int) (iso : Q xs C = Q xs B) :
    2*(2*M - hits xs M B C) =
      2*(M - Q xs B) + Q xs (fun x => B x + C x) := by
  rw [Q_add, iso, hits]
  omega

theorem zero_norm {f : V → Int} :
    Q xs f = 0 ↔ ∀ x ∈ xs, f x = 0 := by
  induction xs with
  | nil => simp [Q,S]
  | cons x xs ih =>
    have e : Q (x::xs) f = sq (f x) + Q xs f := sum_cons _ _ _
    rw [e]
    constructor
    · intro h
      have u := sq_nn (f x)
      have v := Q_nn xs f
      have k : sq (f x) = 0 := by omega
      have z : f x = 0 := by
        have i := Int.mul_eq_zero.mp k
        exact i.elim id id
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact z
      · exact ih.mp (by omega) y hy
    · intro h
      rw [h x List.mem_cons_self, ih.mpr (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      decide

theorem perfect (iso : Q xs C = Q xs B) (bound : Q xs B ≤ M) :
    hits xs M B C = 2*M ↔
      Q xs B = M ∧ ∀ x ∈ xs, C x = -B x := by
  have h := deficit M iso
  have u := Q_nn xs (fun x => B x + C x)
  have eq : Q xs (fun x => B x + C x) = 0 ↔ ∀ x ∈ xs, C x = -B x := by
    rw [zero_norm]
    constructor <;> intro a x hx <;> specialize a x hx <;> omega
  rw [← eq]
  omega

/-- The two effects are doubled to keep their coordinates integral. -/
theorem orthogonal (one : V → Int) (mass : Q xs one = M)
    (iso : Q xs C = Q xs B) (bound : Q xs B ≤ M)
    (ok : hits xs M B C = 2*M) :
    pair xs (fun x => one x + B x) (fun x => one x - B x) = 0 := by
  have a := ((perfect iso bound).mp ok).1
  have e : (fun x => (one x + B x)*(one x - B x)) =
      fun x => sq (one x) - sq (B x) := by
    funext x
    simp only [sq,Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_comm]
    omega
  rw [pair,e,sum_sub]
  exact Int.sub_eq_zero_of_eq (mass.trans a.symm)

/-- If the reversal-odd part vanishes on one basis column, and each
other column has squared norm at most L, the score loses at least
L out of 2M. The kernel witness is external to this lemma. -/
theorem missing_column (L : Int) (iso : Q xs C = Q xs B)
    (odd : Q xs (fun x => B x - C x) ≤ 4*(M-L)) :
    hits xs M B C ≤ 2*M-L := by
  rw [Q_sub,iso] at odd
  have h := Q_nn xs (fun x => B x + C x)
  rw [Q_add,iso] at h
  unfold hits
  omega

end PendingSign
