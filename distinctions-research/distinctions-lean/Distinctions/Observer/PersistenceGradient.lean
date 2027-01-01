module

public import Distinctions.Observer.SeparatedRead
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# The two orders of a pair of exchanges

The position coordinate follows an arbitrary permutation p, for example
one step around a ring. At x the spin labels are permuted by S x. A path
of two steps performs those permutations in order. Partial transposition
in position reverses the spin order in the squared difference form.
-/

noncomputable section
namespace Distinctions.Observer.PersistenceGradient

open Matrix Equiv SeparatedRead FiniteMatrixQuantum
open scoped ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Pull back a wave by a position step and a spin exchange. -/
def move (p : Perm J) (S : J → Perm I) : Joint I J :=
  of fun a b => if b = (S a.2 a.1, p a.2) then 1 else 0

theorem apply_move (p : Perm J) (S : J → Perm I) (U : Joint I J) (a b : I × J) :
    (move p S * U) a b = U (S a.2 a.1, p a.2) b := by
  simp [move,mul_apply,ite_mul]

theorem unitary (p : Perm J) (S : J → Perm I) :
    move p S * (move p S)ᴴ = 1 ∧ (move p S)ᴴ * move p S = 1 := by
  have h : move p S * (move p S)ᴴ = 1 := by
    ext ⟨i,x⟩ ⟨k,y⟩
    rw [apply_move,conjTranspose_apply]
    by_cases he : x = y
    · subst y
      simp [move,Matrix.one_apply]
    · simp [move,Matrix.one_apply,he]
  exact ⟨h,mul_eq_one_comm.mp h⟩

def twice (p : Perm J) (S : J → Perm I) (x : J) : Perm I :=
  (S x).trans (S (p x))

theorem double (p : Perm J) (S : J → Perm I) :
    move p S * move p S = move (p.trans p) (twice p S) := by
  ext i j
  rw [apply_move]
  rfl

omit [Fintype I] [Fintype J] in
theorem pt_move (p : Perm J) (S : J → Perm I) :
    pt (move p S) = (move p (fun x => (S x).symm))ᴴ := by
  ext ⟨i,x⟩ ⟨k,y⟩
  simp [pt,move,Equiv.eq_symm_apply,eq_comm]

variable {T : Type} [Fintype T] [DecidableEq T]

/-- For unitary U this is the squared norm of the difference from U. -/
def energy (U : Op T) : Op T := (1+1) - U - Uᴴ

theorem gram (U : Op T) (hu : Uᴴ * U = 1) :
    energy U = (1-U)ᴴ * (1-U) := by
  simp only [energy,conjTranspose_sub,conjTranspose_one,sub_mul,mul_sub,mul_one,one_mul,hu]
  abel

theorem ceiling (U : Op T) (hu : Uᴴ * U = 1) :
    (4:ℝ) • (1:Op T) - energy U = (1+U)ᴴ * (1+U) := by
  simp only [energy,conjTranspose_add,conjTranspose_one,add_mul,mul_add,mul_one,one_mul,hu]
  module

theorem two_step (U : Op T) (hl : U * Uᴴ = 1) (hr : Uᴴ * U = 1) :
    (4:ℝ) • energy U - energy (U*U) = (energy U)ᴴ * energy U := by
  simp only [energy,conjTranspose_add,conjTranspose_sub,conjTranspose_one,conjTranspose_mul,
    conjTranspose_conjTranspose,add_mul,mul_add,mul_sub,sub_mul,hl,hr,one_mul,mul_one]
  module

omit [Fintype I] [Fintype J] in
theorem turn (p : Perm J) (S : J → Perm I) :
    pt (energy (move p S)) = energy (move p fun x => (S x).symm) := by
  have h := pt_move p S
  have hu : pt ((move p S)ᴴ) = move p (fun x => (S x).symm) := by
    rw [← conjTranspose_conjTranspose (move p (fun x => (S x).symm)),← h]
    rfl
  ext ⟨i,x⟩ ⟨k,y⟩
  have ht : pt (1 : Joint I J) = 1 := by
    ext ⟨i,x⟩ ⟨k,y⟩
    simp [pt, Matrix.one_apply,eq_comm]
  change (pt (1 : Joint I J) _ _ + pt (1 : Joint I J) _ _ -
      pt (move p S) (i,x) (k,y) - pt ((move p S)ᴴ) (i,x) (k,y)) = _
  rw [h,hu,ht]
  simp only [energy,sub_apply,add_apply]
  abel

def first (p : Perm J) (S : J → Perm I) := energy (move p S)
def direct (p : Perm J) (S : J → Perm I) := energy (move (p.trans p) (twice p S))
def reverse (p : Perm J) (S : J → Perm I) :=
  energy (move (p.trans p) fun x => (twice p S x).symm)

omit [Fintype I] [Fintype J] in
theorem preserve (p : Perm J) (S : J → Perm I) (hs : ∀ x, (S x).symm = S x) :
    pt (first p S) = first p S := by rw [first,turn,funext hs]

omit [Fintype I] [Fintype J] in
theorem switch (p : Perm J) (S : J → Perm I) :
    pt (direct p S) = reverse p S := turn _ _

theorem budget (p : Perm J) (S : J → Perm I) :
    ((4:ℝ) • first p S - direct p S).PosSemidef := by
  rw [first,direct,← double,two_step _ (unitary p S).1 (unitary p S).2]
  exact posSemidef_conjTranspose_mul_self _

theorem ppt {ρ : Joint I J} (h : Density ρ) (hp : (pt ρ).PosSemidef)
    (p : Perm J) (S : J → Perm I) (hs : ∀ x, (S x).symm = S x) :
    mean ρ (reverse p S) ≤ 4 * mean ρ (first p S) := by
  have ht : (pt ρ).trace = ρ.trace := rfl
  have hd : Density (pt ρ) := ⟨hp,ht.trans h.normalized⟩
  have hm := hd.nonneg (budget p S)
  rw [mean_sub,mean_smul] at hm
  have ha : mean ρ (reverse p S) = mean (pt ρ) (direct p S) := by
    rw [mean,mean,← pairing ρ,← switch,involution]
  have hb : mean ρ (first p S) = mean (pt ρ) (first p S) := by
    rw [mean,mean,← pairing ρ,preserve p S hs]
  rw [ha,hb]
  exact sub_nonneg.mp hm

end Distinctions.Observer.PersistenceGradient
