module

public import Distinctions.Observer.EncounterLoanFront
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Attaining the binary bound

The two rules differ only on the mixed pair. At a specified
crossing exactly three quarters of complete finite launches trade.
No independence of two consecutive decisions is needed.
-/

namespace Distinctions.Observer.EncounterLoan

def flip (b : Bool) (m : Marks) : Marks :=
  if b then (!m.1,!m.2) else (!m.2,!m.1)

theorem flips (b : Bool) : Function.Involutive (flip b) := by
  rintro ⟨x,y⟩
  cases b <;> cases x <;> cases y <;> rfl

def law (f b : Bool) : Rule where
  step := ⟨flip b,flip b,flips b,flips b⟩
  trade x y := !(x == f && y == f)
  equivariant := by intro x y; cases b <;> rfl
  symmetric := by intro x y; rw [Bool.and_comm]
  miss := ⟨f,f,by simp⟩

theorem rules (f b : Bool) : Normal (law f b) f := by
  constructor
  · intro x y
    simp [law]
  · intro x; cases b <;> rfl
  · cases b
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩

theorem exhaustive {g : Rule} {n : ℕ} (h : Bound g n) :
    ∃ f b, g.step = (law f b).step ∧ g.trade = (law f b).trade := by
  obtain ⟨f,hf⟩ := classify g h
  have ht (b : Bool) : g.trade = (law f b).trade := by
    funext x y
    have e := (hf.failure x y).trans ((rules f b).failure x y).symm
    simpa using e
  rcases hf.mixed with h0|h1
  · refine ⟨f,false,?_,ht _⟩
    apply Equiv.ext
    rintro ⟨x,y⟩
    cases x <;> cases y <;> first | exact hf.diagonal _ | exact h0.1 | exact h0.2
  · refine ⟨f,true,?_,ht _⟩
    apply Equiv.ext
    rintro ⟨x,y⟩
    cases x <;> cases y <;> first | exact hf.diagonal _ | exact h1.1 | exact h1.2

theorem attained (g : Rule) {f : Bool} (hf : Normal g f) (n : ℕ) :
    ∃ w : List Bool, w.length = n ∧ hits g f w = n/2 := by
  match n with
  | 0 => exact ⟨[],rfl,rfl⟩
  | 1 => exact ⟨[f],rfl,by simp [hits,(hf.failure f f).mpr ⟨rfl,rfl⟩]⟩
  | k+2 =>
    obtain ⟨w,hw,hh⟩ := attained g hf k
    have hit : g.trade (!f) (!f) = true := by
      by_contra he
      exact (by cases f <;> decide : (!f) ≠ f) (((hf.failure _ _).mp (Bool.eq_false_iff.mpr he)).1)
    refine ⟨f :: (!f) :: w,by simp [hw],?_⟩
    simp only [hits,(hf.failure f f).mpr ⟨rfl,rfl⟩,hf.diagonal,hit,Bool.not_not,hh,
      Bool.toNat_true,Bool.toNat_false]
    omega

def toggle (u v : Bool) : Marks ≃ Marks where
  toFun m := (m.1 ^^ u,m.2 ^^ v)
  invFun m := (m.1 ^^ u,m.2 ^^ v)
  left_inv := by intro m; simp
  right_inv := by intro m; simp

def bill (g : Rule) (p : Marks) : ℕ := (g.trade p.1 p.2).toNat

theorem four (g : Rule) {f : Bool} (hf : Normal g f) (p : Marks) :
    bill g (toggle false false p) + bill g (toggle false true p) +
    bill g (toggle true false p) + bill g (toggle true true p) = 3 := by
  obtain ⟨e,b,_,ht⟩ := exhaustive (two g hf).1
  rcases p with ⟨x,y⟩
  unfold bill
  rw [ht]
  cases x <;> cases y <;> cases e <;> rfl

open Cut

theorem three_quarters {I J : Type*} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
    (g : Rule) {f : Bool} (hf : Normal g f) (prior : List (I × J)) (i : I) (j : J) :
    4 * (∑ c : Cut I J, bill g (view (advance g.step prior c) i j)) =
      3 * Fintype.card (Cut I J) := by
  let h := fun c : Cut I J => bill g (view c i j)
  have sum (u v : Bool) :
      (∑ c : Cut I J, bill g (toggle u v (view c i j))) = ∑ c, h c := by
    apply Fintype.sum_equiv (cross (toggle u v) i j)
    intro c
    change _ = bill g (view (Cut.set c i j (toggle u v (view c i j))) i j)
    rw [view_set]
  rw [Equiv.sum_comp (advance g.step prior) h]
  have e := congrArg (fun f : Cut I J → ℕ => ∑ c, f c)
    (funext fun c : Cut I J => four g hf (view c i j))
  simp only [Finset.sum_add_distrib,sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at e
  rw [Nat.mul_comm _ 3] at e
  omega

end Distinctions.Observer.EncounterLoan
