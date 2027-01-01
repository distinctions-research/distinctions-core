module

public import Flux

@[expose] public section

/-!
# Waiting rank for a closed time-independent service

Write the waiting projection in an energy basis. Equal energies are
kept together, including every off-diagonal within a degeneracy.
Integer entries have a common scale Q. The normalized mixed-launch
waiting probability is numerator / (d Q²), for waiting rank d.
-/
namespace Waiting
open Seed

variable {I : Type}

structure Entry (I : Type) where
  re : I → I → Int
  im : I → I → Int
  energy : I → Nat
  symm : ∀ i j, re j i = re i j
  skew : ∀ i j, im j i = -im i j

namespace Entry
variable (p : Entry I) (xs : List I)

def diag (i : I) := p.re i i

def realBlock (i j : I) := if p.energy i = p.energy j then p.re i j else 0
def imagBlock (i j : I) := if p.energy i = p.energy j then p.im i j else 0

def term (i j : I) :=
  p.re i j * p.realBlock j i - p.im i j * p.imagBlock j i

theorem square (i j : I) :
    p.term i j = sq (p.realBlock i j) + sq (p.imagBlock i j) := by
  unfold term realBlock imagBlock sq
  rw [p.symm i j,p.skew i j]
  by_cases h : p.energy i = p.energy j
  · simp only [ite_eq_left h,ite_eq_left h.symm,Int.mul_neg]; omega
  · simp [h,Ne.symm h]

def numerator := S xs (fun i => S xs (p.term i))
def coherence := p.numerator xs - Q xs p.diag

theorem pinched :
    p.numerator xs = S xs (fun i => Q xs (p.realBlock i) + Q xs (p.imagBlock i)) := by
  have f (i : I) : p.term i = fun j => sq (p.realBlock i j) + sq (p.imagBlock i j) :=
    funext (p.square i)
  unfold numerator
  simp only [f,sum_add,Q]

theorem nonneg (i : I) : 0 ≤ S xs (p.term i) := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons j ys ih =>
    rw [sum_cons,p.square]; exact Int.add_nonneg (Int.add_nonneg (sq_nn _) (sq_nn _)) ih

theorem row (i : I) (hi : i ∈ xs) : sq (p.diag i) ≤ S xs (p.term i) := by
  induction xs with
  | nil => simp at hi
  | cons j ys ih =>
    rw [sum_cons,p.square]
    rcases List.mem_cons.mp hi with eq|t
    · subst j
      have := p.nonneg ys i
      have e := sq_nn (p.imagBlock i i)
      rw [realBlock,ite_eq_left rfl]; unfold diag; omega
    · have := ih t
      have a := sq_nn (p.realBlock i j)
      have b := sq_nn (p.imagBlock i j)
      omega

theorem coherence_nonneg : 0 ≤ p.coherence xs := by
  have k : Q xs p.diag ≤ p.numerator xs := sum_le xs (p.row xs)
  unfold coherence; omega

/-- The deficit is strict when the time average retains off-diagonal
    weight in a degenerate block. Entries are indexed once per state. -/
theorem rank_price (d scale : Int) (trace : S xs p.diag = d*scale) :
    sq (d*scale) + (xs.length:Int)*p.coherence xs ≤
      (xs.length:Int)*p.numerator xs := by
  have k := Seed.cs xs (fun _ => 1) p.diag
  have r : Q xs (fun _ => 1) = (xs.length:Int) := by
    unfold Q sq
    rw [sum_const,Int.one_mul,Int.mul_one]
  rw [r] at k
  have b : pair xs (fun _ => 1) p.diag = d*scale := by
    simpa only [pair,Int.one_mul] using trace
  rw [b] at k
  simp only [coherence,Int.mul_sub]
  omega

theorem rank_bound (d scale : Int) (trace : S xs p.diag = d*scale) :
    d * (d * sq scale) ≤ (xs.length:Int)*p.numerator xs := by
  have h := p.rank_price xs d scale trace
  have k := Int.mul_nonneg (show 0 ≤ (xs.length:Int) by omega) (p.coherence_nonneg xs)
  rw [product_sq, show sq d = d*d from rfl, Int.mul_assoc d] at h
  omega


/-- For each orthogonal launch, store its waiting probability scaled
    by scale². The sum equals the mixed-launch trace numerator. -/
theorem some_launch (scale : Int) (launches : List Int)
    (pos : 0 < launches.length)
    (trace : S xs p.diag = (launches.length : Int)*scale)
    (mean : S launches id = p.numerator xs) :
    ∃ w ∈ launches, (launches.length:Int)*sq scale ≤ (xs.length:Int)*w := by
  apply Classical.byContradiction
  intro avoid
  let D := (xs.length:Int)
  let d := (launches.length:Int)
  have ht := sum_le launches (f:=fun w => D*id w + 1) (g:=fun _ => d*sq scale) (by
    intro w hw
    have q : ¬ d*sq scale ≤ D*w := fun h => avoid ⟨w,hw,h⟩
    simp only [id_eq]; omega)
  rw [sum_add,sum_mul,mean,sum_const,sum_const,Int.mul_one] at ht
  have k := p.rank_bound xs _ _ trace
  unfold D d at ht
  omega

end Entry
end Waiting
