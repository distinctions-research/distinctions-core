module

public import Distinctions.Observer.FirstCorner

@[expose] public section

/-!
# Squared mass seen by the reset tests

Seven entries require one product each. Six others are differences
of two products. The final diagonal is a sum of three signed terms.
The bound is attained simultaneously on the fourteen entries if
only the sixteen product inequalities are imposed.
-/

noncomputable section
namespace Distinctions.Observer.FirstCorner

open Matrix

def mass (M : Box) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

def outside (M : Box) : ℝ := mass M - ‖M zz oo‖^2 - ‖M oo zz‖^2

private theorem two {r : ℝ} {x y : ℂ} (h : ‖x+y‖ ≤ r) (hx : ‖x‖ ≤ r) :
    ‖y‖ ≤ 2*r := by
  have ht := norm_sub_le (x+y) x
  rw [add_sub_cancel_left] at ht
  linarith

private theorem toSquare {x : ℂ} {a : ℝ} (h : ‖x‖ ≤ a) :
    ‖x‖^2 ≤ a^2 := pow_le_pow_left₀ (norm_nonneg _) h 2

theorem last_diagonal {M : Box} {r : ℝ} (h : Probes M r) :
    ‖M oo oo‖ ≤ 3*r := by
  rw [diagonal M]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) (h false false).2.2.1).trans ?_
  linarith only [(h true true).1,(h false false).2.1]

theorem envelope {M : Box} {r : ℝ} (h : Probes M r) :
    outside M ≤ 40*r^2 := by
  have ht := toSquare (last_diagonal h)
  obtain ⟨a,b,c,_⟩ := (entries _ _).mp h false false
  obtain ⟨d,e,f,g⟩ := (entries _ _).mp h false true
  obtain ⟨i,j,k,l⟩ := (entries _ _).mp h true false
  obtain ⟨_,_,m,n⟩ := (entries _ _).mp h true true
  unfold outside mass zz oo
  unfold oo at ht
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  linarith only [ht,toSquare c,toSquare f,toSquare g,toSquare k,toSquare l,toSquare m,toSquare n,
    toSquare (two a c),toSquare (two b c),toSquare (two d g),toSquare (two e f),
    toSquare (two i k),toSquare (two j l)]

theorem visible {M : Box} {e : ℝ} (he : 0 ≤ e) (h : Probes M (2*Real.sqrt e)) :
    outside M ≤ 160*e := by
  refine (envelope h).trans ?_
  rw [mul_pow,Real.sq_sqrt he]
  linarith

/-- One matrix maximizes every visible entry. This witness only
addresses the reset tests. It need not arise from a private write. -/
def witness : Box := of fun x y =>
  if x = zz ∧ y = oo ∨ x = oo ∧ y = zz then 0
  else if x = oo ∧ y = oo then 3
  else if x = zz ∨ y = zz ∨ x = zo ∧ y = oz ∨ x = oz ∧ y = zo then 1
  else -2

theorem sharp : Probes witness 1 ∧ outside witness = 40 ∧ ‖witness oo oo‖ = 3 := by
  constructor
  · rw [entries]
    intro i j
    cases i <;> cases j <;>
      norm_num [witness,zz,zo,oz,oo,← Complex.ofReal_one,← Complex.ofReal_ofNat,
        ← Complex.ofReal_neg,← Complex.ofReal_add,Complex.norm_real]
  · norm_num [outside,mass,Fintype.sum_prod_type,Fintype.sum_bool,witness,zz,zo,oz,oo]

end Distinctions.Observer.FirstCorner
