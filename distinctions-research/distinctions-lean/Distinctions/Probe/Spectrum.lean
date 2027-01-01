module

public import Distinctions.Probe.Roots
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! # Rank at most four forces one active frequency on even powers -/
noncomputable section
namespace Distinctions.Probe.Modes
open Set

private theorem reciprocal {f : Seq} (hf : Bounded f) {i : ℤ} (hi : delta f i ≠ 0)
    {a b : ℝ} (h : ∀ j, delta f (j+2) = b*delta f (j+1)-a*delta f j) :
    a = 1 ∧ b^2 < 4 := by
  have hneg : b^2 < 4*a := by
    by_contra! hn
    let r := (b+Real.sqrt (b^2-4*a))/2
    have hr : r*(b-r)=a := by
      unfold r
      linarith only [Real.sq_sqrt (sub_nonneg.mpr hn)]
    let g : Seq := fun j => f (j+1) - r*f j
    have hg : Bounded g := (hf.shift _).sub (hf.scale _)
    have he (j) : delta g j = delta f (j+1) - r*delta f j := by
      unfold delta g
      rw [show j+2+1=j+1+2 by omega]; ring
    have hk : ∀ j, delta g j = 0 := by
      apply no_real (r := b-r) hg
      intro j
      rw [he,he,show j+1+1=j+2 by omega,h]
      linear_combination (delta f j)*hr
    apply hi
    exact no_real hf (fun j => sub_eq_zero.mp ((he j).symm.trans (hk j))) i
  have ha : 0 < a := by nlinarith
  let u := delta f
  let W : Seq := fun j => u (j+1)*u (j+1)-u j*u (j+2)
  have hu : Bounded u := hf.delta
  have hw : Bounded W := ((hu.shift 1).mul (hu.shift 1)).sub (hu.mul (hu.shift 2))
  have hw' : 0 < W i := by
    have hpos := mul_pos (sub_pos.mpr hneg) (sq_pos_of_ne_zero hi)
    dsimp [W,u]
    rw [h i]
    linarith only [hpos,sq_nonneg (2*delta f (i+1)-b*delta f i)]
  have hr : ∀ j, W (j+1) = a * W j := by
    intro j
    unfold W u
    rw [h (j+1),show j+1+1=j+2 by omega,h j]
    ring
  have h1 := ratio_unit hw hr hw'.ne'
  rw [abs_of_pos ha] at h1
  exact ⟨h1,by simpa [h1] using hneg⟩

/-- A dependence over five consecutive columns suffices. A rank bound on
the full array is one way to produce this dependence. -/
def FiveRelation {X : Type*} (A : X → Seq) :=
  ∃ a b c d e : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0) ∧
    ∀ x j, a*A x j+b*A x (j+1)+c*A x (j+2)+d*A x (j+3)+e*A x (j+4)=0

/-- Only the span of the insertion columns needs to be finite. -/
def RankFour {X : Type*} (A : X → Seq) :=
  ∃ V : Submodule ℝ (X → ℝ), Module.Finite ℝ V ∧ Module.finrank ℝ V ≤ 4 ∧
    ∀ j, (fun x => A x j) ∈ V

variable {X : Type*} {A : X → Seq}

theorem RankFour.relation (h : RankFour A)
    (shift : ∀ j : ℤ, ∀ x, ∃ y, ∀ k : ℤ, A x (j+k) = A y k) : FiveRelation A := by
  obtain ⟨V,hfin,hd,hV⟩ := h
  let v : Fin 5 → V := fun i => ⟨_,hV i.val⟩
  have hn : ¬LinearIndependent ℝ v := by
    intro hl
    have hu := hl.fintype_card_le_finrank
    rw [Fintype.card_fin] at hu
    omega
  obtain ⟨c,he,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨c 0,c 1,c 2,c 3,c 4,?_,?_⟩
  · fin_cases i <;> simp_all only [Fin.zero_eta,Fin.mk_one] <;> tauto
  intro x j
  obtain ⟨y,hy⟩ := shift j x
  have ht := congrArg (fun p : V => (p : X → ℝ) y) he
  simp [Fin.sum_univ_succ,v] at ht
  rw [← add_zero j,hy]
  simp only [add_zero,hy]
  linarith only [ht]

theorem one_frequency (hb : ∀ x, Bounded (A x)) (hr : FiveRelation A)
    {w : X} (hn : ∀ j, 0 ≤ A w j) (hp : ∃ j, 0 < A w j)
    {i : ℤ} (hi : delta (A w) i ≠ 0) :
    ∃ t : ℝ, t^2 < 4 ∧ ∀ x j,
      delta (A x) (j+2) = t * delta (A x) (j+1) - delta (A x) j := by
  obtain ⟨a,b,c,d,e,hne,hr⟩ := hr
  have hc := constant_mode (hb w) hn hp (hr w)
  have hne' : b+c+d+e ≠ 0 ∨ c+d+e ≠ 0 ∨ d+e ≠ 0 ∨ e ≠ 0 := by
    by_contra! h0
    rcases hne with h|h|h|h|h <;> apply h <;> linarith
  have hrel (x) : rel (b+c+d+e) (c+d+e) (d+e) e (A x) := by
    intro j
    have h := hr x (j+1)
    rw [show j+1+1=j+2 by omega,show j+1+2=j+3 by omega,
      show j+1+3=j+4 by omega,show j+1+4=j+5 by omega] at h
    unfold delta
    rw [show j+1+2=j+3 by omega,show j+2+2=j+4 by omega,show j+3+2=j+5 by omega]
    linear_combination (hr x j) + h - (A x j + A x (j+1))*hc
  obtain ⟨u,v,z,hz,h⟩ := remove_cubic hne'
  have hh x := h _ (hb x) (hrel x)
  have hz' : z ≠ 0 := by
    intro he
    have h0 := hh w
    simp only [he,zero_mul,add_zero] at h0
    by_cases hv : v = 0
    · have h1 : u ≠ 0 := by tauto
      exact (mul_ne_zero h1 hi) (by simpa only [hv,zero_mul,add_zero] using h0 i)
    apply hi
    refine no_real (r := -u/v) (hb w) ?_ i
    intro j
    field_simp
    linarith only [h0 j]
  have hQ (x j) : delta (A x) (j+2) = (-v/z)*delta (A x) (j+1)-(u/z)*delta (A x) j := by
    field_simp
    linear_combination z * (hh x j)
  obtain ⟨hu,ht⟩ := reciprocal (hb w) hi (hQ w)
  exact ⟨_,ht,fun x j => by simpa only [hu,one_mul] using hQ x j⟩

end Distinctions.Probe.Modes
