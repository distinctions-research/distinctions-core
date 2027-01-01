module

public import Distinctions.Comparison.Orthogonal

@[expose] public section

/-!
# Reconstructing the real inner product on a cyclic span

Represent each history by its kernel column. The span of those columns
already identifies the null combinations. Finite positive semidefiniteness
gives a definite real inner product on this concrete vector space.
-/

noncomputable section
universe u
namespace Distinctions.Comparison
open Finset

variable {G : Type u} [Group G] {f : G → ℝ}

/-- The finite positive-kernel condition. An index type in the universe
of G suffices, since a finitely supported combination uses a subtype of G. -/
def PositiveKernel (f : G → ℝ) : Prop :=
  ∀ (ι : Type u) [Fintype ι] (g : ι → G), Positive (kernel f g)

namespace Cyclic

variable (f)
def col (g x : G) := f (x⁻¹ * g)

def space := Submodule.span ℝ (Set.range (col f))

def v (g : G) : space f := ⟨col f g,Submodule.subset_span (Set.mem_range_self _)⟩

def eval (g : G) : space f →ₗ[ℝ] ℝ where
  toFun x := x.val g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem expansion (x : space f) :
    ∃ (ι : Type u) (_ : Fintype ι) (g : ι → G) (c : ι → ℝ), x = ∑ i, c i • v f (g i) := by
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp x.property
  refine ⟨↥a.support,inferInstance,Subtype.val,fun i => a i,?_⟩
  apply Subtype.ext
  rw [Submodule.coe_sum]
  unfold Finsupp.sum at ha
  rw [sum_subtype a.support (p := fun x => x ∈ a.support) (fun _ => Iff.rfl)] at ha
  exact ha.symm

variable {f} (h : PositiveKernel f)
include h

theorem symm (i j : G) : eval f i (v f j) = eval f j (v f i) := by
  classical
  let g : ↥({i,j} : Finset G) → G := Subtype.val
  exact (h _ g).symm ⟨i,by simp⟩ ⟨j,by simp⟩

theorem row_exists (x : space f) :
    ∃ l : space f →ₗ[ℝ] ℝ, ∀ g, l (v f g) = eval f g x := by
  obtain ⟨ι,_,g,c,rfl⟩ := expansion f x
  refine ⟨∑ i, c i • eval f (g i),?_⟩
  intro j
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  exact sum_congr rfl fun i _ => congrArg (c i • ·) (symm h (g i) j)

def row (h : PositiveKernel f) (x : space f) := (row_exists h x).choose

theorem row_v (x : space f) (g : G) : row h x (v f g) = eval f g x :=
  (row_exists h x).choose_spec _

theorem linear_combination (x y : space f) (r : ℝ) :
    row h (x + r • y) = row h x + r • row h y := by
  apply LinearMap.ext
  intro z
  obtain ⟨ι,_,g,c,rfl⟩ := expansion f z
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_sum,map_smul,row_v,map_add,
    Finset.smul_sum,← sum_add_distrib,smul_eq_mul]

theorem symmetric (x y : space f) : row h x y = row h y x := by
  obtain ⟨ι,_,g,c,rfl⟩ := expansion f x
  obtain ⟨κ,_,g',d,rfl⟩ := expansion f y
  simp only [map_sum,map_smul,row_v,smul_eq_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [symm h (g' j) (g i)]
  ring

theorem nonneg (x : space f) : 0 ≤ row h x x := by
  obtain ⟨ι,fi,g,c,rfl⟩ := expansion f x
  simp only [map_sum,map_smul,row_v,smul_eq_mul,Finset.mul_sum]
  exact ((h ι g).test c).trans (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    by rw [mul_assoc];rfl))

theorem definite (h₁ : f 1 = 1) (x : space f) (hx : row h x x = 0) : x = 0 := by
  apply Subtype.ext
  funext g
  let t := -(eval f g x)
  have he : row h (v f g) (v f g) = 1 := by
    rw [row_v]
    change f (g⁻¹*g) = 1
    rw [inv_mul_cancel,h₁]
  have hp := nonneg h (x + t • v f g)
  rw [linear_combination,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_add,map_smul,
    map_smul,he,hx,symmetric h (v f g) x,row_v,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hp
  change eval f g x = 0
  unfold t at hp
  nlinarith [sq_nonneg (eval f g x)]

def core (h : PositiveKernel f) (h₁ : f 1 = 1) : InnerProductSpace.Core ℝ (space f) where
  inner x y := row h x y
  conj_inner_symm x y := by simpa using symmetric h y x
  re_inner_nonneg x := nonneg h x
  add_left x y z := by
    change row h (x+y) z = row h x z + row h y z
    rw [symmetric h (x+y),map_add,symmetric h z x,symmetric h z y]
  smul_left x y r := by
    change row h (r • x) y = _ * row h x y
    rw [symmetric h (r • x),map_smul,symmetric h y x]
    simp
  definite := definite h h₁

end Cyclic
end Distinctions.Comparison
