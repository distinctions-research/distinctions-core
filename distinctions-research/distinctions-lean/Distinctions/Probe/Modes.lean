module

public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# Real recurrences for repeated insertions

One Local Probe §22C. We work directly with two-sided bounded histories,
avoiding a spectral decomposition of the shift on a normed space.
-/

noncomputable section
namespace Distinctions.Probe.Modes
open Filter Topology Set

abbrev Seq := ℤ → ℝ
def Bounded (f : Seq) := ∃ M : ℝ, ∀ j, |f j| ≤ M
def delta (f : Seq) (j : ℤ) := f (j+2) - f j

variable {f g : Seq}

theorem Bounded.shift (hf : Bounded f) (k : ℤ) : Bounded (fun j => f (j+k)) := by
  obtain ⟨M,h⟩ := hf
  exact ⟨M, fun j => h _⟩

theorem Bounded.scale (hf : Bounded f) (r : ℝ) : Bounded (fun j => r*f j) := by
  obtain ⟨M,h⟩ := hf
  exact ⟨|r| * M, fun j => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (h j) (abs_nonneg _))⟩

theorem Bounded.add (hf : Bounded f) (hg : Bounded g) : Bounded (fun j => f j + g j) := by
  obtain ⟨M,h⟩ := hf
  obtain ⟨N,k⟩ := hg
  exact ⟨M+N, fun j => (abs_add_le _ _).trans (add_le_add (h j) (k j))⟩

theorem Bounded.sub (hf : Bounded f) (hg : Bounded g) : Bounded (fun j => f j - g j) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem Bounded.delta (hf : Bounded f) : Bounded (Modes.delta f) := (hf.shift 2).sub hf

theorem Bounded.mul (hf : Bounded f) (hg : Bounded g) : Bounded (fun j => f j * g j) := by
  obtain ⟨M,h⟩ := hf
  obtain ⟨N,k⟩ := hg
  exact ⟨M*N, fun j => (abs_mul _ _).trans_le (mul_le_mul (h j) (k j)
    (abs_nonneg _) ((abs_nonneg _).trans (h j)))⟩

theorem Bounded.above (hf : Bounded f) : BddAbove (range f) := by
  obtain ⟨M,h⟩ := hf
  exact ⟨M, by rintro _ ⟨j,rfl⟩; exact (abs_le.mp (h j)).2⟩

theorem Bounded.below (hf : Bounded f) : BddBelow (range f) := by
  obtain ⟨M,h⟩ := hf
  exact ⟨-M, by rintro _ ⟨j,rfl⟩; exact (abs_le.mp (h j)).1⟩

/-- A nonzero nonnegative response cannot be a difference of
a bounded linear combination of its translates. -/
private theorem primitive_zero {a b c d : ℝ} (hf : Bounded f) (hn : ∀ j, 0 ≤ f j)
    (h : ∀ j, g j = a*f j + b*f (j+1) + c*f (j+2) + d*f (j+3))
    (he : ∀ j, g (j+1) - g j = f j) (j : ℤ) : f j = 0 := by
  have hg : Bounded g := by
    rw [funext h]
    exact (((hf.scale a).add ((hf.shift 1).scale b)).add ((hf.shift 2).scale c)).add
      ((hf.shift 3).scale d)
  have hm : Monotone g := monotone_int_of_le_succ fun i => sub_nonneg.mp ((he i).symm ▸ hn i : 0 ≤ g (i+1) - g i)
  have zero {l : Filter ℤ} [l.NeBot] {v : ℝ} (hv : Tendsto g l (𝓝 v))
      (hs : ∀ k : ℤ, Tendsto (fun i => i+k) l l) : v = 0 := by
    have hx : Tendsto f l (𝓝 0) := by
      have ht := (hv.comp (hs 1)).sub hv
      simpa only [Function.comp_apply,he,sub_self] using ht
    have ht := (((hx.const_mul a).add ((hx.comp (hs 1)).const_mul b)).add
      ((hx.comp (hs 2)).const_mul c)).add ((hx.comp (hs 3)).const_mul d)
    apply tendsto_nhds_unique hv
    simpa only [Function.comp_apply, ← h, mul_zero, add_zero] using ht
  have hu := zero (tendsto_atTop_ciSup hm hg.above) (fun k => tendsto_atTop_add_const_right _ k tendsto_id)
  have hl := zero (tendsto_atBot_ciInf hm hg.below) (fun k => tendsto_atBot_add_const_right _ k tendsto_id)
  linarith only [hu,hl,le_ciSup hg.above (j+1),ciInf_le hg.below j,he j,hn j]

theorem constant_mode {a b c d e : ℝ} (hf : Bounded f) (hn : ∀ j, 0 ≤ f j)
    (hp : ∃ j, 0 < f j)
    (h : ∀ j, a*f j+b*f (j+1)+c*f (j+2)+d*f (j+3)+e*f (j+4)=0) :
    a+b+c+d+e = 0 := by
  by_contra hx
  let z := a+b+c+d+e
  let g : Seq := fun j => (-(b+c+d+e)/z)*f j + (-(c+d+e)/z)*f (j+1) +
    (-(d+e)/z)*f (j+2) + (-e/z)*f (j+3)
  obtain ⟨j,hj⟩ := hp
  apply hj.ne'
  apply primitive_zero (g := g) hf hn (fun _ => rfl) _ j
  intro i
  dsimp [g,z]
  rw [show i+1+1=i+2 by omega,show i+1+2=i+3 by omega,show i+1+3=i+4 by omega]
  field_simp
  linear_combination -(h i)

end Distinctions.Probe.Modes
