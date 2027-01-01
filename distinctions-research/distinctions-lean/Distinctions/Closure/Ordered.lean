module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Distinctions.Closure
variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable (B : V → V → ℝ)
noncomputable def cost (x y z : V) : ℝ :=
  (B x x + B y y + B z z)/2 + B x y + B x z + B y z

structure Bilin : Prop where
  addL : ∀ a b c, B (a+b) c = B a c + B b c
  addR : ∀ a b c, B a (b+c) = B a b + B a c
  sclL : ∀ (t : ℝ) a b, B (t • a) b = t * B a b
  sclR : ∀ (t : ℝ) a b, B a (t • b) = t * B a b

variable {B}
theorem opposite (h : Bilin B) (x y z : V) :
    cost B x y z + cost B z y x = B (x+y+z) (x+y+z) := by
  simp only [cost,h.addL,h.addR]
  ring

theorem zeroOrder (h : Bilin B) (x y z : V)
    (hu : 0 ≤ cost B x y z) (hv : 0 ≤ cost B z y x)
    (hz : B (x+y+z) (x+y+z) = 0) : cost B x y z = 0 := by
  have hh := opposite h x y z
  linarith

theorem exchange (h : Bilin B) (C : V → Prop)
    (safe : ∀ x y z, C x → C y → C z → 0 ≤ cost B x y z)
    (x y z : V) (hx : C x) (hy : C y) (hz : C z)
    (bal : ∀ w, B (x+y+z) w = 0) : B x y = B y x := by
  have hw := zeroOrder h x y z (safe x y z hx hy hz) (safe z y x hz hy hx) (bal _)
  have hr : B (y+x+z) (y+x+z) = 0 := by rw [add_comm y x]; exact bal _
  have hs := zeroOrder h y x z (safe y x z hy hx hz) (safe z x y hz hx hy) hr
  unfold cost at hw hs
  linarith

/-- C is the cone of feasible block profiles. Add balanced stock to realize tests. -/
theorem reciprocity (h : Bilin B) (C : V → Prop)
    (safe : ∀ x y z, C x → C y → C z → 0 ≤ cost B x y z)
    (p : V) (bal : ∀ w, B p w = 0)
    (room : ∀ u v : V, ∃ (a b : ℝ) (z : V),
      C (a • p + u) ∧ C (b • p + v) ∧ C z ∧
      ∀ w, B (a • p + u + (b • p + v) + z) w = 0)
    (posp : C p) (unitRoom : ∀ u : V, ∃ (a : ℝ) (z : V), C (a • p + u) ∧ C z ∧
       ∀ w, B (a • p + u + p + z) w = 0) :
    (∀ u v, B u v = B v u) ∧ (∀ u, 0 ≤ B u u) := by
  have right : ∀ u, B u p = 0 := by
    intro u
    obtain ⟨a,z,hx,hz,ht⟩ := unitRoom u
    have hg := exchange h C safe _ _ _ hx posp hz ht
    rw [h.addL,h.sclL,bal,bal] at hg
    linarith
  constructor
  · intro u v
    obtain ⟨a,b,z,hx,hy,hz,ht⟩ := room u v
    have hg := exchange h C safe _ _ _ hx hy hz ht
    simp only [h.addL,h.addR,h.sclL,h.sclR,bal,right,mul_zero,zero_add,add_zero] at hg
    exact hg
  · intro u
    obtain ⟨a,z,hx,hz,ht⟩ := unitRoom u
    have hh := safe _ _ _ hx hx hx
    simp only [cost,h.addL,h.addR,h.sclL,h.sclR,bal,right,mul_zero,zero_add,add_zero] at hh
    linarith

end Distinctions.Closure
