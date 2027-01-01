module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Distinctions.Gravity.Response
variable {I : Type}
def balanced (f : I → I → I → I → ℝ) : Prop :=
  (∀ i j k l, f i j k l = f j i k l) ∧
  (∀ i j k l, f i j k l = f i j l k) ∧
  (∀ i j k l, f i j k l + f i k j l + f i l j k = 0)
theorem exchange {f : I → I → I → I → ℝ} (h : balanced f) (i j k l : I) :
    f i j k l = f k l i j := by
  obtain ⟨s,t,b⟩ := h
  have u := b i j k l
  have v := b j i k l
  have w := b k l i j
  have x := b l k i j
  rw [s j i] at v
  rw [s k i, s k j, t i k l j, t j k l i] at w
  rw [s l k, s l i, s l j, t i l k j, t j l k i] at x
  linarith

theorem straighten {f : I → I → I → I → ℝ} (h : balanced f) (i j k : I) :
    2*f i j i k = -f i i j k := by
  have b := h.2.2 j i i k
  rw [h.1 j i, exchange h j k i i] at b
  linarith

theorem triple {f : I → I → I → I → ℝ} (h : balanced f) (i j : I) :
    f i i i j = 0 := by
  have b := h.2.2 j i i i
  rw [h.1 j i, exchange h i j i i] at b
  linarith

theorem reciprocity (K : I → I → I → I → I → I → ℝ)
    (left : ∀ a b, balanced (fun i j k l => K i j a b k l))
    (right : ∀ i j, balanced (fun a b k l => K i j a b k l))
    (i j a b k l : I) : K i j a b k l = K a b i j k l := by
  exact (exchange (left a b) i j k l).trans
    ((exchange (right k l) a b i j).trans (exchange (left i j) k l a b))
end Distinctions.Gravity.Response
