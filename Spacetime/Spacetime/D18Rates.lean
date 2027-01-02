module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Raw finite-rate tests. The positive parameter s is the square of the
physical exponential readout rate for a cosine response. Null mass cancels. -/
namespace Compose18.Rates
noncomputable section
open Finset
variable {I : Type*} [Fintype I]

def kernel (x s : ℝ) : ℝ := x / ((x+s)*(x+2*s)*(x+4*s))
def kernel₁ (x s : ℝ) : ℝ := x / ((x+s)*(x+2*s))

def raw (w x : I → ℝ) (s : ℝ) : ℝ := ∑ i, w i * (s / (x i + s))
def cost (w x : I → ℝ) (s : ℝ) : ℝ := ∑ i, w i * kernel₁ (x i) s
def sensitivity (w x : I → ℝ) (s : ℝ) : ℝ := ∑ i, w i * kernel (x i) s

/-- The low mode count excludes every exact zero. -/
def low (w x : I → ℝ) (a : ℝ) : ℝ := ∑ i, if 0 < x i ∧ x i ≤ a then w i else 0
def Gap (x : I → ℝ) (g : ℝ) : Prop := ∀ i, x i = 0 ∨ g ≤ x i

theorem first_reading (w x : I → ℝ) (hx : ∀ i, 0 ≤ x i) {s : ℝ} (hs : 0 < s) :
    raw w x (2*s) - raw w x s = s * cost w x s := by
  unfold raw cost kernel₁
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have hi := hx i
  field_simp
  ring

theorem second_reading (w x : I → ℝ) (hx : ∀ i, 0 ≤ x i) {s : ℝ} (hs : 0 < s) :
    cost w x s - cost w x (2*s) = 3*s * sensitivity w x s := by
  unfold cost kernel₁ sensitivity kernel
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have hi := hx i
  field_simp
  ring

def contrast (T : ℝ → ℝ) (s : ℝ) : ℝ := 3*T (2*s) - 2*T s - T (4*s)

theorem contrast_eq (w x : I → ℝ) (hx : ∀ i, 0 ≤ x i) {s : ℝ} (hs : 0 < s) :
    contrast (raw w x) s = 6*s^2 * sensitivity w x s := by
  have hi := first_reading w x hx (show 0 < 2*s by positivity)
  rw [show 2*(2*s) = 4*s by ring] at hi
  unfold contrast
  linarith only [hi, first_reading w x hx hs,
    congrArg (fun y : ℝ => 2*s*y) (second_reading w x hx hs)]

theorem gap_cost (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    {s g : ℝ} (hs : 0 < s) (hg : Gap x g) :
    (g+4*s) * sensitivity w x s ≤ cost w x s := by
  unfold sensitivity cost
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rcases hg i with h|h
  · simp [kernel, kernel₁, h]
  · have hi := hx i
    have hwi := hw i
    have hk : 0 ≤ w i * kernel (x i) s := by unfold kernel; positivity
    calc
      _ ≤ (x i + 4*s) * (w i * kernel (x i) s) :=
        mul_le_mul_of_nonneg_right (add_le_add h le_rfl) hk
      _ = _ := by
        unfold kernel kernel₁
        field_simp

theorem relative_loss {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    kernel x s - kernel x (2*s) = (7*s / (x+8*s)) * kernel x s := by
  unfold kernel
  rw [show 2*(2*s) = 4*s by ring, show 4*(2*s) = 8*s by ring]
  field_simp
  ring

theorem gap_loss (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    {s g : ℝ} (hs : 0 < s) (hg : Gap x g) :
    (g+8*s) * (sensitivity w x s - sensitivity w x (2*s))
      ≤ 7*s * sensitivity w x s := by
  unfold sensitivity
  rw [← sum_sub_distrib, mul_sum, mul_sum]
  apply sum_le_sum
  intro i _
  rcases hg i with h|h
  · simp [kernel, h]
  · have hi := hx i
    have hwi := hw i
    rw [← mul_sub, relative_loss hs hi]
    have hk : 0 ≤ w i * (7*s / (x i + 8*s) * kernel (x i) s) := by
      unfold kernel
      positivity
    calc
      _ ≤ (x i + 8*s) * (w i * (7*s / (x i + 8*s) * kernel (x i) s)) :=
        mul_le_mul_of_nonneg_right (add_le_add h le_rfl) hk
      _ = _ := by field_simp

theorem scale_gap (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    {s g δ : ℝ} (hs : 0 < s) (hg : Gap x g) (hg0 : 0 ≤ g)
    (hS : 0 < sensitivity w x s) (step : sensitivity w x (2*s) ≤ δ * sensitivity w x s) :
    (1-δ) * g ≤ (8*δ-1) * s := by
  apply le_of_mul_le_mul_right _ hS
  linarith only [gap_loss w x hw hx hs hg,
    mul_le_mul_of_nonneg_left step (show 0 ≤ g+8*s by positivity)]

theorem peak {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    8*s^2 * kernel x s ≤ 1 := by
  unfold kernel
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [show 0 ≤ x^3 by positivity, show 0 ≤ x^2*s by positivity,
    show 0 ≤ x*s^2 by positivity, show 0 ≤ s^3 by positivity]

theorem split (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R) :
    8*s^2 * (sensitivity w x s - sensitivity w x (2*s))
      ≤ low w x (R*s) + (7 / (R+8)) * (8*s^2 * sensitivity w x s) := by
  unfold sensitivity low
  rw [← sum_sub_distrib, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hi := hx i
  have hwi := hw i
  have hk : 0 ≤ kernel (x i) s := by unfold kernel; positivity
  rcases hi.eq_or_lt with h0|hpos
  · simp [← h0, kernel]
  by_cases small : x i ≤ R*s
  · rw [ite_eq_left ⟨hpos, small⟩]
    have hk2 : 0 ≤ kernel (x i) (2*s) := by unfold kernel; positivity
    apply le_add_of_le_of_nonneg _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (peak hs hi) hwi,
      show 0 ≤ 8*s^2 * (w i * kernel (x i) (2*s)) by positivity]
  · rw [ite_eq_right (show ¬ (0 < x i ∧ x i ≤ R*s) from fun h => small h.2), zero_add,
        ← mul_sub, relative_loss hs hi]
    have hratio : 7*s / (x i + 8*s) ≤ 7 / (R+8) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [not_le.mp small]
    linarith only [mul_le_mul_of_nonneg_left hratio
      (show 0 ≤ 8*s^2 * (w i * kernel (x i) s) by positivity)]

theorem mass_bound (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    {s R δ : ℝ} (hs : 0 < s) (hR : 0 ≤ R)
    (step : sensitivity w x (2*s) ≤ δ * sensitivity w x s) :
    8*s^2 * (1-δ-7/(R+8)) * sensitivity w x s ≤ low w x (R*s) := by
  linarith only [split w x hw hx hs hR,
    mul_le_mul_of_nonneg_left step (show 0 ≤ 8*s^2 by positivity)]

/-- An arbitrary common offset cancels. -/
theorem noise (T Z : ℝ → ℝ) {s b ε : ℝ}
    (h₁ : |Z s - T s - b| ≤ ε)
    (h₂ : |Z (2*s) - T (2*s) - b| ≤ ε)
    (h₄ : |Z (4*s) - T (4*s) - b| ≤ ε) :
    |contrast Z s - contrast T s| ≤ 6*ε := by
  unfold contrast
  rw [abs_le] at *
  constructor <;> linarith

/-- Four raw readings with an unknown common baseline and bounded error.
A sufficient robust relative decrease forces the finite spectral gap bound. -/
theorem robust_gap (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    {s g δ b ε : ℝ} (hs : 0 < s) (hg : Gap x g) (hg0 : 0 ≤ g) (hδ : 0 ≤ δ)
    (Z : ℝ → ℝ)
    (h₁ : |Z s - raw w x s - b| ≤ ε)
    (h₂ : |Z (2*s) - raw w x (2*s) - b| ≤ ε)
    (h₄ : |Z (4*s) - raw w x (4*s) - b| ≤ ε)
    (h₈ : |Z (8*s) - raw w x (8*s) - b| ≤ ε)
    (pos : 6*ε < contrast Z s)
    (step : contrast Z (2*s) + 6*ε ≤ 4*δ*(contrast Z s - 6*ε)) :
    (1-δ) * g ≤ (8*δ-1) * s := by
  have e₁ := (abs_le.mp (noise (raw w x) Z h₁ h₂ h₄)).2
  have e₂ := (abs_le.mp (noise (raw w x) Z h₂
    (by rw [show 2*(2*s) = 4*s by ring]; exact h₄)
    (by rw [show 4*(2*s) = 8*s by ring]; exact h₈))).1
  rw [contrast_eq w x hx hs] at e₁
  rw [contrast_eq w x hx (show 0 < 2*s by positivity)] at e₂
  apply scale_gap w x hw hx hs hg hg0
  · apply pos_of_mul_pos_right _ (show 0 ≤ 6*s^2 by positivity)
    linarith only [e₁, pos]
  · apply le_of_mul_le_mul_left _ (show 0 < 24*s^2 by positivity)
    linarith only [e₂, step, mul_le_mul_of_nonneg_left e₁ hδ]

#print axioms peak
#print axioms split
#print axioms mass_bound
#print axioms noise
#print axioms robust_gap

#print axioms first_reading
#print axioms second_reading
#print axioms contrast_eq
#print axioms gap_cost
#print axioms relative_loss
#print axioms gap_loss
#print axioms scale_gap
end
end Compose18.Rates
