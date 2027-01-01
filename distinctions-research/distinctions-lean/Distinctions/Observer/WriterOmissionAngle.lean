module

public import Distinctions.Observer.WriterOmissionContact
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# The spectral part of the writer cost

A common rephasing must put every eigenvalue in the closed arc
of radius r about 1. Among writers saturating the omission bound
the least radius is exactly 3π/4. This endpoint statement does
not identify a physical path or bound its running time.
-/

noncomputable section
namespace Distinctions.Observer.WriterOmission

open Real Matrix Transfer PartnerChange
open scoped Matrix

def Arc (K : Writer) (r : ℝ) : Prop :=
  r ∈ Set.Icc (0:ℝ) π ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ w, hasPhase K w → cos r ≤ (z*w).re

theorem edge : cos (3*π/4) = -(√2/2) := by
  rw [show 3*π/4=π-π/4 by ring,cos_pi_sub,cos_pi_div_four]

theorem corner (x u : ℝ) (h : -(√2/2) < u) (a : u ≤ x) (b : u ≤ -x) :
    x^2 < 1/2 := by
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  nlinarith [mul_pos (show 0 < √2/2+x by linarith) (show 0 < √2/2-x by linarith)]

variable {K : Writer} {r : ℝ}

theorem lower_arc
    (hs : hasPhase K 1 ∧ hasPhase K (-1) ∧ hasPhase K Complex.I ∧ hasPhase K (-Complex.I))
    (h : Arc K r) : 3*π/4 ≤ r := by
  obtain ⟨⟨hr,_⟩,z,hz,h⟩ := h
  by_contra! hl
  have hu := cos_lt_cos_of_nonneg_of_le_pi hr (by linarith [pi_pos]) hl
  rw [edge] at hu
  have a := corner z.re _ hu (by simpa using h _ hs.1)
    (by simpa using h _ hs.2.1)
  have b := corner z.im _ hu (by simpa using h _ hs.2.2.2)
    (by simpa using h _ hs.2.2.1)
  have e := Complex.sq_norm z
  rw [hz,Complex.normSq_apply] at e
  nlinarith

theorem roots (hk : ∀ v, K (K (K (K v))) = v) {w : ℂ} (h : hasPhase K w) :
    w = 1 ∨ w = -1 ∨ w = Complex.I ∨ w = -Complex.I := by
  obtain ⟨v,hv,he⟩ := h
  have hw : (w^2)^2 = 1 := by
    apply smul_left_injective ℂ hv
    have g := hk v
    simp only [he,map_smul] at g
    simp only [sq,MulAction.mul_smul,one_smul,g]
  rcases sq_eq_one_iff.mp hw with a|a
  · exact (sq_eq_one_iff.mp a).imp_right Or.inl
  · exact Or.inr (Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp (a.trans Complex.I_sq.symm)))

theorem upper_arc (hk : ∀ v, K (K (K (K v))) = v) : Arc K (3*π/4) := by
  let z : ℂ := ⟨√2/2,√2/2⟩
  refine ⟨⟨by linarith [pi_pos],by linarith [pi_pos]⟩,z,?_,?_⟩
  · have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    dsimp [z] at h
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),norm_nonneg z]
  · intro w hw
    rw [edge]
    rcases roots hk hw with rfl|rfl|rfl|rfl <;> simp [z] <;> positivity

theorem minimum_arc {E F Q : Op} (hk : visits K E F Q) (hq : Qᴴ * Q = 1)
    (hr : Q * Qᴴ = 1) (he : Sharp E) (hf : Sharp F) (re : E.rank = 2) (rf : F.rank = 6)
    (h : fidelity (reflect E * reflect (pull Q F)) = 1/4) :
    IsLeast {r | Arc K r} (3*π/4) :=
  ⟨upper_arc (four_visits hk hq hr he hf re rf h).1,
    fun _ a => lower_arc (repeated hk hq hr he hf re rf).2.1 a⟩

end Distinctions.Observer.WriterOmission
