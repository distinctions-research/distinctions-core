module

public import Distinctions.Observer.FirstRows

@[expose] public section

/-!
# A program overlap bound from the two ordered tests

The transition matrix G has different bases on its two sides. The
change back to a common basis enters the program overlap through W.
The reverse row estimate controls a column of G, with the two logical
roles still in the original order.
-/

noncomputable section
namespace Distinctions.Observer.FirstRows
open Matrix

variable {L R G U V W : Mat} {d : ℝ}

theorem piece {a b c : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 40*d) (hc : ‖c‖ ≤ 1) :
    ‖a * b * star c‖ ≤ 40*d := by
  rw [norm_mul,norm_star,norm_mul]
  exact ((mul_le_of_le_one_right (by positivity) hc).trans
    (mul_le_of_le_one_left (norm_nonneg _) ha)).trans hb

theorem four {a b c e : ℂ} {x y : ℝ}
    (ha : ‖a + b + c + e‖ ≤ x) (hb : ‖b‖ ≤ y) (hc : ‖c‖ ≤ y) (he : ‖e‖ ≤ y) :
    ‖a‖ ≤ x + 3*y := by
  have ht : ∀ p q : ℂ, ‖p‖ ≤ ‖p+q‖ + ‖q‖ := by
    intro p q
    simpa using norm_sub_le (p+q) q
  linarith only [ha,hb,hc,he,ht a b,ht (a+b) c,ht (a+b+c) e]

theorem reverse_test (g : Test U Gᴴ V d) (hd : d ≤ 1/1000) :
    ‖G false true‖ ≤ 40*d := by
  simpa using g.discard hd false

theorem retain (h : Test L G R d) (g : Test U Gᴴ V d) (hd : d ≤ 1/1000)
    (ht : ‖(L * G * Rᴴ).trace‖ ≤ d) :
    ‖L true false‖ * ‖G false false‖ * ‖R true false‖ ≤ 122*d := by
  let C := L * G * Rᴴ
  have hc : ‖C true true‖ ≤ 2*d := by
    have he : C true true = C.trace - C false false := by
      simp [trace,Fintype.sum_bool]
    rw [he]
    exact (norm_sub_le _ _).trans (by simpa [two_mul] using add_le_add ht (h.crossed false))
  let a := fun i j => L true i * G i j * star (R true j)
  have he : C true true = a false false + a false true + a true false + a true true := by
    simp only [C,a,mul_apply,conjTranspose_apply,Fintype.sum_bool]
    ring
  rw [he] at hc
  have hh := four hc (piece (h.left _ _) (reverse_test g hd) (h.right _ _))
    (piece (h.left _ _) (h.discard hd false) (h.right _ _))
    (piece (h.left _ _) (h.discard hd true) (h.right _ _))
  simp only [a,norm_mul,norm_star] at hh
  linarith

theorem contract (h : Test L G R d) (g : Test U Gᴴ V d) (hd : d ≤ 1/1000)
    (hw : Small W) : ‖(W*G).trace‖ ≤ ‖G false false‖ + 120*d := by
  let a := fun i j => W j i * G i j
  have he : (W*G).trace = a false false + a false true + a true false + a true true := by
    simp only [a,trace,diag_apply,mul_apply,Fintype.sum_bool]
    ring
  have ha (i j : Bool) : ‖a i j‖ ≤ ‖G i j‖ := by
    rw [show a i j = W j i * G i j from rfl,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw _ _)
  rw [he]
  apply (norm_add_le _ _).trans
  linarith only [norm_add_le (a false false + a false true) (a true false),
    norm_add_le (a false false) (a false true),ha false false,ha false true,ha true false,
    ha true true,reverse_test g hd,h.discard hd false,h.discard hd true]

/-- The aligned coordinates of a pair are enough. The phases can
be arbitrary. Only the magnitudes of two coordinates enter. -/
theorem overlap (h : Test L G R d) (g : Test U Gᴴ V d)
    (h0 : 0 ≤ d) (hd : d ≤ 1/1000) (hw : Small W)
    (ht : ‖(L * G * Rᴴ).trace‖ ≤ d) (hl : 1 - 4*d ≤ ‖L true false‖)
    {s : ℝ} (hr : s - 4*d ≤ ‖R true false‖) (hs : 0 ≤ s) (hu : s ≤ 1) :
    ‖(W*G).trace‖ * s ≤ 250*d := by
  have h1 := retain h g hd ht
  have h2 := mul_le_mul_of_nonneg_right (contract h g hd hw) hs
  have h3 := mul_le_mul_of_nonneg_right hl
    (mul_nonneg (norm_nonneg (G false false)) (norm_nonneg (R true false)))
  have h4 := mul_le_mul_of_nonneg_left hr (norm_nonneg (G false false))
  have h5 := mul_le_mul_of_nonneg_left (h.block false false) h0
  have h6 := mul_le_mul_of_nonneg_left
    (mul_le_one₀ (h.block false false) (norm_nonneg _) (h.right true false)) h0
  have h7 := mul_le_mul_of_nonneg_left hu h0
  linarith only [h1,h2,h3,h4,h5,h6,h7]

end Distinctions.Observer.FirstRows
