module

public import Distinctions.Front.Cost

@[expose] public section

/-!
# Finite transfer estimates for complete, time-ordered circuits

Sum a generator over arbitrary elementary commands. Exponentiate each
stage for its own duration. Compose the resulting stages, with no common
eigenbasis or time-independence requirement. A readout beyond a specified
cut has an exponentially small contribution once the separation exceeds
the accumulated cost divided by the weight parameter.
-/
noncomputable section
namespace Distinctions.Front
open Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : ℝ → Set E} {θ c p q : ℝ} {A : E →L[ℝ] E}

/-- Arbitrary local processing is free if contractive and tally-preserving. -/
theorem Jump.free (h : Jump X A 0) (hn : ‖A‖ ≤ 1) (θ : ℝ) : Cost X θ A 1 :=
  (h.cost θ).mono (by simpa using hn)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A detector reports nothing on inputs strictly to the left of q. -/
def Beyond (X : ℝ → Set E) (D : E →L[ℝ] Y) (q : ℝ) : Prop :=
  ∀ p : ℝ, p < q → ∀ x ∈ X p, D x = 0

variable {D : E →L[ℝ] Y} {x : E}

theorem Beyond.envelope (h : Beyond X D q) (ht : 0 ≤ θ) :
    Envelope X θ D (‖D‖ * Real.exp (-(θ*q))) := by
  intro t y hy
  rcases lt_or_ge t q with hl|hl
  · rw [h t hl y hy,norm_zero]
    positivity
  calc
    _ ≤ ‖D‖ * ‖y‖ := D.le_opNorm _
    _ = ‖D‖ * Real.exp (-(θ*q)) * Real.exp (θ*q) * ‖y‖ := by
        rw [mul_assoc ‖D‖, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl ht)

/-- No dimension factor or bound on a number of intervening states occurs. -/
theorem transfer (ha : Cost X θ A (Real.exp c)) (ht : 0 ≤ θ)
    (hx : x ∈ X p) (hd : Beyond X D q) :
    ‖D (A x)‖ ≤ ‖D‖ * ‖x‖ * Real.exp (c - θ * (q-p)) := by
  apply (ha.bound D (by positivity) (hd.envelope ht) p x hx).trans
  apply le_of_eq
  rw [show c - θ * (q-p) = -(θ*q) + c + θ*p by ring, Real.exp_add, Real.exp_add]
  ring

namespace Cost

/-- The list represents an operator product, so its last element acts first. -/
theorem stages {I : Type*} {U : I → E →L[ℝ] E} {b : I → ℝ}
    (h : ∀ i, Cost X θ (U i) (Real.exp (b i))) (w : List I) :
    Cost X θ (w.map U).prod (Real.exp (w.map b).sum) := by
  induction w with
  | nil => simpa using Cost.one X θ
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Real.exp_add]
    exact (h i).mul ih

/-- One piece of a time-dependent evolution. Each term can act on a
different set of slots and increase the tally by a different amount. -/
theorem stage [CompleteSpace E] {I : Type*} [Fintype I] (G : I → E →L[ℝ] E)
    (k : I → ℝ) (h : ∀ j, Jump X (G j) (k j)) (t θ : ℝ) :
    Cost X θ (NormedSpace.exp ℝ (t • ∑ j, G j))
      (Real.exp (|t| * ∑ j, ‖G j‖ * Real.exp (θ * k j))) :=
  ((Cost.sum univ (fun j => (h j).cost θ)).smul t).exponential

theorem constant_range [CompleteSpace E] {I : Type*} [Fintype I]
    (G : I → E →L[ℝ] E) (k : ℝ) (h : ∀ j, Jump X (G j) k) (t θ : ℝ) :
    Cost X θ (NormedSpace.exp ℝ (t • ∑ j, G j))
      (Real.exp (|t| * (∑ j, ‖G j‖) * Real.exp (θ*k))) := by
  rw [mul_assoc, Finset.sum_mul]
  exact stage G (fun _ => k) h t θ

end Cost

/-- Finite Dyson-type bound. The duration may be signed, and the alphabet
of commands can include zero terms to encode different stage sizes. -/
theorem circuit [CompleteSpace E] {I J : Type*} [Fintype J]
    (G : I → J → E →L[ℝ] E) (t : I → ℝ) (k : ℝ)
    (h : ∀ i j, Jump X (G i j) k) (w : List I)
    (ht : 0 ≤ θ) (hx : x ∈ X p) (hd : Beyond X D q) :
    let U := fun i => NormedSpace.exp ℝ (t i • ∑ j, G i j)
    let a := fun i => |t i| * ∑ j, ‖G i j‖
    ‖D ((w.map U).prod x)‖ ≤ ‖D‖ * ‖x‖ *
      Real.exp ((w.map a).sum * Real.exp (θ*k) - θ * (q-p)) := by
  intro U a
  have hcost : Cost X θ (w.map U).prod
      (Real.exp ((w.map (fun i => a i * Real.exp (θ*k))).sum)) :=
    Cost.stages (fun i => Cost.constant_range (G i) k (h i) (t i) θ) w
  have he : (w.map (fun i => a i * Real.exp (θ*k))).sum =
      (w.map a).sum * Real.exp (θ*k) := by
    clear hcost
    induction w with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]
  rw [he] at hcost
  exact transfer hcost ht hx hd

end Distinctions.Front
