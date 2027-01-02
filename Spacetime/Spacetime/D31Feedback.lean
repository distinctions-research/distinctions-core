module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# D31. Reversal and the two marked endpoints

The first part is abstract. The only action of time reversal used here is
S U S = V with U V = id. In the application S is the sublattice sign
and V is evolution for the opposite time. The norm identity gives an
unconditional test of a return without projecting the intermediate state.

The second part proves the finite positive-weight implication of the
sixth-moment calculation. Inputs are the scalar common-neighbor mass
and the two endpoint loads. No individual output is assumed to be sharp.
This file does not prove the Fock calculations which supply these data.
-/

namespace Feedback

section Algebra

variable {X : Type*} [AddCommGroup X]
variable (U : X →+ X) (S V : X → X)
variable (hrev : ∀ y, S (U (S y)) = V y) (hrt : ∀ y, U (V y) = y)

include hrev hrt in
theorem echo (x : X) (hx : S x = x) :
    U (U x) - x = U (U x - S (U x)) := by
  have h : S (U x) = V x := by
    have e := hrev x
    rwa [hx] at e
  rw [map_sub, h, hrt]

include hrev hrt in
theorem echo_iff (hinj : Function.Injective U) (x : X) (hx : S x = x) :
    U (U x) = x ↔ S (U x) = U x := by
  have h : S (U x) = V x := by
    have e := hrev x
    rwa [hx] at e
  constructor
  · intro e
    exact hinj (by rw [h, hrt, e])
  · intro e
    calc U (U x) = U (S (U x)) := congrArg U e.symm
         _ = x := by rw [h, hrt]

end Algebra

section Norm

variable {X : Type*} [NormedAddCommGroup X]
variable (U : X →+ X) (S V : X → X)
variable (hrev : ∀ y, S (U (S y)) = V y) (hrt : ∀ y, U (V y) = y)
variable (hU : ∀ y, ‖U y‖ = ‖y‖)

include hrev hrt hU in
theorem echo_norm (x : X) (hx : S x = x) :
    ‖U (U x) - x‖ = ‖U x - S (U x)‖ := by
  rw [echo U S V hrev hrt x hx, hU]

include hrev hrt hU in
theorem echo_close (hS : ∀ y z, ‖S y - S z‖ = ‖y - z‖) (x y : X)
    (hx : S x = x) (hy : S y = y) :
    ‖U (U x) - x‖ ≤ 2 * ‖U x - y‖ := by
  rw [echo_norm U S V hrev hrt hU x hx, two_mul]
  have he : ‖y - S (U x)‖ = ‖U x - y‖ := by
    calc ‖y - S (U x)‖ = ‖S y - S (U x)‖ := by rw [hy]
         _ = ‖y - U x‖ := hS _ _
         _ = ‖U x - y‖ := norm_sub_rev _ _
  calc ‖U x - S (U x)‖ = ‖(U x - y) + (y - S (U x))‖ := by rw [sub_add_sub_cancel]
       _ ≤ ‖U x - y‖ + ‖y - S (U x)‖ := norm_add_le _ _
       _ = _ := by rw [he]

end Norm

open Finset

section Endpoints

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- The load at one endpoint, with common-neighbor count r and weights w. -/
noncomputable def load (slots : P → Finset V) (w r : P → ℝ) (u : V) : ℝ :=
  ∑ p, if u ∈ slots p then w p * r p else 0

variable (slots : P → Finset V) (w r : P → ℝ)
variable (hw : ∀ p, 0 ≤ w p) (hr : ∀ p, 0 ≤ r p)
variable {a : P} {u v : V}

omit [Fintype P] [DecidableEq P] in
/-- For injectively indexed two-element pairs, no other slot contains
both chosen endpoints. -/
theorem pair_unique (hinj : Function.Injective slots)
    (hcard : ∀ p, (slots p).card = 2) (ha : slots a = {u,v})
    (p : P) (hu : u ∈ slots p) (hv : v ∈ slots p) : p = a := by
  apply hinj
  symm
  apply eq_of_subset_of_card_le
  · rw [ha]
    exact insert_subset hu (singleton_subset_iff.mpr hv)
  · rw [hcard, hcard]

include hw hr in
theorem load_pair_upper (hpair : ∀ p, u ∈ slots p → v ∈ slots p → p = a) :
    load slots w r u + load slots w r v ≤ (∑ p, w p * r p) + w a * r a := by
  have hs : (∑ p, if p = a then w p * r p else 0) = w a * r a := by simp
  unfold load
  rw [← sum_add_distrib, ← hs, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have h := mul_nonneg (hw p) (hr p)
  by_cases hu : u ∈ slots p
  · by_cases hv : v ∈ slots p
    · rw [ite_eq_left hu, ite_eq_left hv, ite_eq_left (hpair p hu hv)]
    · rw [ite_eq_left hu, ite_eq_right hv]
      split <;> linarith
  · rw [ite_eq_right hu]
    split <;> split <;> linarith

include hw hr in
theorem pin_robust (hpair : ∀ p, u ∈ slots p → v ∈ slots p → p = a)
    {δ η : ℝ} (hm : ∑ p, w p * r p ≤ r a + δ)
    (hb : 2 * r a - η ≤ load slots w r u + load slots w r v) :
    (1 - w a) * r a ≤ δ + η := by
  have h := load_pair_upper slots w r hw hr hpair
  linarith

include hw hr in
theorem pin_exact (hpair : ∀ p, u ∈ slots p → v ∈ slots p → p = a)
    (ha : 0 < r a) (hn : ∑ p, w p = 1) (hm : ∑ p, w p * r p = r a)
    (hu : load slots w r u = r a) (hv : load slots w r v = r a) :
    w a = 1 ∧ ∀ p, p ≠ a → w p = 0 := by
  have hp := pin_robust slots w r hw hr hpair (δ := 0) (η := 0)
    (by rw [hm, add_zero]) (by rw [hu, hv, sub_zero, two_mul])
  have h1 : 1 ≤ w a := le_of_not_gt fun h =>
    (not_le_of_gt (mul_pos (sub_pos.mpr h) ha)) (by simpa using hp)
  have h2 : w a ≤ 1 :=
    (single_le_sum (f := w) (fun i _ => hw i) (mem_univ a)).trans_eq hn
  have hw1 := le_antisymm h2 h1
  refine ⟨hw1, ?_⟩
  intro p hne
  have hs : ∑ i ∈ univ.erase a, w i = 0 := by
    have h := sum_erase_add univ w (mem_univ a)
    rw [hn, hw1] at h
    linarith
  exact le_antisymm
    ((single_le_sum (f := w) (fun i _ => hw i)
       (mem_erase.mpr ⟨hne, mem_univ p⟩)).trans_eq hs) (hw p)


/-- d is the change in weighted common-neighbor count. l is the change in
the quadratic form of launch adjacency. The two moment traces remove l. -/
theorem scalar_difference {q d l : ℝ} (hq : 1 < q)
    (h4 : -8 * d - l = 0)
    (h6 : -(80 * q + 22) * d - (17 * q + 4) * l = 0) : d = 0 := by
  have he : (56 * q + 10) * d = 0 := by
    calc
      (56 * q + 10) * d =
          (-(80 * q + 22) * d - (17 * q + 4) * l)
            - (17 * q + 4) * (-8 * d - l) := by ring
      _ = 0 := by rw [h6, h4, mul_zero, sub_zero]
  exact (mul_eq_zero.mp he).resolve_left (ne_of_gt (by linarith))

variable {I : Type*} [Fintype I]

omit [DecidableEq P] in
/-- The finite centered-swap coefficients at a star add to (q-1) r.
The index type can include irrelevant arms with zero coefficients. -/
theorem star_load {q : ℝ} (hq : 1 < q) (c : P → V → I → ℝ)
    (hstar : ∀ p x, ∑ i, c p x i = if x ∈ slots p then r p * (q - 1) else 0)
    (hc : ∀ x i, ∑ p, w p * c p x i = c a x i)
    (hu : u ∈ slots a) : load slots w r u = r a := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hq.ne')
  calc
    load slots w r u * (q - 1) = ∑ p, w p * ∑ i, c p u i := by
      unfold load
      rw [sum_mul]
      apply sum_congr rfl
      intro p _
      rw [hstar]
      split <;> simp [mul_assoc]
    _ = ∑ i, ∑ p, w p * c p u i := by
      simp_rw [mul_sum]
      rw [sum_comm]
    _ = r a * (q - 1) := by
      simp_rw [hc]
      rw [hstar, ite_eq_left hu]

include hw hr in
/-- Two scalar moment equations and conservation of centered-swap
coefficients force unit weight at the original launch. -/
theorem pin_from_moments {q l : ℝ} (hq : 1 < q)
    (hinj : Function.Injective slots) (hcard : ∀ p, (slots p).card = 2)
    (hlaunch : slots a = {u,v}) (ha : 0 < r a) (hn : ∑ p, w p = 1)
    (h4 : -8 * ((∑ p, w p * r p) - r a) - l = 0)
    (h6 : -(80 * q + 22) * ((∑ p, w p * r p) - r a) - (17 * q + 4) * l = 0)
    (c : P → V → I → ℝ)
    (hstar : ∀ p x, ∑ i, c p x i = if x ∈ slots p then r p * (q - 1) else 0)
    (hc : ∀ x i, ∑ p, w p * c p x i = c a x i) :
    w a = 1 ∧ ∀ p, p ≠ a → w p = 0 := by
  have he := pair_unique slots hinj hcard hlaunch
  have hm := sub_eq_zero.mp (scalar_difference hq h4 h6)
  apply pin_exact slots w r hw hr he ha hn hm
  · exact star_load slots w r hq c hstar hc (by simp [hlaunch])
  · exact star_load slots w r hq c hstar hc (by simp [hlaunch])

end Endpoints


end Feedback
