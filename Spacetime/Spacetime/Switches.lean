module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Ring

/-!
# A common flip on overlapping phase decisions

Orient edges toward larger vertices with at most one outgoing edge per
vertex. A forest ordered from leaves to roots has this form. A leaf of
the difference distinguishes histories even if many edges share a hub.
-/
@[expose] public section
noncomputable section
namespace Switches
open Finset
abbrev Bit := ZMod 2
variable {E V : Type} [Fintype E] (l r : E → V)

/-- Phase in units of π from a set of controlled signs. -/
def phase (m : E → Bit) (t : V → Bit) : Bit := ∑ e, m e * t (l e) * t (r e)

def flipped (m : E → Bit) (t : V → Bit) : Bit :=
  phase l r m (fun i => t i + 1) - phase l r m t

theorem affine (m : E → Bit) (t : V → Bit) :
    flipped l r m t = ∑ e, m e * (t (l e) + t (r e) + 1) := by
  unfold flipped phase
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by dsimp; ring

section Parity
variable [DecidableEq V]

def hit (v i : V) : Bit := if i = v then 1 else 0
def parity (m : E → Bit) (v : V) : Bit :=
  ∑ e, m e * (hit v (l e) + hit v (r e))

theorem change (m : E → Bit) (t : V → Bit) (v : V) :
    flipped l r m (t + hit v) = flipped l r m t + parity l r m v := by
  rw [affine,affine,parity,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp only [Pi.add_apply];ring

theorem expansion [Fintype V] (a : E → Bit) (t : V → Bit) :
    flipped l r a t = (∑ v, t v * parity l r a v) + ∑ e, a e := by
  simp only [affine, parity, Finset.mul_sum]
  rw [Finset.sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have one (i : V) : (∑ v, t v * hit v i) = t i := by simp [hit]
  simp_rw [← mul_assoc, mul_add, mul_right_comm (t _) (a e)]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, one, one]
  ring

/-- Exactly the even differences are invisible up to global phase. -/
theorem constant_iff [Fintype V] (m n : E → Bit) :
    (∃ c, ∀ t, flipped l r m t - flipped l r n t = c) ↔
      parity l r m = parity l r n := by
  constructor
  · rintro ⟨c,h⟩
    funext v
    have h' := (h (0 + hit v)).trans (h 0).symm
    rw [change, change, add_sub_add_comm] at h'
    exact sub_eq_zero.mp (add_left_cancel (h'.trans (add_zero _).symm))
  · intro h
    refine ⟨(∑ e, m e) - ∑ e, n e, fun t => ?_⟩
    rw [expansion, expansion, h, add_sub_add_left_eq_sub]
end Parity

theorem separate [LinearOrder V] (unique : Function.Injective l) (forward : ∀ e, l e < r e) :
    Function.Injective (parity l r) := by
  intro m n h
  by_contra ne
  obtain ⟨e,he⟩ := Function.ne_iff.mp ne
  let D := univ.filter fun i => m i ≠ n i
  obtain ⟨a,ha,small⟩ := D.exists_min_image l ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have b := congrFun h (l a)
  unfold parity at b
  have z := sub_eq_zero.mpr b
  rw [← sum_sub_distrib, sum_eq_single a] at z
  · simp [hit, (forward a).ne'] at z
    exact (mem_filter.mp ha).2 (sub_eq_zero.mp z)
  · intro i _ hi
    by_cases same : m i = n i
    · simp [same]
    have lb := small i (mem_filter.mpr ⟨mem_univ _, same⟩)
    have hl : l i ≠ l a := fun eq => hi (unique eq)
    have hr := (lt_of_le_of_lt lb (forward i)).ne'
    simp [hit,hl,hr]
  · simp

def sign (x : Bit) : ℂ := if x = 0 then 1 else -1

theorem sign_rule (x y : Bit) : sign (x+y) = sign x * sign y := by
  have cases₂ : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
  rcases cases₂ x with rfl|rfl <;> rcases cases₂ y with rfl|rfl <;>
    simp [sign, show (1:Bit) + 1 = 0 by decide]

theorem real_sign (x : Bit) : star (sign x) = sign x := by
  unfold sign
  split <;> simp

section Overlap
variable [DecidableEq V] [Fintype V]

/-- Any common phase background cancels, including nonlinear phases. -/
theorem cancel (m n : E → Bit) (diff : parity l r m ≠ parity l r n)
    (b : (V → Bit) → Bit) :
    ∑ t : V → Bit, sign (flipped l r m t + b t) * sign (flipped l r n t + b t) = 0 := by
  obtain ⟨v,hv⟩ := Function.ne_iff.mp diff
  have sumone : parity l r m v + parity l r n v = 1 :=
    (by decide : ∀ u w : Bit, u ≠ w → u+w = 1) _ _ hv
  have double : ∀ z : Bit, z + z = 0 := by decide
  let f := fun t => sign (flipped l r m t + b t) * sign (flipped l r n t + b t)
  have form (t) : f t = sign (flipped l r m t + flipped l r n t) := by
    dsimp [f]
    rw [← sign_rule, add_add_add_comm, double, add_zero]
  have shift (t) : f (t + hit v) = - f t := by
    rw [form, form, change, change, add_add_add_comm, sumone, sign_rule]
    simp [sign]
  have eq := Equiv.sum_comp (Equiv.addRight (hit v)) f
  change ∑ t, f (t + hit v) = ∑ t, f t at eq
  simp_rw [shift, sum_neg_distrib] at eq
  exact neg_eq_self.mp eq

/-- Exact signed overlap, including the undetected case. -/
theorem overlap (m n : E → Bit) (b : (V → Bit) → Bit) :
    ∑ t : V → Bit, sign (flipped l r m t + b t) * sign (flipped l r n t + b t) =
      if parity l r m = parity l r n then
        (Fintype.card (V → Bit) : ℂ) * sign ((∑ i, m i) - ∑ i, n i)
      else 0 := by
  split
  next h =>
    have double : ∀ z : Bit, z + z = 0 := by decide
    have neg : ∀ z : Bit, -z = z := by decide
    have e (t) : sign (flipped l r m t + b t) * sign (flipped l r n t + b t) =
        sign ((∑ i, m i) - ∑ i, n i) := by
      rw [← sign_rule, add_add_add_comm, double, add_zero, expansion, expansion, h,
          add_add_add_comm, double, zero_add, sub_eq_add_neg, neg]
    simp_rw [e]
    simp
  next h => exact cancel l r m n h b

end Overlap

/-- An arbitrarily large family of binary decisions can share a single site. -/
theorem hub (n : ℕ) :
    Function.Injective (parity (fun i : Fin n => i.val) (fun _ => n)) :=
  separate _ _ Fin.val_injective (fun i => i.isLt)

def endPt (i : Fin 3) : Fin 3 := i+1

/-- The empty graph and a triangle give the same signature. -/
theorem triangle :
    (0 : Fin 3 → Bit) ≠ 1 ∧
    parity id endPt 0 = parity id endPt 1 := by
  constructor
  · exact fun h => (by decide : (0:Bit) ≠ 1) (congrFun h 0)
  · funext v
    exact (by decide : ∀ v, parity id endPt 0 v = parity id endPt 1 v) v

end Switches
