module

public import Distinctions.Observer.SustainSlot
public import Distinctions.Observer.SustainSlotOrbit
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic

@[expose] public section

/-!
# What can a fixed observable see?

The phases may differ at every cut. We work with a cyclic real-valued
linear functional so that the real part of a normalized complex trace
is eligible. Nothing here assumes a stochastic convergence theorem.
-/

namespace Distinctions.Observer.SustainSlot

/-- At each cut the two interchanges are commuting involutions. They move
the marked observable with its slot. The side labels name the two pairs. -/
structure Line (n : ℕ) (K A : Type*) [Field K] [Ring A] where
  phase : Cut n → Bool → K
  nonzero : ∀ k b, phase k b ≠ 0
  gate : Cut n → Bool → A
  square : ∀ k b, gate k b * gate k b = 1
  disjoint : ∀ k, Commute (gate k true) (gate k false)
  mark : Slot n → A
  moves : ∀ k b v, gate k b * mark v = mark (swapPair k b v) * gate k b

namespace Line

variable {n : ℕ} {K A : Type*} [Field K] [Ring A] (L : Line n K A)

def active : Prop := ∀ k b, L.phase k b ≠ 1

def total (c : Bool) : A := ∑ i : Fin n, L.mark (site c i)

theorem both_move (k : Cut n) (v : Slot n) :
    L.gate k true * L.gate k false * L.mark v =
      L.mark (turn k v) * (L.gate k true * L.gate k false) := by
  rw [mul_assoc, L.moves, ← mul_assoc, L.moves, both_pairs, mul_assoc]

theorem both_square (k : Cut n) :
    L.gate k true * L.gate k false * (L.gate k true * L.gate k false) = 1 := by
  rw [mul_assoc, ← mul_assoc (L.gate k false), ← (L.disjoint k).eq,
    mul_assoc (L.gate k true) (L.gate k false), L.square, mul_one, L.square]

/-- A single pair either swaps two ranks in this sum or leaves every summand alone. -/
theorem total_commutes (c : Bool) (k : Cut n) (b : Bool) : Commute (L.total c) (L.gate k b) := by
  let σ : Equiv.Perm (Fin n) :=
    if c = orient k.left b then Equiv.swap k.left k.right else Equiv.refl _
  have move (i : Fin n) : swapPair k b (site c i) = site c (σ i) := by
    rw [swapPair, stripe_site]
    unfold σ
    split
    · rw [turn, stripe_site]; rfl
    · rfl
  have perm : ∑ i : Fin n, L.mark (site c (σ i)) = L.total c :=
    Equiv.sum_comp σ (fun i => L.mark (site c i))
  change L.total c * L.gate k b = L.gate k b * L.total c
  rw [total, Finset.mul_sum]
  simp only [L.moves, move]
  rw [← Finset.sum_mul, perm]
  rfl

variable [Algebra K A]

def passage (k : Cut n) : A :=
  crossing (L.phase k true) (L.phase k false) (L.gate k true) (L.gate k false)

def Fixed (H : A) : Prop := ∀ k, Commute H (L.passage k)

theorem fixed_total (c : Bool) : L.Fixed (L.total c) := by
  intro k
  exact (preserves_factor (L.total_commutes c k true) _).mul_right
    (preserves_factor (L.total_commutes c k false) _)

variable [CharZero K]

theorem fixed_interchange (all : L.active) {H : A} (h : L.Fixed H) (k : Cut n) :
    Commute H (L.gate k true * L.gate k false) :=
  interchange (L.square k _) (L.square k _) (L.disjoint k) (L.nonzero k _) (L.nonzero k _)
    (all k _) (all k _) (h k)

variable [Algebra ℝ A] (τ : A →ₗ[ℝ] ℝ)
  (cycle : ∀ a b, τ (a*b) = τ (b*a))

noncomputable def mean (v : Slot n) : A := (n : ℝ)⁻¹ • L.total (stripe v)

omit [CharZero K] in
theorem fixed_mean (v : Slot n) : L.Fixed (L.mean v) := by
  intro k
  change L.mean v * L.passage k = L.passage k * L.mean v
  rw [mean, smul_mul_assoc, mul_smul_comm, (L.fixed_total _ k).eq]

include cycle

theorem paired_turn (all : L.active) {H : A} (h : L.Fixed H) (v : Slot n) (k : Cut n) :
    τ (L.mark v * H) = τ (L.mark (turn k v) * H) := by
  let S := L.gate k true * L.gate k false
  have s : S * S = 1 := L.both_square k
  have inv : S * L.mark v = L.mark (turn k v) * S := L.both_move k v
  have see : H * S = S * H := L.fixed_interchange all h k
  calc
    _ = τ (L.mark v * H * S * S) := by rw [mul_assoc, s, mul_one]
    _ = τ (S * (L.mark v * H * S)) := cycle _ _
    _ = _ := by
      rw [← mul_assoc S _ S, ← mul_assoc S _ H, inv, mul_assoc _ S H, ← see,
        ← mul_assoc _ H S, mul_assoc _ S S, s, mul_one]

theorem paired_walk (all : L.active) {H : A} (h : L.Fixed H) {v w : Slot n}
    (path : Walk v w) : τ (L.mark v * H) = τ (L.mark w * H) := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨k,rfl⟩ := step
    exact ih.trans (L.paired_turn τ cycle all h _ k)

/-- Every fixed readout sees precisely the arithmetic mean of the orbit. -/
theorem projection (all : L.active) (v : Slot n) :
    L.Fixed (L.mean v) ∧ ∀ H, L.Fixed H → τ (L.mean v * H) = τ (L.mark v * H) := by
  refine ⟨L.fixed_mean v, fun H h => ?_⟩
  have same (i : Fin n) : τ (L.mark (site (stripe v) i) * H) = τ (L.mark v * H) :=
    L.paired_walk τ cycle all h ((alternating_orbit _ _).mpr (stripe_site _ _))
  have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt v.1.isLt))
  rw [mean, total, smul_mul_assoc, map_smul, Finset.sum_mul, map_sum]
  simp only [same, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ nz, one_mul]

end Line
end Distinctions.Observer.SustainSlot
