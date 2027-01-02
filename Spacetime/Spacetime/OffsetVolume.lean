module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# ReturnHome XVII, fixed graph and staggered first returns

The fixed undirected graph allows x ↔ x + a and x ↔ D x. A single cycle
of the first move suffices for the renewal calculation. The map D may be
arbitrary. A physical contact interpretation additionally requires that a
matching offset first recurs after two contacts per index step.
-/

namespace Distinctions.OffsetVolume

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def offset (D : G → G) (x : G) : G := D x - x

def offsets (D : G → G) : Finset G := Finset.univ.image (offset D)

theorem mem_offsets (D : G → G) (x : G) : offset D x ∈ offsets D :=
  Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩

/-- The graph at one phase. An edge may be traversed in either direction. -/
def Adj (a : G) (D : G → G) (x y : G) : Prop :=
  y = x + a ∨ x = y + a ∨ y = D x ∨ x = D y

/-- A path of length at most r, allowing unused radius at the origin. -/
inductive Reach (a : G) (D : G → G) (x : G) : ℕ → G → Prop where
  | stay (r : ℕ) : Reach a D x r x
  | step {r : ℕ} {y z : G} : Reach a D x r y → Adj a D y z → Reach a D x (r + 1) z

noncomputable def ball (a : G) (D : G → G) (x : G) (r : ℕ) : Finset G := by
  classical
  exact Finset.univ.filter (Reach a D x r)

omit [DecidableEq G] in
@[simp] theorem mem_ball {a : G} {D : G → G} {x y : G} {r : ℕ} :
    y ∈ ball a D x r ↔ Reach a D x r y := by
  classical
  simp [ball]

/-- Use a separate coordinate for a even if a also occurs among the offsets. -/
def generator (a : G) (D : G → G) : Option ↥(offsets D) → G
  | none => a
  | some d => d.val

theorem Adj.signed {a : G} {D : G → G} {x y : G} (h : Adj a D x y) :
    ∃ (i : Option ↥(offsets D)) (s : ℤ), (s = 1 ∨ s = -1) ∧
      y = x + s • generator a D i := by
  rcases h with e | e | e | e
  · exact ⟨none, 1, Or.inl rfl, by simpa [generator] using e⟩
  · refine ⟨none, -1, Or.inr rfl, ?_⟩
    simp [e, generator]
  · refine ⟨some ⟨_, mem_offsets D x⟩, 1, Or.inl rfl, ?_⟩
    simp [generator, offset, e]
  · refine ⟨some ⟨_, mem_offsets D y⟩, -1, Or.inr rfl, ?_⟩
    simp [generator, offset, e]

/-- The signed ledger determines the endpoint, even when its entries do
not determine a legal order of traversal. -/
theorem Reach.ledger {a : G} {D : G → G} {x y : G} {r : ℕ} (h : Reach a D x r y) :
    ∃ c : Option ↥(offsets D) → ℤ, (∀ i, -(r : ℤ) ≤ c i ∧ c i ≤ r) ∧
      x + ∑ i, c i • generator a D i = y := by
  induction h with
  | stay r => exact ⟨fun _ => 0, by intro i; dsimp; omega, by simp⟩
  | @step r y z _ edge ih =>
    obtain ⟨c, bound, total⟩ := ih
    obtain ⟨j, s, sign, eq⟩ := edge.signed
    refine ⟨fun i => c i + if i = j then s else 0, ?_, ?_⟩
    · intro i
      have := bound i
      dsimp
      split <;> omega
    · simp only [add_zsmul, Finset.sum_add_distrib, ← add_assoc, total, ite_smul,
        zero_smul, Fintype.sum_ite_eq']
      exact eq.symm

theorem volume (a : G) (D : G → G) (x : G) (r : ℕ) :
    (ball a D x r).card ≤ (2 * r + 1) ^ ((offsets D).card + 1) := by
  let I := Finset.Icc (-(r : ℤ)) (r : ℤ)
  let encode (c : Option ↥(offsets D) → ↥I) := x + ∑ i, (c i).val • generator a D i
  have incl : ball a D x r ⊆ Finset.univ.image encode := by
    intro y hy
    obtain ⟨c, bound, total⟩ := (mem_ball.mp hy).ledger
    exact Finset.mem_image.mpr
      ⟨fun i => ⟨c i, Finset.mem_Icc.mpr (bound i)⟩, Finset.mem_univ _, total⟩
  have count : I.card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  refine (Finset.card_le_card incl).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_coe,
    Fintype.card_coe, count]

/-- Forward traversal by a is transitive. -/
def Cycle (a : G) : Prop := ∀ x y : G, ∃ n : ℕ, x + n • a = y

theorem zmod_cycle (m : ℕ) [NeZero m] : Cycle (1 : ZMod m) := by
  intro x y
  refine ⟨(y - x).val, ?_⟩
  rw [nsmul_one, ZMod.natCast_zmod_val]
  abel

namespace Cycle

variable {a : G} (h : Cycle a) (D : G → G)

omit [Fintype G] [DecidableEq G] in
theorem returns (h : Cycle a) (D : G → G) (x : G) :
    ∃ n : ℕ, 0 < n ∧ offset D (x + n • a) = offset D x := by
  obtain ⟨n, e⟩ := h (x + a) x
  refine ⟨1 + n, by omega, ?_⟩
  rw [add_nsmul, one_smul, ← add_assoc, e]

/-- First positive index distance to an equal offset, including a full
turn when a label occurs just once. -/
noncomputable def gap (h : Cycle a) (D : G → G) (x : G) : ℕ :=
  Nat.find (h.returns D x)

omit [Fintype G] in
theorem gap_spec (h : Cycle a) (D : G → G) (x : G) :
    0 < h.gap D x ∧ offset D (x + h.gap D x • a) = offset D x :=
  Nat.find_spec (h.returns D x)

omit [Fintype G] in
theorem gap_le (h : Cycle a) (D : G → G) (x : G) {n : ℕ} (pos : 0 < n)
    (hit : offset D (x + n • a) = offset D x) : h.gap D x ≤ n :=
  Nat.find_min' (h.returns D x) ⟨pos, hit⟩

/- Distinct starting points with one label have disjoint half-open
return arcs. The longer elapsed time yields a premature hit. -/
omit [Fintype G] in
private theorem ordered (h : Cycle a) (D : G → G) {x y : G} {i j : ℕ}
    (hi : i < h.gap D x) (same : offset D x = offset D y)
    (meet : x + i • a = y + j • a) : i ≤ j := by
  by_contra! lt
  have at_y : x + (i - j) • a = y := by
    apply add_right_cancel (b := j • a)
    rw [add_assoc, ← add_nsmul, Nat.sub_add_cancel lt.le, meet]
  have cut := h.gap_le D x (Nat.sub_pos_of_lt lt) (by rw [at_y, same])
  omega

/-- Label each tick by the offset at departure and its current index. -/
noncomputable def tick (h : Cycle a) (D : G → G) :
    (Σ x, Fin (h.gap D x)) → G × ↥(offsets D)
  | ⟨x, i⟩ => (x + i.val • a, ⟨offset D x, mem_offsets D x⟩)

theorem tick_injective (h : Cycle a) (D : G → G) : Function.Injective (h.tick D) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ eq
  have meet : x + i.val • a = y + j.val • a := congrArg Prod.fst eq
  have same : offset D x = offset D y := congrArg (fun p => p.2.val) eq
  have time : i.val = j.val := Nat.le_antisymm
    (h.ordered D i.isLt same meet) (h.ordered D j.isLt same.symm meet.symm)
  rw [time] at meet
  have eqxy : x = y := add_right_cancel meet
  subst y
  rw [Fin.ext time]

/-- Starting at an occurrence of the label, remove completed return arcs
until the target lies inside the remaining arc. -/
theorem tick_surjective (h : Cycle a) (D : G → G) : Function.Surjective (h.tick D) := by
  rintro ⟨y, d⟩
  obtain ⟨x, _, dx⟩ := Finset.mem_image.mp d.property
  obtain ⟨n, e⟩ := h x y
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases first : n < h.gap D x
    · exact ⟨⟨x, ⟨n, first⟩⟩, Prod.ext e (Subtype.ext dx)⟩
    · have spec := h.gap_spec D x
      refine ih (n - h.gap D x) (by omega) (x + h.gap D x • a) (Finset.mem_univ _) (spec.2.trans dx) ?_
      rw [add_assoc, ← add_nsmul, Nat.add_sub_of_le (by omega), e]

/-- Each label accounts for exactly one circuit, proved without a
hypothesis on the sum of the gaps or on the return permutation. -/
theorem sum_gap (h : Cycle a) (D : G → G) :
    ∑ x, h.gap D x = Fintype.card G * (offsets D).card := by
  have e := Equiv.ofBijective (h.tick D) ⟨h.tick_injective D, h.tick_surjective D⟩
  simpa only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_prod, Fintype.card_coe]
    using Fintype.card_congr e

/-- Uniform-origin mean 2K, in exact integer units after clearing the
number of origins. -/
theorem contact_total (h : Cycle a) (D : G → G) :
    ∑ x, 2 * h.gap D x = Fintype.card G * (2 * (offsets D).card) := by
  rw [← Finset.mul_sum, h.sum_gap D]
  ring

/-- The first-return map is a permutation. Colliding endpoints would give
colliding ticks one step earlier, at the last index of each return arc. -/
theorem return_bijective (h : Cycle a) (D : G → G) :
    Function.Bijective (fun x => x + h.gap D x • a) := by
  apply Function.Injective.bijective_of_finite
  intro x y e
  have hx := h.gap_spec D x
  have hy := h.gap_spec D y
  change x + h.gap D x • a = y + h.gap D y • a at e
  have same := hx.2.symm.trans ((congrArg (offset D) e).trans hy.2)
  have meet : x + (h.gap D x - 1) • a = y + (h.gap D y - 1) • a := by
    apply add_right_cancel (b := (1 : ℕ) • a)
    rw [add_assoc, add_assoc, ← add_nsmul, ← add_nsmul,
      Nat.sub_add_cancel hx.1, Nat.sub_add_cancel hy.1, e]
  let last (z : G) : Σ z, Fin (h.gap D z) :=
    ⟨z, h.gap D z - 1, Nat.sub_lt (h.gap_spec D z).1 Nat.zero_lt_one⟩
  have eq : h.tick D (last x) = h.tick D (last y) := Prod.ext meet (Subtype.ext same)
  exact congrArg Sigma.fst (h.tick_injective D eq)

/-- Even one ball exceeding the quadratic ceiling forces at least four
contacts per uniform origin. This finite statement needs no growth limit. -/
theorem cubic_price (h : Cycle a) (D : G → G) (x : G) (r : ℕ)
    (large : (2 * r + 1) ^ 2 < (ball a D x r).card) :
    2 ≤ (offsets D).card ∧ Fintype.card G * 4 ≤ ∑ y, 2 * h.gap D y := by
  have two : 2 ≤ (offsets D).card := by
    by_contra! few
    have small := Nat.pow_le_pow_right (n := 2 * r + 1) (by omega)
      (show (offsets D).card + 1 ≤ 2 by omega)
    exact (not_lt_of_ge ((volume a D x r).trans small)) large
  refine ⟨two, ?_⟩
  rw [h.contact_total]
  exact Nat.mul_le_mul_left _ (by omega)

end Cycle

/-- Exact joint statement on an m-cycle for arbitrary D, including
permutations. The fixed graph and staggered test use the same offsets. -/
theorem cycle_law (m : ℕ) [NeZero m] (D : ZMod m → ZMod m) (x : ZMod m) (r : ℕ) :
    (ball 1 D x r).card ≤ (2 * r + 1) ^ ((offsets D).card + 1) ∧
    ∑ y, 2 * (zmod_cycle m).gap D y = m * (2 * (offsets D).card) := by
  exact ⟨volume 1 D x r, by simpa only [ZMod.card] using (zmod_cycle m).contact_total D⟩

end Distinctions.OffsetVolume
