module

public import Distinctions.Observer.WitnessSharp
public import Distinctions.Observer.WitnessTrace

@[expose] public section

/-!
# Real states and the two sectors of a sharp test

The trace in this file is the ordinary matrix trace. A preparation is
positive semidefinite with trace one. Both sign preparations are constructed
explicitly, with separate normalizations even at unequal multiplicities.
-/
namespace Distinctions.Observer.Witness
open Matrix
noncomputable section

variable {n ι κ : Type} [Fintype n] [DecidableEq n] {A B : Mat n}

def State (R : Mat n) : Prop := R.PosSemidef ∧ R.trace = 1

def normState (R : Mat n) : Mat n := (R.trace)⁻¹ • R

theorem trace_pos (p : A.PosSemidef) (h : A ≠ 0) : 0 < A.trace := by
  let v (i : n) : n → ℝ := Pi.single i (1 : ℝ)
  have e (i : n) : star (v i) ⬝ᵥ A *ᵥ v i = A i i := by
    rw [star_trivial, show v i = Pi.single i (1 : ℝ) from rfl, single_dotProduct, one_mul]
    change A i ⬝ᵥ Pi.single i 1 = _
    rw [dotProduct_single, mul_one]
  have ge (i : n) : 0 ≤ A i i := by rw [← e]; exact p.2 _
  change 0 < ∑ i, A i i
  apply Finset.sum_pos'
  · exact fun i _ => ge i
  · by_contra! neg
    apply h
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [zero_mulVec, ← p.dotProduct_mulVec_zero_iff]
    exact (e i).trans (le_antisymm (neg i (Finset.mem_univ _)) (ge i))

omit [DecidableEq n] in
theorem positive_scale (p : A.PosSemidef) (r : ℝ) (hr : 0 ≤ r) :
    PosSemidef (r • A) := by
  constructor
  · show (r • A)ᴴ = _
    rw [conjTranspose_smul, star_trivial, p.1.eq]
  · intro v
    rw [smul_mulVec_assoc, dotProduct_smul]
    exact mul_nonneg hr (p.2 v)

theorem normalized (p : A.PosSemidef) (h : A ≠ 0) : State (normState A) := by
  have t := trace_pos p h
  refine ⟨positive_scale p _ (inv_nonneg.mpr t.le), ?_⟩
  rw [normState, trace_smul, smul_eq_mul, inv_mul_cancel₀ t.ne']

omit [DecidableEq n] in
theorem norm_zero (e : (A*B).trace = 0) : (normState A * B).trace = 0 := by
  rw [normState, Matrix.smul_mul, trace_smul, e, smul_zero]

theorem sector_answers (a : Sharp A) (h : A ≠ -1) :
    State (normState (1+A)) ∧ (normState (1+A) * A).trace = 1 := by
  have good := normalized a.sector (show 1+A ≠ 0 by
    rw [add_comm, Ne, add_eq_zero_iff_eq_neg]; exact h)
  refine ⟨good, ?_⟩
  rw [normState, Matrix.smul_mul, add_mul, one_mul, a.sq, add_comm A]
  exact good.2

/-- The two lists may be indexed differently. -/
structure Pair (ι κ n : Type) [Fintype n] [DecidableEq n] where
  G : ι → Mat n
  L : κ → Mat n
  g : ∀ i, Sharp (G i)
  l : ∀ j, Sharp (L j)
  gg : ∀ {i a}, i ≠ a → Anti (G i) (G a)
  ll : ∀ {b j}, b ≠ j → Anti (L b) (L j)
  gl : ∀ i j, Com (G i) (L j)

namespace Pair
variable (F : Pair ι κ n)

/-- Instantiate the abstract cyclic-trace argument over actual real matrices. -/
def model : Model ι κ (Mat n) ℝ where
  G := F.G
  L := F.L
  unit := 1
  tr := Matrix.trace
  scale := (· • ·)
  assoc := mul_assoc
  unit_mul := one_mul
  mul_unit := mul_one
  neg_mul := neg_mul
  mul_neg := mul_neg
  neg_neg := neg_neg
  mul_add := mul_add
  mul_sub := mul_sub
  mul_scale r x y := Matrix.mul_smul x r y
  cyclic := Matrix.trace_mul_comm
  tr_add := Matrix.trace_add
  tr_sub := Matrix.trace_sub
  tr_neg := Matrix.trace_neg
  tr_scale := fun r x => Matrix.trace_smul r x
  zero_add_zero := zero_add 0
  sub_self := sub_self
  scale_zero := mul_zero
  neg_zero := neg_zero
  neg_sub := neg_sub
  neg_fix_zero := by intros; linarith
  G_sq i := (F.g i).sq
  L_sq i := (F.l i).sq
  GG := F.gg
  LL := F.ll
  «GL» := F.gl

def Agree (X Y : Mat n) : Prop :=
  ∀ Z, F.model.Span Z → (X*Z).trace = (Y*Z).trace

/-- A pair of genuine preparations invisible to every listed question,
separated perfectly by one sharp test fixed by Q. -/
def Hidden (T : Channel n) : Prop :=
  ∃ X Y Z : Mat n, State X ∧ State Y ∧ F.Agree X Y ∧ Sharp Z ∧ T.Q Z = Z ∧
    (X*Z).trace = 1 ∧ (Y*Z).trace = -1

theorem hide {T : Channel n} (a : Sharp A) (fixed : T.Q A = A)
    (plus : A ≠ 1) (minus : A ≠ -1)
    (agree : F.Agree (normState (1+A)) (normState (1+ -A))) : F.Hidden T := by
  obtain ⟨u,p⟩ := sector_answers a minus
  obtain ⟨v,m⟩ := sector_answers a.neg (fun e => plus (neg_injective e))
  refine ⟨_,_,A,u,v,agree,a,fixed,p,?_⟩
  rw [mul_neg, trace_neg] at m
  exact neg_eq_iff_eq_neg.mp m

theorem from_empty [Nonempty n] {T : Channel n} (a : Sharp A) (fixed : T.Q A = A)
    (blind : ∀ Z, F.model.Span Z → (A*Z).trace = 0) : F.Hidden T := by
  have tr := blind 1 .one
  rw [mul_one] at tr
  have one : (1 : Mat n).trace ≠ 0 := by
    rw [trace_one]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply F.hide a fixed
  · intro e; rw [e] at tr; exact one tr
  · intro e; rw [e, trace_neg, neg_eq_zero] at tr; exact one tr
  intro Z z
  simp only [normState, Matrix.smul_mul, trace_smul, trace_add, trace_neg, tr,
    neg_zero, add_mul, one_mul, neg_mul, blind Z z]

end Pair
end
end Distinctions.Observer.Witness
