module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

@[expose] public section

/- Gravity XXII. Local implications. All quantitative and spectral limit claims
   remain outside this file. -/
namespace G22
open scoped MatrixOrder ComplexOrder
open Matrix
abbrev Job (I : Type) := Matrix I I ℂ
section Positive
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F X Y : Job ι}

/-- A larger positive operator controls the kernel, even on singular support. -/
theorem kernel_domination (hx : 0 ≤ X) (hxf : X ≤ F) (Z : Job ι)
    (hz : F * Z = 0) : X * Z = 0 := by
  have h := star_left_conjugate_nonneg (sub_nonneg.mpr hxf) Z
  rw [mul_sub, sub_mul, mul_assoc (star Z) F Z, hz, mul_zero, zero_sub,
      neg_nonneg] at h
  have e := le_antisymm h (star_left_conjugate_nonneg hx Z)
  let S := CFC.sqrt X
  have ss : S * S = X := CFC.sqrt_mul_sqrt_self X hx
  have sh : star S = S := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg X)).star_eq
  have sz : S * Z = 0 := by
    apply star_mul_self_eq_zero.mp
    rw [star_mul, sh, ← mul_assoc, mul_assoc (star Z) S S, ss]
    exact e
  rw [← ss, mul_assoc, sz, mul_zero]

/-- Positive sandwich injectivity with a common support bound.
    No inverse and no positive-definite hypothesis are needed. -/
theorem sandwich_unique (hx : 0 ≤ X) (hy : 0 ≤ Y) (hxf : X ≤ F) (hyf : Y ≤ F)
    (eq : X * F * X = Y * F * Y) : X = Y := by
  let S := CFC.sqrt F
  have hf := hx.trans hxf
  have ss : S * S = F := CFC.sqrt_mul_sqrt_self F hf
  have sh : star S = S := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg F)).star_eq
  have px : 0 ≤ S * X * S := by
    simpa only [sh] using star_left_conjugate_nonneg hx S
  have py : 0 ≤ S * Y * S := by
    simpa only [sh] using star_left_conjugate_nonneg hy S
  have sq (A : Job ι) : (S * A * S) * (S * A * S) = S * (A * F * A) * S := by
    rw [← ss]
    simp only [mul_assoc]
  have e := congrArg (fun A => S * A * S) eq
  change S * (X * F * X) * S = S * (Y * F * Y) * S at e
  rw [← sq, ← sq] at e
  have d := congrArg CFC.sqrt e
  rw [CFC.sqrt_mul_self _ px, CFC.sqrt_mul_self _ py] at d
  let D := X - Y
  have dh : star D = D := by
    simp only [D, star_sub, (IsSelfAdjoint.of_nonneg hx).star_eq,
      (IsSelfAdjoint.of_nonneg hy).star_eq]
  have dz (Z : Job ι) (z : S * Z = 0) : D * Z = 0 := by
    have f : F * Z = 0 := by rw [← ss, mul_assoc, z, mul_zero]
    rw [show D = X - Y from rfl, sub_mul, kernel_domination hx hxf Z f,
        kernel_domination hy hyf Z f, sub_zero]
  have p : S * (D * S) = 0 := by
    rw [← mul_assoc, show D = X - Y from rfl, mul_sub, sub_mul, d, sub_self]
  have q : D * S = 0 := by
    apply star_mul_self_eq_zero.mp
    rw [star_mul, dh, mul_assoc, dz _ p, mul_zero]
  have r : S * D = 0 := by
    have w := congrArg star q
    simpa only [star_mul, dh, sh, star_zero] using w
  apply sub_eq_zero.mp
  change D = 0
  exact star_mul_self_eq_zero.mp (by rw [dh, dz D r])

/-- The commutant step in the rate argument. If F and XFX are invariant
    under conjugating a second leg, then X is invariant too. -/
theorem invariant_under (hx : 0 ≤ X) (hxf : X ≤ F)
    (U : Job ι) (unit : U * star U = 1)
    (fixF : star U * F * U = F)
    (fixQ : star U * (X * F * X) * U = X * F * X) :
    star U * X * U = X := by
  have u : U * F * star U = F := by
    calc
      _ = U * (star U * F * U) * star U := by rw [fixF]
      _ = (U * star U) * F * (U * star U) := by simp only [mul_assoc]
      _ = F := by rw [unit, one_mul, mul_one]
  have h := star_left_conjugate_nonneg (sub_nonneg.mpr hxf) U
  rw [mul_sub, sub_mul, fixF, sub_nonneg] at h
  apply sandwich_unique (star_left_conjugate_nonneg hx U) hx h hxf
  calc
    _ = star U * (X * (U * F * star U) * X) * U := by simp only [mul_assoc]
    _ = _ := by rw [u, fixQ]

end Positive


section Slices
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def liftA (K : Job A) : Job (A × B) :=
  Matrix.of fun p q => if p.2 = q.2 then K p.1 q.1 else 0
def liftB (K : Job B) : Job (A × B) :=
  Matrix.of fun p q => if p.1 = q.1 then K p.2 q.2 else 0
def block (K : Job (A × B)) (b c : B) : Job A :=
  Matrix.of fun i j => K (i,b) (j,c)
def turn (R : Job (A × B)) (K : Job A) := R * liftA K * R

/-- The matrix slice statement obtained after polarizing product inputs.
    It is a hypothesis in this formalization. -/
def Replace (R : Job (A × B)) : Prop :=
  ∀ (K : Job A) (b c : B), ∃ L : Job A,
    turn R (block (turn R K) b c) = liftA L

omit [Fintype A] [Fintype B] in
theorem lift_one : (liftA (1 : Job A) : Job (A × B)) = 1 := by
  ext ⟨i,b⟩ ⟨j,c⟩
  simp only [liftA, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : b = c <;> simp [h]

omit [Fintype A] [DecidableEq A] in
theorem lift_sum (f : B → Job A) :
    (liftA (∑ b, f b) : Job (A × B)) = ∑ b, liftA (f b) := by
  ext ⟨i,b⟩ ⟨j,c⟩
  by_cases h : b = c <;> simp [Matrix.sum_apply, liftA, h]

omit [Fintype A] [Fintype B] [DecidableEq A] in
theorem block_lift (L : Job A) (b : B) : block (liftA L) b b = L := by
  ext
  simp [block, liftA]

def partialB (R : Job (A × B)) := ∑ b : B, block (R * R) b b

/-- The second sandwich is supported on one leg only. -/
theorem partial_sandwich [Nonempty B] (R : Job (A × B)) (hr : Replace R) :
    ∃ Q : Job A, (R * R) * liftA (partialB R) * (R * R) = liftA Q := by
  have h : ∀ b : B, ∃ L : Job A, turn R (block (R * R) b b) = liftA L := by
    intro b
    simpa only [turn, lift_one, mul_one] using hr 1 b b
  choose L hL using h
  have one : turn R (partialB R) = liftA (∑ b, L b) := by
    unfold partialB turn
    rw [lift_sum, Finset.mul_sum, Finset.sum_mul, lift_sum]
    exact Finset.sum_congr rfl fun b _ => hL b
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨Q,hQ⟩ := hr (partialB R) b b
  rw [one, block_lift] at hQ
  refine ⟨Q, ?_⟩
  calc
    _ = R * turn R (partialB R) * R := by simp only [turn, mul_assoc]
    _ = _ := by rw [one]; exact hQ

-- An operator on either leg at once is scalar.
omit [Fintype A] [Fintype B] in
theorem both_scalar [Nonempty A] [Nonempty B] (K : Job A) (L : Job B)
    (eq : liftA K = liftB L) : ∃ z : ℂ, (liftA K : Job (A × B)) = z • 1 := by
  obtain ⟨b₀⟩ := ‹Nonempty B›
  refine ⟨L b₀ b₀, ?_⟩
  ext ⟨i,b⟩ ⟨j,c⟩
  have h := congrArg (fun M : Job (A × B) => M (i,b₀) (j,b₀)) eq
  simp only [liftA, liftB, Matrix.of_apply, ite_true] at h
  simp only [liftA, Matrix.of_apply, h]
  by_cases hb : b = c <;> by_cases hi : i = j <;>
    simp [hb, hi]

end Slices


section Twirl
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Λ : Type} [Fintype Λ]
/-- A sum of conjugates including the identity dominates the input. -/
theorem twirl_dominates (X : Job ι) (hx : 0 ≤ X) (u : Λ → Job ι)
    (i : Λ) (hi : u i = 1) : X ≤ ∑ j, star (u j) * X * u j := by
  have h := Finset.single_le_sum (f := fun j => star (u j) * X * u j)
    (fun j _ => star_left_conjugate_nonneg hx (u j)) (Finset.mem_univ i)
  simpa only [hi, star_one, one_mul, mul_one] using h

theorem twirl_commutant (X : Job ι) (hx : 0 ≤ X) (u : Λ → Job ι)
    (i : Λ) (hi : u i = 1) (F : Job ι)
    (hF : F = ∑ j, star (u j) * X * u j)
    (U : Job ι) (unit : U * star U = 1)
    (fixF : star U * F * U = F)
    (fixQ : star U * (X * F * X) * U = X * F * X) :
    star U * X * U = X := by
  apply invariant_under hx _ U unit fixF fixQ
  rw [hF]
  exact twirl_dominates X hx u i hi

end Twirl

section Basis
variable {A B : Type} [DecidableEq B]
/-- Entrywise form of invariance under re-labelling the second leg and
    multiplying any one of its basis vectors by minus one. -/
def BlindB (X : Job (A × B)) : Prop :=
  (∀ (p : Equiv.Perm B) a b c d, X (a,p b) (c,p d) = X (a,b) (c,d)) ∧
  (∀ a b c d, b ≠ d → X (a,b) (c,d) = -X (a,b) (c,d))
theorem blind_lift [Nonempty B] (X : Job (A × B)) (h : BlindB X) :
    ∃ K : Job A, X = liftA K := by
  obtain ⟨b₀⟩ := ‹Nonempty B›
  refine ⟨block X b₀ b₀, ?_⟩
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [liftA, block, Matrix.of_apply]
  by_cases hb : b = d
  · subst d
    simpa using h.1 (Equiv.swap b₀ b) a b₀ c b₀
  · simp only [hb, ite_false]
    have ht : (2 : ℂ) * X (a,b) (c,d) = 0 := by
      rw [two_mul, ← sub_neg_eq_add, ← h.2 a b c d hb, sub_self]
    exact (mul_eq_zero.mp ht).resolve_left two_ne_zero
end Basis

section Restoration
variable {α : Type} (F : α → α)

/-- Local change of basis, applied once on the odd side of a graph. -/
def dress (p : Bool) (v : α) := if p then F v else v
theorem cancel_frame (h : Function.Involutive F) (p : Bool) (v : α) :
    dress F (!p) (F v) = dress F p v := by
  cases p <;> simp [dress, h v]

inductive Arrival {V : Type} (E : V → V → Prop) (start : V) (input : α) :
    V → α → Prop where
  | here : Arrival E start input start input
  | hop {x y v} : Arrival E start input x v → E x y → Arrival E start input y (F v)

/-- Every walk, including ones with arbitrary repetitions, restores the
    transported job between sites of equal color. -/
theorem walk_invariant {V : Type} (h : Function.Involutive F)
    (E : V → V → Prop) (p : V → Bool) (flip : ∀ x y, E x y → p y = !(p x))
    {s t : V} {a b : α} (arr : Arrival F E s a t b) :
    dress F (p t) b = dress F (p s) a := by
  induction arr with
  | here => rfl
  | @hop x y v _ e ih =>
    rw [flip x y e, cancel_frame F h, ih]

theorem same_color {V : Type} (h : Function.Involutive F)
    (E : V → V → Prop) (p : V → Bool) (flip : ∀ x y, E x y → p y = !(p x))
    {s t : V} {a b : α} (arr : Arrival F E s a t b) (same : p t = p s) :
    b = a := by
  have e := walk_invariant F h E p flip arr
  rw [same] at e
  cases hs : p s <;> rw [hs] at e
  · exact e
  · exact h.injective e
end Restoration


section Claw
variable {A B : Type} (f : A → A) (g : B → B)
abbrev Claw (D : Type) := D × D × D × D
def onJob : A ⊕ B → A ⊕ B
  | .inl a => .inl (f a)
  | .inr b => .inr (g b)
def bHop (w : Claw (A ⊕ B)) : Claw (A ⊕ B) :=
  (onJob f g w.2.1, onJob f g w.1, w.2.2)
def cHop (w : Claw (A ⊕ B)) : Claw (A ⊕ B) :=
  (onJob f g w.2.2.1, w.2.1, onJob f g w.1, w.2.2.2)
def dHop (w : Claw (A ⊕ B)) : Claw (A ⊕ B) :=
  (onJob f g w.2.2.2, w.2.1, w.2.2.1, onJob f g w.1)
def launch (a b : A) (c d : B) : Claw (A ⊕ B) :=
  (.inl a, .inl b, .inr c, .inr d)
def route₁ (w : Claw (A ⊕ B)) := dHop f g (bHop f g (cHop f g w))
def route₂ (w : Claw (A ⊕ B)) := cHop f g (bHop f g (dHop f g w))


theorem claw_value₁ (hf : Function.Involutive f) (hg : Function.Involutive g)
    (a b : A) (c d : B) :
    route₁ f g (launch a b c d) = (.inr (g d), .inr c, .inl (f a), .inl b) := by
  simp [route₁, bHop, cHop, dHop, onJob, launch, hf b, hg c]

theorem claw_value₂ (hf : Function.Involutive f) (hg : Function.Involutive g)
    (a b : A) (c d : B) :
    route₂ f g (launch a b c d) = (.inr (g c), .inr d, .inl b, .inl (f a)) := by
  simp [route₂, bHop, cHop, dHop, onJob, launch, hf b, hg d]

/-- Two shortest legal star words. Both like pairs transpose, with the
    plus pair in the relative frame of the two adjacent starting sites. -/
theorem claw_swap (hf : Function.Involutive f) (hg : Function.Involutive g)
    (a b : A) (c d : B) :
    route₁ f g (launch a b c d) = route₂ f g (launch (f b) (f a) d c) := by
  rw [claw_value₁ f g hf hg, claw_value₂ f g hf hg, hf b]

theorem claw_agree (hf : Function.Involutive f) (hg : Function.Involutive g)
    (a b : A) (c d : B) :
    route₁ f g (launch a b c d) = route₂ f g (launch a b c d) ↔ f a=b ∧ c=d := by
  rw [claw_value₁ f g hf hg, claw_value₂ f g hf hg]
  simp only [Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq, hg.injective.eq_iff]
  constructor
  · intro h
    exact ⟨h.2.2.1, h.2.1⟩
  · intro h
    exact ⟨h.2.symm, h.2, h.1, h.1.symm⟩
end Claw

section SectorSplit
variable {A B H : Type} (f : A → A) (g : B → B)
/-- In sector-following coordinates the common factor moves across,
    so in physical slots it remains at its original site. -/
def splitR (w : (A × H) × (B × H)) :=
  ((f w.1.1,w.2.2), (g w.2.1,w.1.2))

theorem split_involutive (hf : Function.Involutive f) (hg : Function.Involutive g) :
    Function.Involutive (splitR (H:=H) f g) := by
  rintro ⟨⟨a,x⟩,⟨b,y⟩⟩
  simp [splitR, hf a, hg b]

theorem two_steps (hf : Function.Involutive f) (a : A × H) (b c : B × H) :
    (splitR f g ((splitR f g (a,b)).1,c)).1 = (a.1,c.2) := by
  simp [splitR, hf a.1]

theorem middle_blind (a : A × H) (b c mid : B × H) :
    (splitR f g ((splitR f g (a,b)).1,c)).1 =
      (splitR f g ((splitR f g (a,mid)).1,c)).1 := rfl
end SectorSplit


section Intertwining
variable {ι : Type} [Fintype ι] {T : Type} [Fintype T]

/-- A local change of frame that intertwines all comparison projectors
    also intertwines their sum weighted by arbitrary commuting-with-frame
    generators. The generators need not commute with one another. -/
theorem work_frame (W : Job ι) (P Q K : T → Job ι)
    (hp : ∀ i, W * P i = Q i * W)
    (hk : ∀ i, W * K i = K i * W) :
    W * (∑ i, P i * K i) = (∑ i, Q i * K i) * W := by
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, hp i, mul_assoc, hk i, mul_assoc]

variable [DecidableEq ι]
theorem all_orders (W H G : Job ι) (h : W * H = G * W) (n : ℕ) :
    W * H^n = G^n * W := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, h, mul_assoc]

theorem local_use (W H G V : Job ι) (h : W * H = G * W) (v : W * V = V)
    (n : ℕ) : W * (H^n * V) = G^n * V := by
  rw [← mul_assoc, all_orders W H G h, mul_assoc, v]
end Intertwining

#print axioms kernel_domination
#print axioms sandwich_unique
#print axioms invariant_under
#print axioms lift_one
#print axioms lift_sum
#print axioms block_lift
#print axioms partial_sandwich
#print axioms both_scalar
#print axioms twirl_dominates
#print axioms twirl_commutant
#print axioms blind_lift
#print axioms cancel_frame
#print axioms walk_invariant
#print axioms same_color
#print axioms claw_value₁
#print axioms claw_value₂
#print axioms claw_swap
#print axioms claw_agree
#print axioms split_involutive
#print axioms two_steps
#print axioms middle_blind
#print axioms work_frame
#print axioms all_orders
#print axioms local_use
end G22
