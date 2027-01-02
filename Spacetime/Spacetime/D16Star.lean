module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Independent crossing attempts. In the application, the two label sets
index eigenbases of the two one-attempt success effects. Each entry is
the mass of a successful output on the other effect's eigenvector. -/
namespace Bind16.Star

variable {X Y : Type*} [Fintype X] [Fintype Y]

structure Gate (X Y : Type*) [Fintype X] [Fintype Y] where
  mass : X → Y → ℝ
  pos : ∀ i j, 0 ≤ mass i j
  budget : (∑ i, ∑ j, mass i j) ≤ 1

def rate (A : Gate X Y) (i : X) := ∑ j, A.mass i j

def roundTrip (A : Gate X Y) (B : Gate Y X) (i : X) :=
  ∑ j, A.mass i j * rate B j

theorem rateBounds (A : Gate X Y) (i : X) : 0 ≤ rate A i ∧ rate A i ≤ 1 := by
  have h : ∀ j, 0 ≤ rate A j := fun j => Finset.sum_nonneg fun l _ => A.pos j l
  exact ⟨h i, le_trans (Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)) A.budget⟩

theorem fromRoundTrip (A : Gate X Y) (B : Gate Y X)
    {c : ℝ} (h : ∀ i, c ≤ roundTrip A B i) (i : X) : c ≤ rate A i := by
  exact le_trans (h i) (Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_right (A.pos i j) (rateBounds B j).2)

theorem residual (B : Gate Y X) {c : ℝ} (floor : ∀ j, c ≤ rate B j) (j : Y) :
    rate B j ≤ 1 - (Fintype.card Y - 1 : ℝ) * c := by
  have h := Finset.single_le_sum (f := fun z => rate B z - c)
    (fun z _ => sub_nonneg.mpr (floor z)) (Finset.mem_univ j)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have b : (∑ z, rate B z) ≤ 1 := B.budget
  linarith only [h,b]

/-- The sharp inequality and the equality constraint on the forward effect. -/
theorem forward [Nonempty X] [Nonempty Y] (A : Gate X Y) (B : Gate Y X)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, c ≤ roundTrip A B i)
    (k : ∀ j, c ≤ roundTrip B A j) :
    (Fintype.card X + Fintype.card Y - 1 : ℝ) * c ≤ 1 ∧
    ((Fintype.card X + Fintype.card Y - 1 : ℝ) * c = 1 →
      ∀ i, (Fintype.card X : ℝ) * rate A i = 1) := by
  let m := (Fintype.card X : ℝ)
  let u := 1 - (Fintype.card Y - 1 : ℝ) * c
  have rb : ∀ j, rate B j ≤ u := residual B (fromRoundTrip B A k)
  obtain ⟨j⟩ := ‹Nonempty Y›
  have hu : 0 ≤ u := (rateBounds B j).1.trans (rb j)
  have each : ∀ i ∈ Finset.univ, c ≤ rate A i * u := by
    intro i _
    unfold rate
    rw [Finset.sum_mul]
    exact le_trans (h i) (Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (rb z) (A.pos i z))
  have s : (∑ i, rate A i * u) ≤ u := by
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left hu A.budget
  have csum : (∑ _ : X, c) = m * c := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have l := Finset.sum_le_sum each
  constructor
  · dsimp [m,u] at *
    linarith only [s,csum,l]
  intro eq i
  have hp : 0 < c := hc.lt_of_ne (by
    intro z
    rw [← z, mul_zero] at eq
    exact zero_ne_one eq)
  have cu : m * c = u := by dsimp [m,u]; linarith only [eq]
  have totals : (∑ _ : X, c) = ∑ i, rate A i * u :=
    le_antisymm l (by rw [csum, cu]; exact s)
  have point := (Finset.sum_eq_sum_iff_of_le each).mp totals i (Finset.mem_univ i)
  rw [← cu] at point
  apply mul_right_cancel₀ hp.ne'
  change m * rate A i * c = 1 * c
  linarith only [point]

/-- At the optimal floor one of the two classes has a single level.
Both one-hop effects are flat on their respective classes. -/
theorem rigidity [Nonempty X] [Nonempty Y] (A : Gate X Y) (B : Gate Y X)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, c ≤ roundTrip A B i)
    (k : ∀ j, c ≤ roundTrip B A j)
    (eq : (Fintype.card X + Fintype.card Y - 1 : ℝ) * c = 1) :
    (∀ i, (Fintype.card X : ℝ) * rate A i = 1) ∧
    (∀ j, (Fintype.card Y : ℝ) * rate B j = 1) ∧
    (Fintype.card X = 1 ∨ Fintype.card Y = 1) := by
  have ea := (forward A B hc h k).2 eq
  have eb := (forward B A hc k h).2 (by rw [add_comm]; exact eq)
  refine ⟨ea,eb,?_⟩
  obtain ⟨i⟩ := ‹Nonempty X›
  have e : roundTrip A B i * Fintype.card Y = rate A i := by
    unfold roundTrip
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_assoc, mul_comm (rate B j), eb j, mul_one]
  have m := mul_le_mul_of_nonneg_right (h i) (Nat.cast_nonneg (Fintype.card Y) : (0:ℝ) ≤ _)
  rw [e] at m
  have u := mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (Fintype.card X) : (0:ℝ) ≤ _)
  rw [ea i] at u
  by_contra! bad
  have xm : 1 < (Fintype.card X : ℝ) := by
    exact_mod_cast (show 1 < Fintype.card X by
      have := Fintype.card_pos (α := X)
      omega)
  have ym : 1 < (Fintype.card Y : ℝ) := by
    exact_mod_cast (show 1 < Fintype.card Y by
      have := Fintype.card_pos (α := Y)
      omega)
  have pc : 0 < c := hc.lt_of_ne (by
    intro z
    rw [← z, mul_zero] at eq
    exact zero_ne_one eq)
  linarith only [mul_pos (mul_pos (sub_pos.mpr xm) (sub_pos.mpr ym)) pc, eq,u]

/-- Uniform transposition with one hub. Both directions attain the floor. -/
theorem attainable [Nonempty X] :
    ∃ (A : Gate X Unit) (B : Gate Unit X),
      (∀ i, roundTrip A B i = 1 / (Fintype.card X : ℝ)) ∧
      (∀ j, roundTrip B A j = 1 / (Fintype.card X : ℝ)) := by
  let p := 1 / (Fintype.card X : ℝ)
  have pos : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos (α := X)
  have p0 : 0 ≤ p := div_nonneg zero_le_one pos.le
  have total : (∑ _ : X, p) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [p]
    field_simp
  let A : Gate X Unit := ⟨fun _ _ => p, fun _ _ => p0, by simp [total]⟩
  let B : Gate Unit X := ⟨fun _ _ => p, fun _ _ => p0, by simp [total]⟩
  refine ⟨A,B,?_,?_⟩
  · intro i
    simp [roundTrip, rate, A, B, total, show 1 / (Fintype.card X : ℝ) = p from rfl]
  · intro j
    change (∑ _ : X, p * (∑ _ : Unit, p)) = p
    rw [← Finset.sum_mul,total,one_mul]
    simp

/-- If q is the crossing trace, A and B are the arrays normalized by q
when q > 0. At q = 0 any normalized arrays represent zero crossing mass. -/
def serves (A : Gate X Y) (B : Gate Y X) (q c : ℝ) : Prop :=
  (∀ i, c ≤ roundTrip A B i * q^2) ∧ (∀ j, c ≤ roundTrip B A j * q^2)

theorem scaled [Nonempty X] [Nonempty Y] (A : Gate X Y) (B : Gate Y X)
    {c q : ℝ} (hc : 0 ≤ c) (ok : serves A B q c) :
    (Fintype.card X + Fintype.card Y - 1 : ℝ) * c ≤ q^2 := by
  by_cases z : q = 0
  · obtain ⟨i⟩ := ‹Nonempty X›
    have zero : c ≤ 0 := by simpa [z] using ok.1 i
    rw [zero.antisymm hc, z]
    simp
  have pos := sq_pos_of_ne_zero z
  have bd := (forward A B (div_nonneg hc pos.le)
    (fun i => (div_le_iff₀ pos).mpr (ok.1 i))
    (fun i => (div_le_iff₀ pos).mpr (ok.2 i))).1
  rw [← mul_div_assoc, div_le_iff₀ pos, one_mul] at bd
  exact bd

def Optimal (A : Gate X Y) (B : Gate Y X) : Prop :=
  (∀ i, (Fintype.card X : ℝ) * rate A i = 1) ∧
  (∀ j, (Fintype.card Y : ℝ) * rate B j = 1) ∧
  (Fintype.card X = 1 ∨ Fintype.card Y = 1)

/-- Sharing a trace budget of two across two sectors cannot improve
the two-attempt score. Equality forces both sectors to spend one. -/
theorem shared [Nonempty X] [Nonempty Y] (A C : Gate X Y) (B D : Gate Y X)
    {c p q : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) (hq : 0 ≤ q) (budget : p+q ≤ 2)
    (first : serves A B p c) (second : serves C D q c) :
    (Fintype.card X + Fintype.card Y - 1 : ℝ) * c ≤ 1 ∧
    ((Fintype.card X + Fintype.card Y - 1 : ℝ) * c = 1 →
      p = 1 ∧ q = 1 ∧ Optimal A B ∧ Optimal C D) := by
  have u := scaled A B hc first
  have v := scaled C D hc second
  constructor
  · rcases le_total p 1 with h|h
    · exact u.trans (by nlinarith only [h,hp])
    · have t : q ≤ 1 := by linarith only [budget,h]
      exact v.trans (by nlinarith only [t,hq])
  intro eq
  rw [eq] at u v
  have a : 1 ≤ p := by nlinarith only [u,hp]
  have b : 1 ≤ q := by nlinarith only [v,hq]
  have pe : p = 1 := by linarith only [a,b,budget]
  have qe : q = 1 := by linarith only [a,b,budget]
  simp only [serves,pe,qe,one_pow,mul_one] at first second
  exact ⟨pe,qe,rigidity A B hc first.1 first.2 eq,rigidity C D hc second.1 second.2 eq⟩

/-- Remove a chosen row of A and bound all other scores using the top
row of B. This also handles singleton label sets. -/
theorem exceptOne (A : Gate X Y) (B : Gate Y X) {c : ℝ}
    (h : ∀ i, c ≤ roundTrip A B i) (i : X) (j : Y) (top : ∀ l, rate B l ≤ rate B j) :
    (Fintype.card X - 1 : ℝ) * c ≤ (1-rate A i) * rate B j := by
  have each : ∀ z, c ≤ rate A z * rate B j := by
    intro z
    unfold rate
    rw [Finset.sum_mul]
    exact le_trans (h z) (Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (top l) (A.pos z l))
  have b := Finset.single_le_sum (f := fun z => rate A z * rate B j - c)
    (fun z _ => sub_nonneg.mpr (each z)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.sum_mul] at b
  have total : (∑ z, rate A z) * rate B j ≤ rate B j :=
    mul_le_of_le_one_left (rateBounds B j).1 A.budget
  linarith only [b,total]

/-- Quantitative penalty for splitting nontrivially on both sides. -/
theorem splitBound [Nonempty X] [Nonempty Y] (A : Gate X Y) (B : Gate Y X)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, c ≤ roundTrip A B i)
    (k : ∀ j, c ≤ roundTrip B A j) :
    (Real.sqrt (Fintype.card X - 1) + Real.sqrt (Fintype.card Y - 1))^2 * c ≤ 1 := by
  obtain ⟨i,_,im⟩ := Finset.exists_max_image Finset.univ (rate A) Finset.univ_nonempty
  obtain ⟨j,_,jm⟩ := Finset.exists_max_image Finset.univ (rate B) Finset.univ_nonempty
  let a := rate A i
  let b := rate B j
  let x := (Fintype.card X - 1 : ℝ)
  let y := (Fintype.card Y - 1 : ℝ)
  have s : x*c ≤ (1-a)*b := exceptOne A B h i j (fun z => jm z (Finset.mem_univ z))
  have t : y*c ≤ (1-b)*a := exceptOne B A k j i (fun z => im z (Finset.mem_univ z))
  have xp : 0 ≤ x := sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := X))
  have yp : 0 ≤ y := sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := Y))
  have ap : 0 ≤ a := (rateBounds A i).1
  have bp : 0 ≤ b := (rateBounds B j).1
  have ax : 0 ≤ 1-a := sub_nonneg.mpr (rateBounds A i).2
  have bx : 0 ≤ 1-b := sub_nonneg.mpr (rateBounds B j).2
  have twice : 2 * Real.sqrt x * Real.sqrt y * c ≤ a*b + (1-a)*(1-b) := by
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg ap bp) (mul_nonneg ax bx))
    have r := mul_le_mul s t (mul_nonneg yp hc) (mul_nonneg ax bp)
    simp only [mul_pow,Real.sq_sqrt xp,Real.sq_sqrt yp]
    linarith only [r,sq_nonneg (a*b - (1-a)*(1-b))]
  change (Real.sqrt x + Real.sqrt y)^2 * c ≤ 1
  rw [add_sq,Real.sq_sqrt xp,Real.sq_sqrt yp]
  linarith only [twice,s,t]

#print axioms forward
#print axioms rigidity
#print axioms attainable
#print axioms shared
#print axioms splitBound
end Bind16.Star
