module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# How often to report a single parent

A K-dimensional resource permits the following comparison in the ideal
arm census. On the triplet sector select a K-subset by a coordinate
projector divided by its multiplicity, transfer the retained subspace
and test its antisymmetric lines. The second rule additionally accepts
an outside letter and all six mixed coordinates. This is the counting
and randomization argument conditional on those operations.

The first coordinate y is the probability of reporting a single parent.
The second coordinate z is the joint probability of reporting one and
being right. The formula includes zero reporting probability.
-/

noncomputable section
namespace Distinctions.Observer.FormationCurve

open Finset

abbrev Letter := Fin 3

def choices (K : ℕ) := (univ : Finset Letter).powersetCard K

def multiplicity (K : ℕ) := Nat.choose 2 (K-1)

/-- Each first-side letter sees the same total weight. -/
theorem occurrences {K : ℕ} (hK : 1 ≤ K) (h3 : K ≤ 3) (i : Letter) :
    #{s ∈ choices K | i ∈ s} = multiplicity K := by
  interval_cases K <;> fin_cases i <;> decide

theorem positive {K : ℕ} (hK : 1 ≤ K) (h3 : K ≤ 3) :
    0 < multiplicity K := by
  interval_cases K <;> decide

theorem complete {K : ℕ} (hK : 1 ≤ K) (h3 : K ≤ 3) (i : Letter) :
    (∑ s ∈ choices K, if i ∈ s then (1:ℝ) / multiplicity K else 0) = 1 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,occurrences hK h3 i]
  have hn : (multiplicity K : ℝ) ≠ 0 := by exact_mod_cast (positive hK h3).ne'
  exact mul_one_div_cancel hn

/-- The second letter lies outside the retained subspace with the same
probability for every ordered pair of distinct inputs. For a retained pair
the antisymmetric line is accepted with the complementary coefficient. -/
theorem ordered_pair {K : ℕ} (hK : 1 ≤ K) (h3 : K ≤ 3)
    (i j : Letter) (hne : i ≠ j) :
    ((#{s ∈ choices K | i ∈ s ∧ j ∉ s} : ℝ) / multiplicity K = (3-(K:ℝ))/2) ∧
    ((#{s ∈ choices K | i ∈ s ∧ j ∈ s} : ℝ) / multiplicity K = ((K:ℝ)-1)/2) := by
  have ht : 2 * #{s ∈ choices K | i ∈ s ∧ j ∉ s} = (3-K)*multiplicity K ∧
      2 * #{s ∈ choices K | i ∈ s ∧ j ∈ s} = (K-1)*multiplicity K := by
    interval_cases K <;> fin_cases i <;> fin_cases j <;>
      first | exact (hne rfl).elim | decide
  have hm : (0:ℝ) < multiplicity K := by exact_mod_cast positive hK h3
  have ha := congrArg (Nat.cast : ℕ → ℝ) ht.1
  have hb := congrArg (Nat.cast : ℕ → ℝ) ht.2
  simp only [Nat.cast_mul,Nat.cast_sub h3,Nat.cast_sub hK,Nat.cast_one,
    Nat.cast_ofNat] at ha hb
  constructor <;> field_simp <;> linarith

/-- Each unordered pair of retained letters supplies one antisymmetric line. -/
def lines (K : ℕ) : ℕ :=
  ∑ s ∈ choices K, (s.powersetCard 2).card

/-- An inside letter followed by an outside letter contributes an ordered pair. -/
def outside (K : ℕ) : ℕ :=
  ∑ s ∈ choices K, (s ×ˢ (univ \ s)).card

theorem counts (K : ℕ) :
    lines K = Nat.choose 3 K * Nat.choose K 2 ∧
    outside K = Nat.choose 3 K * (K*(3-K)) := by
  have h : (choices K).card = Nat.choose 3 K := by
    simp [choices,card_powersetCard,Letter]
  constructor
  · unfold lines
    refine (sum_congr rfl (g := fun _ => Nat.choose K 2) ?_).trans ?_
    · intro s hs
      rw [card_powersetCard, (mem_powersetCard.mp hs).2]
    rw [sum_const,h,smul_eq_mul]
  · unfold outside
    refine (sum_congr rfl (g := fun _ => K*(3-K)) ?_).trans ?_
    · intro s hs
      rw [card_product,card_sdiff (subset_univ _), (mem_powersetCard.mp hs).2]
      simp [Letter]
    rw [sum_const,h,smul_eq_mul]

def insideMass (K : ℕ) : ℝ := lines K / (multiplicity K : ℝ)

def outsideMass (K : ℕ) : ℝ := outside K / (multiplicity K : ℝ)

theorem masses {K : ℕ} (hK : 1 ≤ K) (h3 : K ≤ 3) :
    insideMass K = 3*((K:ℝ)-1)/2 ∧ outsideMass K = 3*(3-(K:ℝ)) := by
  rw [insideMass,outsideMass,(counts K).1,(counts K).2]
  interval_cases K <;> norm_num [multiplicity,Nat.choose]


/-- The two nonconstant rules use
the same inside test. In the more permissive rule the extra coordinates
each carry one half single-parent weight. -/
inductive Attains (K : ℕ) : ℝ → ℝ → Prop
  | never : Attains K 0 0
  | inside : Attains K (insideMass K / 16) (insideMass K / 16)
  | enlarged : Attains K ((insideMass K + outsideMass K + 6) / 16)
      ((insideMass K + (outsideMass K + 6) / 2) / 16)
  | always : Attains K 1 (6/16)
  | mix {a b c d t : ℝ} (h : Attains K a b) (g : Attains K c d)
      (ht : 0 ≤ t) (ht' : t ≤ 1) :
      Attains K ((1-t)*a + t*c) ((1-t)*b + t*d)

def certainYield (K : ℕ) : ℝ := 3*((K:ℝ)-1)/32

def fullYield (K : ℕ) : ℝ := 3/4 - certainYield K

def V (K : ℕ) (y : ℝ) : ℝ :=
  min y (min (y/2 + 3*((K:ℝ)-1)/64) (3/8))

theorem corners {K : ℕ} (hK : 1 ≤ K) (h3 : K ≤ 3) :
    Attains K (certainYield K) (certainYield K) ∧
    Attains K (fullYield K) (3/8) := by
  obtain ⟨ha,ho⟩ := masses hK h3
  have hi := @Attains.inside K
  have he := @Attains.enlarged K
  rw [ha] at hi
  rw [ha,ho] at he
  unfold fullYield certainYield
  constructor
  · convert hi using 1 <;> ring
  convert he using 1 <;> ring

/-- Randomize between two complete tests before seeing the trial. -/
theorem interpolate {K : ℕ} {a b y : ℝ} (s t : ℝ)
    (ha : Attains K a (s*a+t)) (hb : Attains K b (s*b+t))
    (lo : a ≤ y) (hi : y ≤ b) :
    Attains K y (s*y+t) := by
  rcases (lo.trans hi).eq_or_lt with h|h
  · rwa [show y = a by linarith]
  have hp : 0 < b-a := by linarith
  let p := (y-a)/(b-a)
  have h₀ : 0 ≤ p := div_nonneg (sub_nonneg.mpr lo) hp.le
  have h₁ : p ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hy : (1-p)*a+p*b = y := by
    unfold p
    field_simp
    ring
  have hz : (1-p)*(s*a+t)+p*(s*b+t) = s*y+t := by
    calc
      _ = s*((1-p)*a+p*b)+t := by ring
      _ = _ := by rw [hy]
  have g := Attains.mix ha hb h₀ h₁
  rwa [hz,hy] at g

/-- The two conclusive yields for a Bell pair and a qutrit pair are
3/32 and 3/16. Without a supplied pair the first segment degenerates. -/
theorem attainable {K : ℕ} (hK : 1 ≤ K) (h3 : K ≤ 3)
    {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : Attains K y (V K y) := by
  obtain ⟨ha,hb⟩ := corners hK h3
  have hu : (K:ℝ) ≤ 3 := by exact_mod_cast h3
  unfold V
  by_cases hl : y ≤ certainYield K
  · have ht : y ≤ y/2 + 3*((K:ℝ)-1)/64 := by unfold certainYield at hl; linarith
    have hz : y ≤ 3/8 := by unfold certainYield at hl; linarith
    rw [min_eq_left (le_min ht hz)]
    simpa using interpolate (K := K) (a := 0) (b := certainYield K) 1 0
      (by simpa using @Attains.never K) (by simpa using ha) h0 hl
  by_cases hr : y ≤ fullYield K
  · have ht : y/2 + 3*((K:ℝ)-1)/64 ≤ y := by unfold certainYield at hl; linarith
    have hz : y/2 + 3*((K:ℝ)-1)/64 ≤ 3/8 := by unfold fullYield certainYield at hr; linarith
    rw [min_eq_left hz,min_eq_right ht]
    have ha' : Attains K (certainYield K) ((1/2)*certainYield K+3*((K:ℝ)-1)/64) := by
      convert ha using 1
      unfold certainYield
      ring
    have hb' : Attains K (fullYield K) ((1/2)*fullYield K+3*((K:ℝ)-1)/64) := by
      convert hb using 1
      unfold fullYield certainYield
      ring
    rw [show y/2 = (1/2)*y by ring]
    exact interpolate _ _ ha' hb' (le_of_not_ge hl) hr
  have ht : 3/8 ≤ y/2 + 3*((K:ℝ)-1)/64 := by unfold fullYield certainYield at hr; linarith
  have hz : 3/8 ≤ y := by unfold fullYield certainYield at hr; linarith
  rw [min_eq_right ht,min_eq_right hz]
  have hj := interpolate (K := K) (a := fullYield K) (b := 1) (y := y) 0 (3/8)
    (by simpa using hb) (by rw [zero_mul,zero_add,show (3:ℝ)/8 = 6/16 by norm_num]; exact .always)
    (le_of_not_ge hr) h1
  simpa using hj

private theorem mixture_le {t a b c d : ℝ} (h : 0 ≤ t) (h' : t ≤ 1)
    (ha : a ≤ b) (hc : c ≤ d) :
    (1-t)*a + t*c ≤ (1-t)*b + t*d :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h'))
    (mul_le_mul_of_nonneg_left hc h)

/-- No randomization of these four rules can improve the curve. -/
theorem Attains.bound {K : ℕ} (hK : 1 ≤ K) (h3 : K ≤ 3)
    {y z : ℝ} (h : Attains K y z) : z ≤ V K y := by
  have hu : (K:ℝ) ≤ 3 := by exact_mod_cast h3
  have hl : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  obtain ⟨ha,ho⟩ := masses hK h3
  simp only [V,le_min_iff]
  induction h with
  | never => constructor <;> first | linarith | constructor <;> linarith
  | always => constructor <;> first | linarith | constructor <;> linarith
  | inside => rw [ha]; exact ⟨le_rfl,by linarith,by linarith⟩
  | enlarged => rw [ha,ho]; exact ⟨by linarith,by linarith,by linarith⟩
  | mix _ _ ht ht' ih ig =>
    refine ⟨mixture_le ht ht' ih.1 ig.1,?_,?_⟩
    · apply (mixture_le ht ht' ih.2.1 ig.2.1).trans_eq
      ring
    · apply (mixture_le ht ht' ih.2.2 ig.2.2).trans_eq
      ring

theorem maximum {K : ℕ} (hK : 1 ≤ K) (h3 : K ≤ 3)
    {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    IsGreatest {z : ℝ | Attains K y z} (V K y) :=
  ⟨attainable hK h3 h0 h1,fun _ h => Attains.bound hK h3 h⟩

end Distinctions.Observer.FormationCurve
