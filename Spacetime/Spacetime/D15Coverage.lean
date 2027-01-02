module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Per-site caps and the variational change count. This file starts
after the combinatorial incidence rank and boundary calculation. -/
namespace Honeycomb15
namespace Coverage

/-- Alternatives for a proper active class.
v counts vertices, c components including isolated vertices,
b is the supported pulse rank and R is the sum of rates. -/
def proper (v c b R : ℝ) : Prop :=
  (b = v-c ∧ 2*R ≤ 3*(v-c)) ∨
  (2 ≤ c ∧ b = v-c-1 ∧ 2*R ≤ 3*v-4*c) ∨
  (b = v-2 ∧ 2*R < 3*v)

/-- A strictly smaller mean exchange rate for each proper case.
The general balanced-split difference has a term c(v−8). -/
theorem strictRate {v c b R : ℝ} (size : 8 ≤ v) (rank : 0 < b)
    (data : proper v c b R) :
    R / b < (3*v/2) / (v-2) := by
  have h : 0 < v-2 := by linarith only [size]
  apply (div_lt_div_iff₀ rank h).mpr
  rcases data with ⟨hb,hR⟩ | ⟨hc,hb,hR⟩ | ⟨hb,hR⟩
  · have h₁ : 2*R ≤ 3*b := by linarith only [hb,hR]
    linarith only [mul_le_mul_of_nonneg_right h₁ h.le, rank]
  · have h₂ : 0 ≤ c*(v-8) := mul_nonneg (by linarith only [hc]) (by linarith only [size])
    rw [hb]
    linarith only [mul_le_mul_of_nonneg_right hR h.le,h₂,size]
  · rw [hb]
    linarith only [mul_lt_mul_of_pos_right hR h]

/-- A single deficient rate among capped workers gives a strict
total deficit, even if all workers remain available. -/
theorem capDeficit {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (cap : ∀ i, r i ≤ 1) (deficient : ∃ i, r i < 1) :
    ∑ i, r i < (Fintype.card ι : ℝ) := by
  obtain ⟨j, hj⟩ := deficient
  have lt : ∑ i, r i < ∑ _i : ι, (1:ℝ) :=
    Finset.sum_lt_sum (fun i _ => cap i) ⟨j, Finset.mem_univ j, hj⟩
  simpa using lt

variable {ι α : Type*} [Fintype ι]

/-- A (possibly nonlinear) family of candidate residuals.
The rates enter linearly at every candidate. -/
def bill (g : α → ι → ℝ) (r : ι → ℝ) (x : α) : ℝ := ∑ i, r i * g x i

def value (g : α → ι → ℝ) (r : ι → ℝ) (F : ℝ) : Prop :=
  (∀ x, F ≤ bill g r x) ∧ ∃ x, bill g r x = F

theorem concavity {g : α → ι → ℝ} {r s : ι → ℝ} {F H J a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (f : value g r F) (h : value g s H)
    (j : value g (fun i => a*r i + b*s i) J) :
    a*F+b*H ≤ J := by
  obtain ⟨x,hx⟩ := j.2
  calc
    _ ≤ a * bill g r x + b * bill g s x :=
      add_le_add (mul_le_mul_of_nonneg_left (f.1 x) ha)
        (mul_le_mul_of_nonneg_left (h.1 x) hb)
    _ = J := by
      rw [← hx]
      simp only [bill, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Orbit averaging needs a uniform sum of the translated rate
vectors and one common variational value, not a strict concavity claim.
The division by the number of translated vectors is kept outside. -/
theorem averaged {κ : Type*} [Fintype κ] (r : κ → ι → ℝ) {g : α → ι → ℝ}
    {F U a : ℝ} (constant : ∀ i, ∑ k, r k i = (Fintype.card κ : ℝ)*a)
    (count : 0 < (Fintype.card κ : ℝ))
    (orbit : ∀ k, value g (r k) F)
    (full : value g (fun _ => 1) U) :
    F ≤ a * U := by
  obtain ⟨x,hx⟩ := full.2
  have cmp : ∑ _k : κ, F ≤ ∑ k, bill g (r k) x :=
    Finset.sum_le_sum (fun k _ => (orbit k).1 x)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at cmp
  apply le_of_mul_le_mul_left _ count
  refine cmp.trans_eq ?_
  unfold bill at hx ⊢
  rw [Finset.sum_comm, ← hx, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← Finset.sum_mul,constant, one_mul]

/-- The strict rank comparison survives omission of immediate
repeats when orbit averaging controls the change numerator. -/
theorem strictChanges {v c b R F U : ℝ} (size : 8 ≤ v)
    (rank : 0 < b) (data : proper v c b R) (positive : 0 < U)
    (avg : F ≤ (R / (3*v/2)) * U) :
    F / b < U / (v-2) := by
  have h : 0 < 3*v/2 := by linarith only [size]
  have rate := strictRate size rank data
  calc
    _ ≤ R / (3*v/2)*U / b := div_le_div_of_nonneg_right avg rank.le
    _ = (R/b) * (U / (3*v/2)) := by ring
    _ < ((3*v/2) / (v-2)) * (U / (3*v/2)) :=
        mul_lt_mul_of_pos_right rate (div_pos positive h)
    _ = U / (v-2) := by
        rw [div_mul_eq_mul_div, mul_div_cancel₀ U h.ne']

#print axioms strictRate
#print axioms capDeficit
#print axioms concavity
#print axioms averaged
#print axioms strictChanges
end Coverage
end Honeycomb15
