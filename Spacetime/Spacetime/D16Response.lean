module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Finite threshold counts, using the actual response eigenvalues as data.
The geometry-to-count bounds are inputs, not assumptions on a matrix basis. -/
namespace Bind16.Response

noncomputable section
open Finset
variable {I : Type*} [Fintype I]

def tail (h : I → ℝ) (t : ℝ) := ∑ i, if t ≤ h i then h i else 0
def level (h : I → ℝ) (t : ℝ) := t * (univ.filter (fun i => t ≤ h i)).card
def potential (h : I → ℝ) (t : ℝ) := ∑ i, max (h i - t) 0

theorem levelSum (h : I → ℝ) (t : ℝ) :
    level h t = ∑ i, if t ≤ h i then t else 0 := by
  unfold level
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

theorem splitTail (h : I → ℝ) (t : ℝ) :
    tail h t = level h t + potential h t := by
  rw [levelSum,tail,potential,← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases ht : t ≤ h i
  · simp [ht]
  · simp [ht,max_eq_right (sub_nonpos.mpr (not_le.mp ht).le)]

theorem upperStep (h : I → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    level h t ≤ 2 * (potential h (t/2) - potential h t) := by
  rw [levelSum,potential,potential,← sum_sub_distrib,mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  by_cases b : t ≤ h i
  · rw [ite_eq_left b, max_eq_left (by linarith only [b,ht] : 0 ≤ h i - t/2),
      max_eq_left (sub_nonneg.mpr b)]
    linarith
  · rw [ite_eq_right b, max_eq_right (sub_nonpos.mpr (not_le.mp b).le)]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (le_max_right _ _))

theorem lowerStep (h : I → ℝ) (t : ℝ) :
    potential h t - potential h (t*2) ≤ level h t := by
  rw [levelSum,potential,potential,← sum_sub_distrib]
  refine sum_le_sum (fun i _ => ?_)
  by_cases b : t ≤ h i
  · rw [ite_eq_left b,max_eq_left (sub_nonneg.mpr b)]
    linarith only [le_max_left (h i - t*2) 0]
  · rw [ite_eq_right b,max_eq_right (sub_nonpos.mpr (not_le.mp b).le)]
    linarith only [le_max_right (h i - t*2) 0]

theorem telescope (h : I → ℝ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    potential h t - potential h (t*2^k) ≤ (∑ j ∈ range k, level h (t*2^j)) ∧
    (∑ j ∈ range k, level h (t*2^j)) ≤ 2*(potential h (t/2) - potential h (t*2^k/2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,pow_succ,← mul_assoc]
    have p : 0 ≤ t*2^k := mul_nonneg ht (pow_nonneg (by norm_num) k)
    have shrink : t * 2^k * 2 / 2 = t * 2^k := by ring
    rw [shrink]
    constructor
    · linarith only [ih.1,lowerStep h (t*2^k)]
    · linarith only [ih.2,upperStep h _ p]

/-- No uniform tail bound can coexist with arbitrarily many octaves each
contributing a fixed positive multiple of the first threshold count. -/
theorem plateau (h : I → ℝ) {t C b : ℝ} (ht : 0 ≤ t)
    (k : ℕ) (cap : tail h t ≤ C * level h t)
    (first : b ≤ level h t)
    (modes : ∀ j ∈ range k, b ≤ level h (t*2^j)) :
    k * b ≤ 2*C*level h t := by
  have nn : 0 ≤ level h t := mul_nonneg ht (Nat.cast_nonneg _)
  have p : 0 ≤ potential h t := sum_nonneg (fun _ _ => le_max_right _ _)
  rw [splitTail] at cap
  cases k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    linarith only [cap,p,nn]
  | succ k =>
    have more : ∀ j ∈ range k, b ≤ level h ((t*2)*2^j) := by
      intro j hj
      have z := modes (j+1) (by simpa using hj)
      rw [pow_succ] at z
      convert z using 2
      ring
    have u := (telescope h (mul_nonneg ht (by norm_num : (0:ℝ) ≤ 2)) k).2
    rw [show t*2/2 = t by ring] at u
    have v : 0 ≤ potential h (t*2*2^k/2) := sum_nonneg (fun _ _ => le_max_right _ _)
    have l := sum_le_sum more
    rw [sum_const, card_range,nsmul_eq_mul] at l
    rw [Nat.cast_succ]
    linarith only [first,v,u,l,cap,nn]

/-- Dyadic geometric decay of the threshold masses is sufficient.
The cutoff K is any scale above the finite spectrum. -/
theorem summable (h : I → ℝ) {t A q : ℝ} (ht : 0 ≤ t)
    (k : ℕ) (cutoff : ∀ i, h i ≤ t * 2^k)
    (hA : 0 ≤ A) (q0 : 0 ≤ q) (q1 : q < 1)
    (modes : ∀ j ∈ range k, level h (t*2^j) ≤ A * q^j) :
    (1-q)*(tail h t - level h t) ≤ A := by
  have last : potential h (t*2^k) = 0 := by
    exact sum_eq_zero (fun i _ => max_eq_right (sub_nonpos.mpr (cutoff i)))
  have l := (telescope h ht k).1
  rw [last,sub_zero] at l
  have u := l.trans (sum_le_sum modes)
  rw [← mul_sum] at u
  have p := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr q1.le)
  rw [splitTail]
  have eq := congrArg (fun x : ℝ => A * x) (geom_sum_mul q k)
  linarith only [eq,p,mul_nonneg hA (pow_nonneg q0 k)]

/-- The projected variational comparison is exactly a bound on the
inverse response form in its eigenbasis, even when some overlaps vanish. -/
theorem variational (h x : I → ℝ) (hp : ∀ j, 0 < h j) (E : ℝ) :
    (∀ v : I → ℝ, (∑ j, (2 * x j * v j - h j * (v j)^2)) ≤ E) ↔
    (∑ j, (x j)^2 / h j) ≤ E := by
  constructor
  · intro all
    apply le_trans _ (all (fun j => x j / h j))
    refine sum_le_sum (fun j _ => ?_)
    apply le_of_eq
    have := hp j
    field_simp
    ring
  · intro bound v
    apply le_trans _ bound
    refine sum_le_sum (fun j _ => ?_)
    apply (le_div_iff₀ (hp j)).mpr
    linarith only [sq_nonneg (x j - h j * v j)]

/-- A low graph subspace indexed by I has constant total local energy g.
Weights w need only have the prescribed mean χ. Rows of u are the squared
overlaps with the response eigenmodes indexed by J. The comparison is a
bound on the inverse-response form, not a correspondence of eigenvectors. -/
theorem countTransfer {J W : Type*} [Fintype J] [Fintype W]
    (h : J → ℝ) (u : I → J → ℝ) (w : W → ℝ) (e : I → W → ℝ)
    {g χ t : ℝ} (ht : 0 < t) (hp : ∀ j, 0 < h j)
    (nonneg : ∀ i j, 0 ≤ u i j)
    (rows : ∀ i, (∑ j, u i j) = 1) (cols : ∀ j, (∑ i, u i j) ≤ 1)
    (inverseForm : ∀ i, (∑ j, u i j / h j) ≤ ∑ x, w x * e i x)
    (localTrace : ∀ x, (∑ i, e i x) = g)
    (mean : (∑ x, w x) = Fintype.card W * χ)
    (scale : 2*t*(Fintype.card W * χ)*g ≤ Fintype.card I) :
    Fintype.card I ≤ 2 * (univ.filter (fun j => t ≤ h j)).card := by
  have bound : ∀ j, (∑ i, u i j) ≤
      (if t ≤ h j then (1:ℝ) else 0) + t * (∑ i, u i j / h j) := by
    intro j
    by_cases b : t ≤ h j
    · rw [ite_eq_left b]
      exact (cols j).trans (le_add_of_nonneg_right (mul_nonneg ht.le
        (sum_nonneg fun i _ => div_nonneg (nonneg i j) (hp j).le)))
    · rw [ite_eq_right b,zero_add,mul_sum]
      refine sum_le_sum (fun i _ => ?_)
      rw [← mul_div_assoc,le_div_iff₀ (hp j),mul_comm t]
      exact mul_le_mul_of_nonneg_left (not_le.mp b).le (nonneg i j)
  have total := sum_le_sum (s := univ) (fun j _ => bound j)
  rw [sum_comm, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul,mul_one,
      ← mul_sum, sum_comm (f := fun j i => u i j / h j)] at total
  simp only [rows,sum_const,card_univ,nsmul_eq_mul,mul_one] at total
  have cost := sum_le_sum (s := univ) (fun i _ => inverseForm i)
  have tr : (∑ i, ∑ x, w x * e i x) = Fintype.card W * χ * g := by
    rw [sum_comm]
    simp_rw [← mul_sum,localTrace]
    rw [← sum_mul,mean]
  rw [tr] at cost
  have final : (Fintype.card I : ℝ) ≤ 2 * (univ.filter (fun j => t ≤ h j)).card := by
    linarith only [total,scale,mul_le_mul_of_nonneg_left cost ht.le]
  exact_mod_cast final

#print axioms plateau
#print axioms summable
#print axioms variational
#print axioms countTransfer
end
end Bind16.Response
