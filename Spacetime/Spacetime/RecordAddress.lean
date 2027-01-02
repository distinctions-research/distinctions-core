module

public import Spacetime.Triangles

/-!
# C08 §§24–25. Selecting a quiet run and dropping its address

On a fixed graph, X i w is +1 or -1 at a qualifying center, zero elsewhere.
The reader knows the entire cut w. A classical message partitions the centers
before the signs are sampled. Score is success minus failure, zero for no launch.
We allow general real signed masses as well. No time evolution is postulated.
-/
@[expose] public section
noncomputable section
namespace RecordAddress
open Finset
variable {W I C : Type} [Fintype W] [Fintype I] [Fintype C]

def avg (p f : W → ℝ) := ∑ w, p w * f w

theorem mean_sq (p f : W → ℝ) (hp : ∀ w, 0 ≤ p w) (one : ∑ w, p w = 1) :
    avg p f ^ 2 ≤ avg p (fun w => f w ^ 2) := by
  let a := avg p f
  have h : 0 ≤ ∑ w, p w * (f w - a)^2 :=
    sum_nonneg fun w _ => mul_nonneg (hp w) (sq_nonneg _)
  simp_rw [show ∀ w, p w * (f w - a)^2 =
    p w * f w ^ 2 - (p w * f w) * (2*a) + p w * a^2 by intro w; ring] at h
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, one] at h
  unfold avg at *
  dsimp [a, avg] at h
  nlinarith

/-- Only raw pair moments are needed. Use centered indicators for count
fluctuations and signed indicators for the signal. The neighborhood may
depend on the center, and need not be symmetric. -/
structure LocalMoment (p : W → ℝ) (X : I → W → ℝ) (k : ℕ) (q : ℝ) : Prop where
  bound : ∀ i j, avg p (fun w => X i w * X j w) ≤ q
  sparse : ∀ i, ∃ s : Finset I, s.card ≤ k ∧
    ∀ j, j ∉ s → avg p (fun w => X i w * X j w) = 0

omit [Fintype I] in
theorem energy {p : W → ℝ} {X : I → W → ℝ} {k : ℕ} {q : ℝ}
    (hq : 0 ≤ q) (h : LocalMoment p X k q) (s : Finset I) :
    avg p (fun w => (∑ i ∈ s, X i w)^2) ≤ s.card * (k * q) := by
  classical
  unfold avg
  simp_rw [sq, sum_mul_sum, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ s, (k : ℝ) * q := by
      refine sum_le_sum fun i _ => ?_
      rw [sum_comm]
      obtain ⟨t, ht, hz⟩ := h.sparse i
      change (∑ j ∈ s, avg p (fun w => X i w * X j w)) ≤ _
      rw [← sum_subset (inter_subset_left (s₁ := s) (s₂ := t))
        (fun j hj hn => hz j (fun jt => hn (mem_inter.mpr ⟨hj,jt⟩)))]
      calc
        _ ≤ ∑ _j ∈ s ∩ t, q := sum_le_sum fun j _ => h.bound i j
        _ = ((s ∩ t).card : ℝ) * q := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (card_le_card inter_subset_right).trans ht) hq
    _ = _ := by simp

/-- Total qualifying mass and the signed mass in each address class. -/
def count (x : I → ℝ) := ∑ i, |x i|
variable [DecidableEq C]
def signal (x : I → ℝ) (code : I → C) (c : C) := ∑ i with code i = c, x i
def score (x : I → ℝ) (code : I → C) (r : C → ℝ) :=
  (∑ c, r c * signal x code c) / count x

theorem regroup (code : I → C) (f : I → ℝ) :
    ∑ c, ∑ i with code i = c, f i = ∑ i, f i := by
  simp_rw [sum_filter]
  rw [sum_comm]
  simp

theorem optimal (x : I → ℝ) (code : I → C) (r : C → ℝ) (hr : ∀ c, |r c| ≤ 1) :
    |score x code r| ≤ (∑ c, |signal x code c|) / count x ∧
    (∑ c, |signal x code c|) / count x ≤ 1 ∧
    ∃ g : C → ℝ, (∀ c, |g c| ≤ 1) ∧
      score x code g = (∑ c, |signal x code c|) / count x := by
  have b : 0 ≤ count x := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨?_, ?_, fun c => if signal x code c < 0 then -1 else 1, ?_, ?_⟩
  · rw [score, abs_div, abs_of_nonneg b]
    apply div_le_div_of_nonneg_right _ b
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hr c)
  · rcases b.eq_or_lt with h | h
    · simp [← h]
    rw [div_le_iff₀ h, one_mul]
    exact (sum_le_sum fun c _ => abs_sum_le_sum_abs x
      (univ.filter fun i => code i = c)).trans_eq (regroup code (fun i => |x i|))
  · intro c; dsimp only; split <;> norm_num
  · unfold score
    congr 1
    refine sum_congr rfl fun c _ => ?_
    dsimp only; split
    · rename_i h; simp [abs_of_neg h]
    · rename_i h; simp [abs_of_nonneg (le_of_not_gt h)]

theorem budget (x : I → ℝ) (code : I → C) (r : C → ℝ) (hr : ∀ c, |r c| ≤ 1)
    (μ : ℝ) :
    (μ * score x code r)^2 ≤
      2 * ((Fintype.card C : ℝ) * (∑ c, signal x code c ^ 2) + (count x - μ)^2) := by
  have h := optimal x code r hr
  have b : 0 ≤ count x := sum_nonneg fun _ _ => abs_nonneg _
  have a : |count x * score x code r| ≤ ∑ c, |signal x code c| := by
    rw [abs_mul, abs_of_nonneg b]
    rcases b.eq_or_lt with e | e
    · rw [← e, zero_mul]; exact sum_nonneg fun _ _ => abs_nonneg _
    rw [mul_comm]; exact (le_div_iff₀ e).mp h.1
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : C => (1:ℝ))
    (fun c => |signal x code c|)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at cs
  have u := (sq_le_sq.mpr (a.trans (le_abs_self _))).trans cs
  have v := mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr ((h.1.trans h.2.1).trans (le_abs_self _))) (sq_nonneg (count x - μ))
  nlinarith [sq_nonneg (count x * score x code r + (count x - μ) * score x code r)]

/-- If the typical count μ is positive, dividing by μ² gives a squared
bias bound 2(d+1)k/μ. This controls uniform selection within each cut,
without replacing the launch distribution by its size-biased version. -/
theorem address_bound (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (one : ∑ w, p w = 1)
    (X : I → W → ℝ) (code : I → C) (r : W → C → ℝ) (hr : ∀ w c, |r w c| ≤ 1)
    (k : ℕ) (q : ℝ) (hq : 0 ≤ q)
    (signs : LocalMoment p X k q)
    (counts : LocalMoment p (fun i w => |X i w| - q) k q) :
    let μ := (Fintype.card I : ℝ) * q
    let f := fun w => score (fun i => X i w) code (r w)
    (μ * avg p f)^2 ≤ 2 * (Fintype.card C + 1 : ℝ) * k * μ := by
  intro μ f
  let D := fun w => ∑ c, signal (fun i => X i w) code c ^ 2
  let B := fun w => (count (fun i => X i w) - μ)^2
  have hb : avg p B ≤ k * μ := by
    have z := energy hq counts univ
    simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at z
    unfold B count μ
    exact z.trans_eq (by ring)
  have hd : avg p D ≤ k * μ := by
    unfold avg D
    simp_rw [mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ c, ∑ _i with code _i = c, (k : ℝ) * q := by
        refine sum_le_sum fun c _ => ?_
        exact (energy hq signs (univ.filter fun i => code i = c)).trans_eq (by simp)
      _ = _ := by rw [regroup code (fun _ => (k : ℝ)*q)]; simp [μ]; ring
  let d := (Fintype.card C : ℝ)
  rw [mul_pow]
  calc
    _ ≤ μ^2 * avg p (fun w => f w ^ 2) :=
      mul_le_mul_of_nonneg_left (mean_sq p f hp one) (sq_nonneg _)
    _ ≤ 2 * (d * avg p D + avg p B) := by
      unfold avg
      rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
      refine sum_le_sum fun w _ => ?_
      have z : (μ * f w)^2 ≤ 2 * (d * D w + B w) :=
        budget (fun i => X i w) code (r w) (hr w) μ
      linarith only [mul_le_mul_of_nonneg_left z (hp w)]
    _ ≤ 2 * (d * (k * μ) + k * μ) := by
      have nn : 0 ≤ d := Nat.cast_nonneg _
      linarith only [mul_le_mul_of_nonneg_left hd nn, hb]
    _ = _ := by unfold d; ring

/-- Two opposite qualifying signs. With the field fixed, even an
arbitrary randomized response to the constant address scores zero.
Retaining one bit suffices for perfect recovery. -/
theorem two_centers :
    let x := fun i : Bool => if i then (1 : ℝ) else -1
    (∀ r : Unit → ℝ, score x (fun _ => ()) r = 0) ∧ score x id x = 1 := by
  intro x
  simp [score, signal, count, sum_filter, x]

end RecordAddress
