module

public import Distinctions.Physics.Reduction

@[expose] public section

/-! # Two-axis optimization for a diagonal real correlation table
The third coefficient may have either sign and must be no larger in
absolute value than either of the first two. The proof uses two squared
2×2 minors to bound the projections of an orthogonal pair. -/

noncomputable section
namespace Distinctions.Physics

structure V3 where
  x : ℝ
  y : ℝ
  z : ℝ

namespace V3

instance : Add V3 := ⟨fun u v => ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩⟩
instance : Sub V3 := ⟨fun u v => ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩⟩

def len (u : V3) := u.x ^ 2 + u.y ^ 2 + u.z ^ 2
def dot (u v : V3) := u.x * v.x + u.y * v.y + u.z * v.z
def corr (a b c : ℝ) (u v : V3) := a * u.x * v.z + b * u.z * v.x + c * u.y * v.y
def energy (a b c : ℝ) (u : V3) := a ^ 2 * u.x ^ 2 + b ^ 2 * u.z ^ 2 + c ^ 2 * u.y ^ 2

theorem len_nonneg (u : V3) : 0 ≤ u.len := by unfold len; positivity

theorem corr_sq {v : V3} (hv : v.len = 1) (a b c : ℝ) (u : V3) :
    corr a b c u v ^ 2 ≤ energy a b c u := by
  calc
    _ ≤ energy a b c u * v.len := by
      unfold corr energy len
      linear_combination
        sq_nonneg (a * u.x * v.x - b * u.z * v.z) +
        sq_nonneg (a * u.x * v.y - c * u.y * v.z) +
        sq_nonneg (b * u.z * v.y - c * u.y * v.x)
    _ = _ := by rw [hv, mul_one]

theorem energy_le {a b c : ℝ} (hca : c ^ 2 ≤ a ^ 2) (u : V3) :
    energy a b c u ≤ (a ^ 2 + b ^ 2) * u.len := by
  unfold energy len
  linear_combination
    (u.y ^ 2) * hca + sq_nonneg (b * u.x) + sq_nonneg (a * u.z) + sq_nonneg (b * u.y)

theorem plane_bound {a b c : ℝ} (hca : c ^ 2 ≤ a ^ 2) (hcb : c ^ 2 ≤ b ^ 2)
    {u v : V3} (huv : u.dot v = 0) :
    v.len * energy a b c u + u.len * energy a b c v ≤
      (a ^ 2 + b ^ 2) * (u.len * v.len) := by
  have hx : v.len * u.x ^ 2 + u.len * v.x ^ 2 ≤ u.len * v.len := by
    unfold len
    unfold dot at huv
    linear_combination sq_nonneg (u.y * v.z - u.z * v.y) +
      (u.x * v.x - u.y * v.y - u.z * v.z) * huv
  have hz : v.len * u.z ^ 2 + u.len * v.z ^ 2 ≤ u.len * v.len := by
    unfold len
    unfold dot at huv
    linear_combination sq_nonneg (u.x * v.y - u.y * v.x) +
      (u.z * v.z - u.x * v.x - u.y * v.y) * huv
  have x := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hca)
  have z := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hcb)
  unfold len energy at *
  linear_combination x + z

private theorem combine {s t A B m : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 4)
    (ha : A ^ 2 ≤ m * s) (hb : B ^ 2 ≤ m * t)
    (hp : t * A ^ 2 + s * B ^ 2 ≤ m * (s * t)) : (A + B) ^ 2 ≤ 4 * m := by
  rcases hs.eq_or_lt with h | h
  · have : A = 0 := by rw [← h] at ha; nlinarith
    rw [this, zero_add]
    rwa [show t = 4 by linarith, mul_comm m] at hb
  rcases ht.eq_or_lt with k | k
  · have : B = 0 := by rw [← k] at hb; nlinarith
    rw [this, add_zero]
    rwa [show s = 4 by linarith, mul_comm m] at ha
  apply le_of_mul_le_mul_left _ (mul_pos h k)
  linear_combination 4 * hp + sq_nonneg (t * A - s * B) + (t * A ^ 2 + s * B ^ 2) * hst

theorem spin_bound {a b c : ℝ} (hca : c ^ 2 ≤ a ^ 2) (hcb : c ^ 2 ≤ b ^ 2)
    {p q f g : V3} (hp : p.len = 1) (hq : q.len = 1) (hf : f.len = 1) (hg : g.len = 1) :
    (corr a b c p f + corr a b c p g + (corr a b c q f - corr a b c q g)) ^ 2 ≤
      4 * (a ^ 2 + b ^ 2) := by
  have plus : p + q = ⟨p.x + q.x, p.y + q.y, p.z + q.z⟩ := rfl
  have minus : p - q = ⟨p.x - q.x, p.y - q.y, p.z - q.z⟩ := rfl
  have hu : (p + q).dot (p - q) = 0 := by
    change (p.x + q.x) * (p.x - q.x) + (p.y + q.y) * (p.y - q.y) +
      (p.z + q.z) * (p.z - q.z) = 0
    unfold len at hp hq
    linear_combination hp - hq
  have hsum : (p + q).len + (p - q).len = 4 := by
    unfold len at *
    simp only [plus, minus]
    linear_combination 2 * hp + 2 * hq
  have he : corr a b c p f + corr a b c p g + (corr a b c q f - corr a b c q g) =
      corr a b c (p + q) f + corr a b c (p - q) g := by
    simp only [corr, plus, minus]
    ring
  rw [he]
  have h1 := corr_sq hf a b c (p + q)
  have h2 := corr_sq hg a b c (p - q)
  apply combine (len_nonneg _) (len_nonneg _) hsum (h1.trans (energy_le hca _))
    (h2.trans (energy_le hca _))
  exact (add_le_add (mul_le_mul_of_nonneg_left h1 (len_nonneg _))
    (mul_le_mul_of_nonneg_left h2 (len_nonneg _))).trans (plane_bound hca hcb hu)

end V3
end Distinctions.Physics
