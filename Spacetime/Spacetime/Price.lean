module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The algebra of the two-age edit price

The profile integral is derived separately. The input to this file is its
piecewise scalar expression. The result includes both possible assignments
of the two nonnegative ages to the two speeds.
-/
noncomputable section
namespace EditPrice

def gap (s v : ℝ) : ℝ := (v^2-s^2)/(v^2+s^2)

def ratio (s v : ℝ) : ℝ := 2*v*s/(v^2+s^2)

def middle (s v a b : ℝ) : ℝ := b^2-a^2+2*(a*v-b*s)^2/(v^2-s^2)

def cost (s v a b : ℝ) : ℝ :=
  if b*v ≤ a*s then a^2-b^2
  else if a*v ≤ b*s then b^2-a^2
  else middle s v a b

variable {s v a b : ℝ}

theorem delta_pos (hs : 0 < s) (hv : s < v) : 0 < v^2-s^2 := by
  nlinarith [mul_pos (sub_pos.mpr hv) (show 0 < v+s by linarith)]

theorem gap_pos (hs : 0 < s) (hv : s < v) : 0 < gap s v :=
  div_pos (delta_pos hs hv) (by positivity)

theorem ratio_window (hs : 0 < s) (hv : s < v) :
    s/v < ratio s v ∧ ratio s v < 1 := by
  have h0 := lt_trans hs hv
  unfold ratio
  constructor
  · rw [div_lt_div_iff₀ h0 (by positivity)]
    nlinarith [mul_pos hs (delta_pos hs hv)]
  · rw [div_lt_one (by positivity)]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hv)]

theorem middle_symm (hs : 0 < s) (hv : s < v) (a b : ℝ) :
    middle s v a b = middle s v b a := by
  have hd := delta_pos hs hv
  unfold middle
  field_simp
  ring

theorem dominated (hs : 0 < s) (hv : s < v) (hb : 0 ≤ b)
    (h : b*v ≤ a*s) : b ≤ a := by
  apply le_of_mul_le_mul_right _ hs
  exact le_trans (mul_le_mul_of_nonneg_left hv.le hb) h

theorem symm (hs : 0 < s) (hv : s < v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cost s v a b = cost s v b a := by
  unfold cost
  by_cases h : b*v ≤ a*s
  · by_cases h' : a*v ≤ b*s
    · rw [le_antisymm (dominated hs hv ha h') (dominated hs hv hb h)]
    · simp only [h,h',ite_true,ite_false]
  · by_cases h' : a*v ≤ b*s
    · simp only [h,h',ite_true,ite_false]
    · simp only [h,h',ite_false]
      exact middle_symm hs hv a b

theorem complete (hs : 0 < s) (hv : s < v) (a b : ℝ) :
    middle s v a b = gap s v * a^2 +
      ((v^2+s^2)*b - 2*a*v*s)^2/((v^2+s^2)*(v^2-s^2)) := by
  have hd := delta_pos hs hv
  have hu : 0 < v^2+s^2 := by positivity
  unfold middle gap
  field_simp
  ring

theorem middle_lower (hs : 0 < s) (hv : s < v) (a b : ℝ) :
    gap s v * a^2 ≤ middle s v a b := by
  have hd := delta_pos hs hv
  rw [complete hs hv]
  exact le_add_of_nonneg_right (by positivity)

theorem middle_eq (hs : 0 < s) (hv : s < v) (a b : ℝ) :
    middle s v a b = gap s v * a^2 ↔ b = a * ratio s v := by
  have hd := delta_pos hs hv
  have hu : 0 < v^2+s^2 := by positivity
  rw [complete hs hv,add_eq_left,div_eq_zero_iff]
  simp only [ne_of_gt (mul_pos hu hd), or_false, sq_eq_zero_iff, sub_eq_zero]
  unfold ratio
  rw [← mul_div_assoc,eq_div_iff hu.ne']
  ring_nf

theorem outer_strict (hs : 0 < s) (hv : s < v) (ha : 0 < a) (hb : 0 ≤ b)
    (h : b*v ≤ a*s) : gap s v * a^2 < a^2-b^2 := by
  have h0 := lt_trans hs hv
  have hba : b < a := by
    apply lt_of_mul_lt_mul_right _ h0.le
    exact h.trans_lt (mul_lt_mul_of_pos_left hv ha)
  have hsq : 0 < a^2-b^2 := by nlinarith
  have hxy : (b*v)^2 ≤ (a*s)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a*s+b*v by positivity)]
  unfold gap
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos hsq (sq_pos_of_pos hs)]


theorem outer_lower (hs : 0 < s) (hv : s < v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : b*v ≤ a*s) : gap s v * a^2 ≤ a^2-b^2 := by
  obtain h0|h0 := ha.eq_or_lt
  · have hb0 := le_antisymm (le_trans (dominated hs hv hb h) h0.ge) hb
    rw [← h0,hb0]; simp
  exact (outer_strict hs hv h0 hb h).le

theorem lower (hs : 0 < s) (hv : s < v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gap s v * a^2 ≤ cost s v a b := by
  unfold cost
  split
  · exact outer_lower hs hv ha hb ‹_›
  split
  · rename_i h
    have hh : a^2 ≤ b^2 := by nlinarith [dominated hs hv ha h]
    exact (mul_le_mul_of_nonneg_left hh (gap_pos hs hv).le).trans (outer_lower hs hv hb ha h)
  exact middle_lower hs hv _ _

theorem unique (hs : 0 < s) (hv : s < v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : cost s v a b = gap s v * a^2) : b = a * ratio s v := by
  have h0 := lt_trans hs hv
  unfold cost at he
  split at he
  · rename_i h
    obtain ha'|ha' := ha.eq_or_lt
    · have hb0 := le_antisymm (le_trans (dominated hs hv hb h) ha'.ge) hb
      rw [← ha',zero_mul,hb0]
    exact False.elim ((outer_strict hs hv ha' hb h).ne he.symm)
  split at he
  · rename_i h
    obtain hb'|hb' := hb.eq_or_lt
    · have ha0 := le_antisymm (le_trans (dominated hs hv ha h) hb'.ge) ha
      rw [ha0,zero_mul,← hb']
    have hh : a^2 ≤ b^2 := by nlinarith [dominated hs hv ha h]
    have hx := (mul_le_mul_of_nonneg_left hh (gap_pos hs hv).le).trans_lt
      (outer_strict hs hv hb' ha h)
    exact False.elim (hx.ne he.symm)
  exact (middle_eq hs hv a b).mp he

theorem attained (hs : 0 < s) (hv : s < v) (ha : 0 ≤ a) :
    cost s v a (a * ratio s v) = gap s v * a^2 := by
  obtain h0|h0 := ha.eq_or_lt
  · rw [← h0]
    simp [cost]
  have hp := lt_trans hs hv
  have hw := ratio_window hs hv
  have lo : a*s < a * ratio s v * v := by
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left ((div_lt_iff₀ hp).mp hw.1) h0
  have hi : a * ratio s v * s < a*v := by
    rw [mul_assoc]
    have h : ratio s v * s < s := by simpa using mul_lt_mul_of_pos_right hw.2 hs
    exact mul_lt_mul_of_pos_left (h.trans hv) h0
  rw [cost,ite_eq_right lo.not_ge,ite_eq_right hi.not_ge]
  exact (middle_eq hs hv _ _).mpr rfl

theorem sharp (hs : 0 < s) (hv : s < v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gap s v * max (a^2) (b^2) ≤ cost s v a b := by
  have h₁ := lower hs hv ha hb
  have h₂ := lower hs hv hb ha
  rw [symm hs hv hb ha] at h₂
  rcases le_total (a^2) (b^2) with h|h
  · rwa [max_eq_right h]
  rwa [max_eq_left h]

theorem ratio_positive (hs : 0 < s) (hv : s < v) : 0 < ratio s v := by
  have hp := lt_trans hs hv
  exact lt_trans (show 0 < s/v by positivity) (ratio_window hs hv).1

theorem unit (hs : 0 < s) (hv : s < v) {r : ℝ} (hr : 0 ≤ r) :
    gap s v ≤ cost s v 1 r ∧
    (cost s v 1 r = gap s v ↔ r = ratio s v) ∧
    cost s v r 1 = cost s v 1 r := by
  have h₁ : (0:ℝ) ≤ 1 := by norm_num
  refine ⟨by simpa using lower hs hv h₁ hr,?_,symm hs hv hr h₁⟩
  constructor
  · intro he
    simpa using unique hs hv h₁ hr (by simpa using he)
  · rintro rfl
    simpa using attained hs hv h₁

theorem unit_branches (hs : 0 < s) (hv : s < v) (r : ℝ) :
    cost s v 1 r =
      if r ≤ s/v then 1-r^2
      else if v/s ≤ r then r^2-1
      else r^2-1+2*(v-r*s)^2/(v^2-s^2) := by
  have hp := lt_trans hs hv
  simp only [cost, middle,le_div_iff₀ hp,div_le_iff₀ hs,one_pow,one_mul]

theorem common_age (hs : 0 < s) (hv : s < v) :
    cost s v 1 1 = 2*(v-s)/(v+s) := by
  have hd := delta_pos hs hv
  have hp := lt_trans hs hv
  simp only [cost, middle, one_mul, hv.not_ge, ite_false, sub_self, zero_add]
  field_simp
  ring


theorem sharp_eq (hs : 0 < s) (hv : s < v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cost s v a b = gap s v * max (a^2) (b^2) ↔
    b = a * ratio s v ∨ a = b * ratio s v := by
  have hw := (ratio_window hs hv).2
  constructor
  · intro h
    rcases le_total (a^2) (b^2) with hle|hle
    · rw [max_eq_right hle, symm hs hv ha hb] at h
      exact Or.inr (unique hs hv hb ha h)
    rw [max_eq_left hle] at h
    exact Or.inl (unique hs hv ha hb h)
  rintro (e|e)
  · have hba : b ≤ a := by rw [e]; exact mul_le_of_le_one_right ha hw.le
    have hle : b^2 ≤ a^2 := by nlinarith
    rw [max_eq_left hle,e]
    exact attained hs hv ha
  have hab : a ≤ b := by rw [e]; exact mul_le_of_le_one_right hb hw.le
  have hle : a^2 ≤ b^2 := by nlinarith
  rw [max_eq_right hle,symm hs hv ha hb,e]
  exact attained hs hv hb

#print axioms delta_pos
#print axioms gap_pos
#print axioms ratio_window
#print axioms middle_symm
#print axioms dominated
#print axioms symm
#print axioms complete
#print axioms middle_lower
#print axioms middle_eq
#print axioms outer_strict
#print axioms outer_lower
#print axioms lower
#print axioms unique
#print axioms attained
#print axioms sharp
#print axioms ratio_positive
#print axioms unit
#print axioms unit_branches
#print axioms common_age
#print axioms sharp_eq

end EditPrice
