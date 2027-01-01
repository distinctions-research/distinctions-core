module

public import Distinctions.Comparison.Positive

@[expose] public section

/-!
# When Observers Compare, Theorem 1A

The rank condition is a nonvanishing minor through the blank. By blank
calibration all minors vanish if all minors through the blank vanish.
Fairness already follows from a scalar recurrence for the difference
of two continuation profiles. No short-depth bound on histories is used.
-/

namespace Distinctions.Comparison
variable {G : Type*} [Group G] {f : G → ℝ} {a b : G} {p : ℝ}

/-- The two-branch interruption table. -/
def mix (f : G → ℝ) (a b : G) (p : ℝ) (x y : G) : ℝ :=
  p*f (x*a*y) + (1-p)*f (x*b*y)

/-- An operational witness to profile rank greater than one. -/
def IndependentProfiles (f : G → ℝ) : Prop :=
  ∃ x y, f (x*y) ≠ f x * f y

theorem independent_iff (h : f 1 = 1) :
    IndependentProfiles f ↔ ∃ x y z w, f (x*z) * f (y*w) ≠ f (x*w) * f (y*z) := by
  constructor
  · rintro ⟨x,y,hxy⟩
    exact ⟨x,1,y,1,by simpa [h]⟩
  · rintro ⟨x,y,z,w,hm⟩
    by_contra hn
    unfold IndependentProfiles at hn
    push_neg at hn
    apply hm
    rw [hn x z,hn y w,hn x w,hn y z]
    ring

/-- A bounded nonzero profile cannot grow by a fixed factor greater
than one along a reversible change of context. -/
private theorem no_growth {d : G → ℝ} (hbounded : ∀ x, |d x| ≤ 2)
    {z : G} (hz : d z ≠ 0) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (a b : G) (he : ∀ x, p*d (x*a) + q*d (x*b) = 0) : p ≤ q := by
  by_contra! hlt
  have hp' : 0 < p := hq.trans_lt hlt
  have hstep (x : G) : p*|d x| = q*|d (x*(a⁻¹*b))| := by
    have h := he (x*a⁻¹)
    rw [inv_mul_cancel_right,mul_assoc] at h
    have h' := congrArg abs (eq_neg_of_add_eq_zero_left h)
    rwa [abs_mul,abs_neg,abs_mul,abs_of_nonneg hp,abs_of_nonneg hq] at h'
  have hq' : 0 < q := by
    rcases hq.eq_or_lt with hh|hh
    · rw [← hh] at hstep
      exact False.elim ((mul_pos hp' (abs_pos.mpr hz)).ne' (by simpa using (hstep z).symm))
    exact hh
  have hpow (n : ℕ) : |d (z*(a⁻¹*b)^n)| = (p/q)^n * |d z| := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,← mul_assoc,pow_succ,mul_comm ((p/q)^n),mul_assoc (p/q),← ih]
      rw [div_mul_eq_mul_div,eq_div_iff hq'.ne',mul_comm]
      exact (hstep _).symm
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2/|d z|) ((one_lt_div hq').mpr hlt)
  rw [div_lt_iff₀ (abs_pos.mpr hz),← hpow] at hn
  exact (not_lt_of_ge (hbounded _)) hn

theorem forced_fair (hb : ∀ x, |f x| ≤ 1) (hi : IndependentProfiles f)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (he : ∀ x y, mix f a b p x y = f x * f y)
    (h1 : f 1 = 1) : p = 1/2 := by
  obtain ⟨z,y,hz⟩ := hi
  let d (x : G) := f (x*y) - f x * f y
  have hd : ∀ x, |d x| ≤ 2 := by
    intro x
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have hm := mul_le_mul (hb x) (hb y) (abs_nonneg _) zero_le_one
    linarith [hb (x*y)]
  have hz' : d z ≠ 0 := sub_ne_zero.mpr hz
  have h (x : G) : p*d (x*a) + (1-p)*d (x*b) = 0 := by
    have hxy := he x y
    have hx := he x 1
    simp only [mix,mul_one,h1] at hxy hx
    unfold d
    linear_combination hxy - f y * hx
  have hq := sub_nonneg.mpr hp.2
  have hl := no_growth hd hz' hp.1 hq a b h
  have hr := no_growth hd hz' hq hp.1 b a (fun x => by rw [add_comm];exact h x)
  linarith

/-- Positivity of just three histories suffices to remove a history
with perfect return from any continuation. -/
theorem Replacement.fixes_blank {m : G} (h : Replacement f m) (ha : f a = 1) (x : G) :
    f (x*a) = f x := by
  let d := f x - f (x*a)
  let g : Fin 3 → G := ![1,a,x⁻¹]
  let c : Fin 3 → ℝ := ![1,-1,-d]
  have hp := (h.positive g).test c
  have he (i j : Fin 3) := h.kernel_symm g i j
  rw [Fin.sum_univ_three] at hp
  simp only [Fin.sum_univ_three,he 0 2,he 1 2,he 1 0] at hp
  simp [g,c,kernel,h.blank,ha] at hp
  unfold d at hp
  nlinarith [sq_nonneg (f x - f (x*a))]

end Distinctions.Comparison
