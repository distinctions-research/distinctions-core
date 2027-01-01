module

public import Distinctions.Radiation.Axis

@[expose] public section

/-!
# One fixed duration meets every future mass shell

On any bounded interval of radii, only finitely many integers can resonate
with a projected phase. Each preimage has at most two points. This gives
a witness inside every positive interval for a single arbitrary duration.
-/
noncomputable section
namespace Distinctions.Radiation
open Set Flight

def omega (m r : ℝ) := Real.sqrt (m^2+r^2)

theorem omega_sq (m r : ℝ) : omega m r ^ 2 = m^2+r^2 :=
  Real.sq_sqrt (by positivity)

private theorem fiber (m c u : ℝ) (hc : c^2 < 1) :
    {r | omega m r - c*r = u}.Finite := by
  by_cases he : ∃ r, omega m r - c*r = u
  · obtain ⟨x,hx⟩ := he
    refine ((finite_singleton x).union (finite_singleton (2*u*c/(1-c^2)-x))).subset ?_
    intro y hy
    change omega m y - c*y = u at hy
    by_cases h : y = x
    · exact Or.inl h
    right
    change y = 2*u*c/(1-c^2)-x
    rw [eq_sub_iff_add_eq,eq_div_iff (by linarith : 1-c^2 ≠ 0)]
    have a := omega_sq m x
    have b := omega_sq m y
    rw [sub_eq_iff_eq_add.mp hx] at a
    rw [sub_eq_iff_eq_add.mp hy] at b
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination a - b
  · exact finite_empty.subset (fun x hx => (he ⟨x,hx⟩).elim)

def bad (m b c lo hi : ℝ) :=
  {r ∈ Icc lo hi | ray b (omega m r - c*r) = 0}

theorem finite_bad (m b c lo hi : ℝ) (hb : 0 < b) (hc : c^2 < 1) :
    (bad m b c lo hi).Finite := by
  let f (r : ℝ) := b*(omega m r - c*r)
  have hf : Continuous f := by unfold f omega; fun_prop
  have hk := (isCompact_Icc (a:=lo) (b:=hi)).image hf
  obtain ⟨L,hL⟩ := hk.bddBelow
  obtain ⟨H,hH⟩ := hk.bddAbove
  refine ((finite_Icc ⌊L⌋ ⌈H⌉).biUnion
    (fun n _ => fiber m c ((n:ℝ)/b) hc)).subset ?_
  rintro r ⟨hr,he⟩
  unfold ray at he
  split at he
  · have hn : -((b:ℂ)*(2*Real.pi*Complex.I)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne')
        (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero))
    exact (hn he).elim
  · rename_i hn
    have hz := (div_eq_zero_iff.mp he).resolve_right (Complex.ofReal_ne_zero.mpr hn)
    obtain ⟨n,hn'⟩ := (factor_zero _).mp hz
    have hn'' : (n:ℝ) ∈ f '' Icc lo hi := ⟨r,hr,hn'⟩
    refine mem_iUnion₂.mpr ⟨n,⟨Int.cast_le (R:=ℝ) |>.mp ((Int.floor_le L).trans (hL hn'')),
      Int.cast_le (R:=ℝ) |>.mp ((hH hn'').trans (Int.le_ceil H))⟩,?_⟩
    exact (eq_div_iff hb.ne').mpr ((mul_comm _ _).trans hn')

theorem simultaneous {p b lo hi : ℝ} (m : ℝ) (hp : p^2 < 1) (hb : 0 < b)
    (hl : lo < hi) :
    ∃ r ∈ Ioo lo hi, transfer (flat (omega m r)) b ≠ 0 ∧
      transfer (tilt p (omega m r) r) b ≠ 0 := by
  have hfin := ((finite_bad m b 0 lo hi hb (by norm_num)).union
    (finite_bad m b p lo hi hb hp)).union (finite_bad m b (-p) lo hi hb (by rw [neg_sq]; exact hp))
  obtain ⟨r,hr,hout⟩ := Set.not_subset.mp (show ¬ (Ioo lo hi) ⊆ _ from
    fun h => Ioo_infinite hl (hfin.subset h))
  have hr' := Ioo_subset_Icc_self hr
  have h₀ : ray b (omega m r - 0*r) ≠ 0 := fun h => hout (.inl (.inl ⟨hr',h⟩))
  have h₁ : ray b (omega m r - p*r) ≠ 0 := fun h => hout (.inl (.inr ⟨hr',h⟩))
  have h₂ : ray b (omega m r - (-p)*r) ≠ 0 := fun h => hout (.inr ⟨hr',h⟩)
  simp only [zero_mul,sub_zero,neg_mul,sub_neg_eq_add] at h₀ h₂
  refine ⟨r,hr,?_,?_⟩ <;>
    simp [transfer,Fin.prod_univ_four,flat,tilt,rays,h₀,h₁,h₂]

/-- For p in (0,1) the three settings have a common mass squared 1-p². -/
def diag (p : ℝ) := Real.sqrt (p^2/2)

theorem diag_sq (p : ℝ) : 2 * (diag p)^2 = p^2 := by
  rw [diag,Real.sq_sqrt (by positivity)]
  ring

def trial (p b m r : ℝ) := D p (diag p) (omega m r) r
  (transfer (flat (omega m r)) b) (transfer (tilt p (omega m r) r) b)

theorem always_dark (p b m r : ℝ) :
    plus (trial p b m r) = 0 ∧ cross (trial p b m r) = 0 ∧
    (∀ j, contract (axis (omega m r) r) j (trial p b m r) = 0) ∧
    trace (trial p b m r) = ((1-p^2:ℝ):ℂ) * energy (trial p b m r) := by
  unfold trial
  refine ⟨(dark _ _ _ _ _).1,(dark _ _ _ _ _).2,physical _ _ _ _ _ _,?_⟩
  push_cast
  exact (signal _ _ _ _ _ _).2

theorem bright_energy {p b lo hi : ℝ} (m : ℝ) (hp : 0 < p) (hs : p^2 < 1)
    (hb : 0 < b) (hl : 0 ≤ lo) (hi' : lo < hi) :
    ∃ r ∈ Ioo lo hi, energy (trial p b m r) ≠ 0 := by
  obtain ⟨r,hr,hu,hv⟩ := simultaneous m hs hb hi'
  have hr' := hl.trans_lt hr.1
  have hw : 0 < omega m r := by unfold omega; positivity
  have ht : 0 < diag p := by unfold diag; positivity
  refine ⟨r,hr,?_⟩
  unfold trial
  rw [(signal _ _ _ _ _ _).1]
  simp [hu,hv,hw.ne',hp.ne',ht.ne',hr'.ne']

/-- Scalar trace and the residual that vanishes for the massive pure
scalar ratio. Nonzero residual excludes that ratio when m > 0. -/
def residual (J : Tensor) (m r : ℝ) :=
  (3:ℂ)*m^2*energy J + (r:ℂ)^2*trace J

theorem every_shell {p b lo hi : ℝ} (m : ℝ) (hp : 0 < p) (hs : p^2 < 1)
    (hb : 0 < b) (hl : 0 ≤ lo) (hi' : lo < hi) :
    ∃ r ∈ Ioo lo hi, trace (trial p b m r) ≠ 0 ∧ residual (trial p b m r) m r ≠ 0 := by
  obtain ⟨r,hr,he⟩ := bright_energy m hp hs hb hl hi'
  have hr' := hl.trans_lt hr.1
  have hm := sub_pos.mpr hs
  have ht := (always_dark p b m r).2.2.2
  refine ⟨r,hr,ht.trans_ne (mul_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne') he),?_⟩
  have hf : 0 < 3*m^2+r^2*(1-p^2) := by positivity
  have h : residual (trial p b m r) m r =
      ((3*m^2+r^2*(1-p^2):ℝ):ℂ) * energy (trial p b m r) := by
    rw [residual,ht]
    push_cast
    ring
  exact h.trans_ne (mul_ne_zero (Complex.ofReal_ne_zero.mpr hf.ne') he)

end Distinctions.Radiation
