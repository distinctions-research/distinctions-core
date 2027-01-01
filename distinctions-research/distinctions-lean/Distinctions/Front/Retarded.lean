module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Retarded uniqueness modulo contact

Gravity to Common World XL. Compare directed, already contracted scalar
responses on pairs of test labels. The skew data may disagree by a polynomial
on each affine line away from the vertex, with arbitrary degree per line.
An open patch missed by both time orientations kills this ambiguity. A
forward support disjoint from its reverse off the vertex then fixes each
directed response, even if the two speed bounds are different.

The passage from frequency-space zero modes to such polynomials is an
assumption here. We work with pointwise responses, without claiming a
Fourier or distributional support theorem.
-/

noncomputable section
namespace Distinctions.Front.Retarded
open Filter Topology

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The polynomial need not interpolate the value at the vertex. -/
def LinePolynomial (f : E → ℝ) : Prop :=
  ∀ a d : E, ∃ p : Polynomial ℝ, ∀ t : ℝ, a + t • d ≠ 0 →
    f (a + t • d) = p.eval t

theorem eliminate {f : E → ℝ} (hf : LinePolynomial f) {a : E}
    (h : ∀ᶠ y in 𝓝 a, y ≠ 0 ∧ f y = 0) (x : E) (hx : x ≠ 0) : f x = 0 := by
  let g := fun t : ℝ => a + t • (x-a)
  have hc : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto g (𝓝 0) (𝓝 a) := by simpa [g] using hc.tendsto 0
  obtain ⟨p,hp⟩ := hf a (x-a)
  have hz : p = 0 := by
    apply p.eq_zero_of_infinite_isRoot
    apply infinite_of_mem_nhds (0:ℝ)
    filter_upwards [ht.eventually h] with t h'
    exact Polynomial.IsRoot.def.mpr ((hp t h'.1).symm.trans h'.2)
  have he : a + (1:ℝ) • (x-a) = x := by rw [one_smul,add_sub_cancel]
  simpa only [he,hz,Polynomial.eval_zero] using hp 1 (he.trans_ne hx)

abbrev Response (T E : Type*) := T → T → E → ℝ

variable {K L : Response T E} {F G : Set E}

omit [NormedSpace ℝ E] in
def skew (K : Response T E) (a b : T) (x : E) : ℝ :=
  K a b x - K b a (-x)

def Supported (F : Set E) (K : Response T E) : Prop :=
  ∀ a b x, x ∉ F → K a b x = 0

def SkewData (K L : Response T E) : Prop :=
  ∀ a b, LinePolynomial (fun x => skew K a b x - skew L a b x)

def Contact (K L : Response T E) : Prop :=
  ∀ a b x, x ≠ 0 → K a b x = L a b x

/-- The skew comparison does not yet require a time orientation. -/
theorem skew_unique (hf : Supported F K) (hg : Supported G L)
    (gap : ∃ z, ∀ᶠ x in 𝓝 z, x ≠ 0 ∧ x ∉ F ∪ G ∧ -x ∉ F ∪ G)
    (data : SkewData K L) : Contact (skew K) (skew L) := by
  obtain ⟨z,hz⟩ := gap
  intro a b x hx
  refine sub_eq_zero.mp (eliminate (data a b) (a:=z) ?_ x hx)
  filter_upwards [hz] with y hy
  refine ⟨hy.1,?_⟩
  simp only [skew,hf a b y (fun h => hy.2.1 (Or.inl h)),
    hg a b y (fun h => hy.2.1 (Or.inr h)),
    hf b a (-y) (fun h => hy.2.2 (Or.inl h)),
    hg b a (-y) (fun h => hy.2.2 (Or.inr h)), sub_self]

/-- Agreement of the skew data modulo polynomial zero modes suffices
for directed agreement off the vertex. The separation is for the union
of the two supports, so it excludes cross terms as well. -/
theorem unique (hf : Supported F K) (hg : Supported G L)
    (gap : ∃ z, ∀ᶠ x in 𝓝 z, x ≠ 0 ∧ x ∉ F ∪ G ∧ -x ∉ F ∪ G)
    (sep : ∀ x, x ∈ F ∪ G → -x ∈ F ∪ G → x = 0)
    (data : SkewData K L) : Contact K L := by
  intro a b x hx
  by_cases h : x ∈ F ∪ G
  · have hn : -x ∉ F ∪ G := fun h' => hx (sep x h h')
    have he := skew_unique hf hg gap data a b x hx
    simpa only [skew,hf b a (-x) (fun h' => hn (Or.inl h')),
      hg b a (-x) (fun h' => hn (Or.inr h')),sub_zero] using he
  · exact (hf _ _ _ (fun h' => h (Or.inl h'))).trans
      (hg _ _ _ (fun h' => h (Or.inr h'))).symm

variable {V : Type*} [NormedAddCommGroup V] {v w : ℝ}

def cone (V : Type*) [NormedAddCommGroup V] (v : ℝ) : Set (ℝ × V) :=
  {x | 0 ≤ x.1 ∧ ‖x.2‖ ≤ v*x.1}

theorem cone_separation (x : ℝ × V)
    (hf : x ∈ cone V v ∪ cone V w) (hr : -x ∈ cone V v ∪ cone V w) : x = 0 := by
  have ht : 0 ≤ x.1 := hf.elim (fun h => h.1) (fun h => h.1)
  have ht' : 0 ≤ -x.1 := hr.elim (fun h => h.1) (fun h => h.1)
  have he := le_antisymm (neg_nonneg.mp ht') ht
  refine Prod.ext he (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))
  rcases hf with h|h <;> simpa only [he,mul_zero] using h.2

/-- Around any simultaneous, spatially separated event, both time
orientations of a finite-speed cone miss an entire neighborhood. -/
theorem misses (v : ℝ) (u : V) (hu : u ≠ 0) :
    ∀ᶠ x in 𝓝 ((0:ℝ),u), x ∉ cone V v ∧ -x ∉ cone V v := by
  have ha : ∀ᶠ x in 𝓝 ((0:ℝ),u), v*x.1 < ‖x.2‖ :=
    (isOpen_lt (continuous_const.mul continuous_fst) continuous_snd.norm).mem_nhds
      (by simpa using norm_pos_iff.mpr hu)
  have hb : ∀ᶠ x in 𝓝 ((0:ℝ),u), v*(-x.1) < ‖x.2‖ :=
    (isOpen_lt (continuous_const.mul continuous_fst.neg) continuous_snd.norm).mem_nhds
      (by simpa using norm_pos_iff.mpr hu)
  filter_upwards [ha,hb] with x h h'
  refine ⟨fun hx => (not_le.mpr h) hx.2, fun hx => (not_le.mpr h') ?_⟩
  have he : ‖-x.2‖ ≤ v * (-x.1) := hx.2
  rwa [norm_neg] at he

theorem finite_speed [NormedSpace ℝ V] [Nontrivial V] {A B : Response T (ℝ × V)}
    (hf : Supported (cone V v) A) (hg : Supported (cone V w) B)
    (data : SkewData A B) : Contact A B := by
  apply unique hf hg _ cone_separation data
  obtain ⟨u,hu⟩ := exists_ne (0:V)
  refine ⟨(0,u),?_⟩
  filter_upwards [misses v u hu, misses w u hu] with x hv hw
  refine ⟨?_,not_or.mpr ⟨hv.1,hw.1⟩,not_or.mpr ⟨hv.2,hw.2⟩⟩
  rintro rfl
  exact hv.1 ⟨le_rfl,by simp⟩

/-- If a forward displacement for the first model is a reverse displacement
for the other, a pulse and a negative reversed pulse have identical skew.
At the vertex this witnesses the irreducible contact ambiguity. Away from
the vertex it shows why separation of the individual cones is insufficient. -/
theorem crossing {x : E} (hx : x ∈ F) (hy : -x ∈ G) :
    ∃ A B : Response Unit E, Supported F A ∧ Supported G B ∧
      skew A = skew B ∧ SkewData A B ∧ A () () x ≠ B () () x := by
  classical
  let A : Response Unit E := fun _ _ y => if y = x then 1 else 0
  let B : Response Unit E := fun _ _ y => -A () () (-y)
  have he : skew A = skew B := by
    funext a b y
    change A () () y - A () () (-y) = -A () () (-y) - -A () () (- -y)
    rw [neg_neg]
    abel
  refine ⟨A,B,?_,?_,he,?_,?_⟩
  · intro _ _ y hn
    have h : y ≠ x := fun h => hn (h.symm ▸ hx)
    exact if_neg h
  · intro _ _ y hn
    have h : -y ≠ x := fun h => hn ((neg_eq_iff_eq_neg.mp h).symm ▸ hy)
    simp only [B,A,if_neg h,neg_zero]
  · intro a b c d
    refine ⟨0, fun t _ => ?_⟩
    simp only [he,sub_self,Polynomial.eval_zero]
  · by_cases h : -x = x <;> norm_num [A,B,h]

theorem contact_freedom (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (v w : ℝ) :
    ∃ A B : Response Unit (ℝ × V), Supported (cone V v) A ∧ Supported (cone V w) B ∧
      skew A = skew B ∧ SkewData A B ∧ A () () 0 ≠ B () () 0 :=
  crossing ⟨le_rfl,by simp⟩ (by rw [neg_zero]; exact ⟨le_rfl,by simp⟩)

/-- A purely temporal world has a pointed forward support but no exterior
patch. Its retarded ramp has polynomial skew and survives away from zero. -/
theorem no_gap :
    ∃ A B : Response Unit ℝ, Supported (Set.Ici 0) A ∧ Supported (Set.Ici 0) B ∧
      SkewData A B ∧ A () () 1 ≠ B () () 1 := by
  let A : Response Unit ℝ := fun _ _ x => max x 0
  let B : Response Unit ℝ := fun _ _ _ => 0
  have hs : ∀ a b x, skew A a b x = x := by
    intro a b x
    change max x 0 - max (-x) 0 = x
    rcases le_total x 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  refine ⟨A,B,?_,fun _ _ _ _ => rfl,?_,by norm_num [A,B]⟩
  · intro _ _ x hx
    exact max_eq_right (le_of_not_ge hx)
  · intro a b c d
    refine ⟨Polynomial.C c + Polynomial.X * Polynomial.C d,fun t _ => ?_⟩
    have hz : ∀ x, skew B a b x = 0 := fun x => sub_self _
    simp only [hs,hz,sub_zero,smul_eq_mul,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X]

end Distinctions.Front.Retarded
