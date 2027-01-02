module
public import Spacetime.WorkerRetry

/-!
# A forbidden three-pivot word and six inaccessible modes

Number pivots from one. Projecting out all signs, the successful word
2,3 always disables 2. With equal channel weights there are six explicit
antisymmetric eigenvectors supported on 0011 and 1100. Side launches
are orthogonal to them. This does not assert cyclicity on their complement.
-/

@[expose] public section
namespace Workers.Forbidden
open Matrix

def enabled (k : Letter) (x : Site) : Prop := step k x ≠ x
instance (k : Letter) (x : Site) : Decidable (enabled k x) := by unfold enabled; infer_instance

def mid (i : Fin 2) : Letter := ⟨i.val+2, by omega⟩
def right (i : Fin 2) : Letter := ⟨i.val+4, by omega⟩

set_option maxHeartbeats 3000000 in
theorem endpoint : ∀ (x : Site) (i j : Fin 2),
    enabled (mid i) x → enabled (right j) (step (mid i) x) →
      let y := step (right j) (step (mid i) x)
      (word y = 6 ∨ word y = 9) ∧ ∀ k : Fin 2, ¬ enabled (mid k) y := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem reachable : ∀ (x : Site), word x = 6 ∨ word x = 9 →
    let z := step (right 0) x
    enabled (right 0) x ∧ enabled (mid 0) z := by
  decide +kernel

theorem exact_range (y : Site) :
    (∃ (x : Site) (i j : Fin 2), enabled (mid i) x ∧ enabled (right j) (step (mid i) x) ∧
      step (right j) (step (mid i) x) = y) ↔ word y = 6 ∨ word y = 9 := by
  constructor
  · rintro ⟨x,i,j,u,v,rfl⟩
    exact (endpoint x i j u v).1
  · intro h
    obtain ⟨u,v⟩ := reachable y h
    refine ⟨step (mid 0) (step (right 0) y), 0, 0, ?_, ?_, ?_⟩
    · unfold enabled at *
      rw [step_step]
      exact Ne.symm v
    · rw [step_step]
      unfold enabled at *
      rw [step_step]
      exact Ne.symm u
    · rw [step_step, step_step]

abbrev Pair := Fin 6
def leftSite : Pair → Site := ![1,4,8,50,55,56]
def rightSite : Pair → Site := ![2,5,9,51,57,58]

def wave (j : Pair) (x : Site) : ℤ :=
  if x = leftSite j then 1 else if x = rightSite j then -1 else 0

set_option maxHeartbeats 4500000 in
theorem eigen_base : ∀ j x, action 0 0 (wave j) x = 20 * wave j x := by decide +kernel

theorem labels : ∀ j,
    sign (rightSite j) 0 = sign (leftSite j) 0 ∧
    sign (rightSite j) 4 = sign (leftSite j) 4 := by decide +kernel

theorem peaks : ∀ i j, wave i (leftSite j) = if i = j then 1 else 0 := by decide +kernel

theorem fixed_side : ∀ j (k : Letter), (k.val < 2 ∨ 4 ≤ k.val) →
    step k (leftSite j) = leftSite j ∧ step k (rightSite j) = rightSite j := by decide +kernel

theorem side_vanish {k : Letter} {x : Site} (hk : k.val < 2 ∨ 4 ≤ k.val)
    (hx : enabled k x) (j : Pair) : wave j (step k x) = 0 := by
  obtain ⟨hl,hr⟩ := fixed_side j k hk
  have ne (z : Site) (hz : step k z = z) : step k x ≠ z := by
    intro h
    have u := step_step k x
    rw [h,hz] at u
    exact hx (h.trans u)
  simp [wave, ne _ hl, ne _ hr]

theorem eigen (a b : ℤ) (j : Pair) (x : Site) :
    action a b (wave j) x = (bias a b (leftSite j) + 20) * wave j x := by
  have e := eigen_base j x
  have aux : action a b (wave j) x = bias a b x * wave j x + action 0 0 (wave j) x := by
    simp [action, bias]
  rw [aux, e, add_mul]
  by_cases h : x = leftSite j
  · rw [h]
  by_cases h' : x = rightSite j
  · rw [h', bias, bias, (labels j).1, (labels j).2]
  simp [wave,h,h']

noncomputable section

def state (j : Pair) : State := fun x => (wave j x : ℝ)
def mode (j : Pair) : Site → ℂ := fun x => (state j x : ℂ)

theorem six_independent : LinearIndependent ℂ mode := by
  rw [Fintype.linearIndependent_iff]
  intro c h j
  have t := congrFun h (leftSite j)
  simpa [Finset.sum_apply, mode, state, peaks, apply_ite, mul_ite] using t

theorem eigen_H (a b : ℤ) (j : Pair) :
    H a b *ᵥ mode j = (((bias a b (leftSite j) : ℂ) + 20) / 20) • mode j := by
  funext x
  change (H a b * col (state j)) x () = _
  rw [applied]
  unfold state
  rw [action_cast, eigen]
  simp only [Pi.smul_apply, mode, state, smul_eq_mul]
  push_cast
  ring

def availability : Sq := diagonal (fun x => if enabled (mid 0) x then 1 else 0)

theorem sees : ∀ j, enabled (mid 0) (leftSite j) ∧ enabled (mid 0) (rightSite j) := by
  decide +kernel

theorem eigen_availability (j : Pair) : availability *ᵥ mode j = mode j := by
  funext x
  rw [availability, Matrix.mulVec_diagonal]
  by_cases e : enabled (mid 0) x
  · simp [e]
  have l : x ≠ leftSite j := by rintro rfl; exact e (sees j).1
  have r : x ≠ rightSite j := by rintro rfl; exact e (sees j).2
  simp [mode, state, wave, l, r]

theorem side_orthogonal {k : Letter} {x : Site} (hk : k.val < 2 ∨ 4 ≤ k.val)
    (hx : enabled k x) (j : Pair) :
    star (mode j) ⬝ᵥ (Pi.single (step k x) 1 : Site → ℂ) = 0 := by
  simp [mode, state, side_vanish hk hx, dotProduct_single]

theorem hermitian_H (a b : ℤ) : (H a b).IsHermitian := by
  have eq (k : Letter) (x y : Site) : (step k x = y) ↔ (step k y = x) := by
    constructor
    · rintro rfl
      exact step_step k x
    · rintro rfl
      exact step_step k y
  have sym (x y : Site) : integerH a b x y = integerH a b y x := by
    by_cases h : x = y
    · rw [h]
    · simp only [integerH, Matrix.of_apply, ite_eq_right h, ite_eq_right (Ne.symm h)]
      simp_rw [eq _ x y]
  ext i j
  simp [H, Matrix.map_apply, sym j i]

theorem hermitian_availability : availability.IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [availability, apply_ite]
  simp [availability, h, Ne.symm h]

def Invisible (u : Site → ℂ) := ∀ j, star (mode j) ⬝ᵥ u = 0

theorem preserve {A : Sq} (ha : A.IsHermitian) (he : ∀ j, ∃ d : ℂ, A *ᵥ mode j = d • mode j)
    {u : Site → ℂ} (h : Invisible u) : Invisible (A *ᵥ u) := by
  intro j
  obtain ⟨d,hd⟩ := he j
  rw [Matrix.dotProduct_mulVec, ← ha.eq, ← Matrix.star_mulVec, hd, star_smul, smul_dotProduct,
      h j, smul_zero]

theorem preserve_H (a b : ℤ) {u : Site → ℂ} (h : Invisible u) : Invisible (H a b *ᵥ u) :=
  preserve (hermitian_H a b) (fun j => ⟨_, eigen_H a b j⟩) h

theorem preserve_availability {u : Site → ℂ} (h : Invisible u) :
    Invisible (availability *ᵥ u) :=
  preserve hermitian_availability (fun j => ⟨1, by rw [one_smul, eigen_availability]⟩) h

theorem low_invisible {a b : ℤ} {e : ℝ} {u : Site → ℂ}
    (h : H a b *ᵥ u = (e : ℂ) • u)
    (low : ∀ j, e < ((bias a b (leftSite j) : ℝ) + 20) / 20) : Invisible u := by
  intro j
  have t := congrArg (fun v => star (mode j) ⬝ᵥ v) h
  rw [Matrix.dotProduct_mulVec, ← (hermitian_H a b).eq, ← Matrix.star_mulVec, eigen_H,
    star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at t
  by_contra ne
  have z := congrArg Complex.re (mul_right_cancel₀ ne t)
  norm_num [Complex.div_re] at z
  linarith [low j]
def readout : (Site → ℂ) →ₗ[ℂ] Pair → ℂ where
  toFun u j := star (mode j) ⬝ᵥ u
  map_add' _ _ := by ext i; exact dotProduct_add _ _ _
  map_smul' _ _ := by ext i; exact dotProduct_smul _ _ _

theorem onto : Function.Surjective readout := by
  intro f
  refine ⟨∑ j, f j • (Pi.single (leftSite j) 1 : Site → ℂ), ?_⟩
  ext i
  change star (mode i) ⬝ᵥ _ = _
  rw [dotProduct_sum]
  simp [dotProduct_smul, mode, state, peaks, apply_ite]

theorem dimension : Module.finrank ℂ (LinearMap.ker readout) = 54 := by
  have h := LinearMap.finrank_range_add_finrank_ker readout
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_pi, Module.finrank_pi] at h
  norm_num [Pair, Site] at h
  omega


theorem kernel_iff (u : Site → ℂ) :
    u ∈ LinearMap.ker readout ↔ Invisible u := by
  rw [LinearMap.mem_ker, funext_iff]
  rfl

theorem ground_in_kernel {a b : ℤ} (ha : a = 1 ∨ a = 3) (hb : b = 1 ∨ b = 3)
    {u : Site → ℂ} (h : H a b *ᵥ u = (bottom a b : ℂ) • u) :
    u ∈ LinearMap.ker readout := by
  apply (kernel_iff _).mpr
  apply low_invisible h
  have w := certificate _ _ _ _ _ check11
  have x := certificate _ _ _ _ _ check13
  have y := certificate _ _ _ _ _ check31
  have z := certificate _ _ _ _ _ check33
  norm_num at w x y z
  have e : bottom a b < 1/2 := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> linarith
  intro j
  have low : (-6 : ℤ) ≤ bias a b (leftSite j) := by
    unfold bias sign
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> split_ifs <;> norm_num
  have bd : (-6 : ℝ) ≤ (bias a b (leftSite j) : ℝ) := by exact_mod_cast low
  linarith


/-- The same 54-dimensional space contains the whole orbit generated by
the Hamiltonian and the availability test, including coherent sums. -/
inductive Generated (a b : ℤ) (u : Site → ℂ) : (Site → ℂ) → Prop
  | start : Generated a b u u
  | evolve {v} : Generated a b u v → Generated a b u (H a b *ᵥ v)
  | available {v} : Generated a b u v → Generated a b u (availability *ᵥ v)
  | add {v w} : Generated a b u v → Generated a b u w → Generated a b u (v+w)
  | scale {v} (c : ℂ) : Generated a b u v → Generated a b u (c • v)

theorem generated_bound {a b : ℤ} {u v : Site → ℂ}
    (hu : u ∈ LinearMap.ker readout) (hv : Generated a b u v) :
    v ∈ LinearMap.ker readout := by
  induction hv with
  | start => exact hu
  | evolve _ ih => exact (kernel_iff _).mpr (preserve_H _ _ ((kernel_iff _).mp ih))
  | available _ ih => exact (kernel_iff _).mpr (preserve_availability ((kernel_iff _).mp ih))
  | add _ _ ih jh => exact Submodule.add_mem _ ih jh
  | scale c _ ih => exact Submodule.smul_mem _ c ih

end
end Workers.Forbidden
