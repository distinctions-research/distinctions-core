module

public import Distinctions.Probe.FiveCalibration
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Every finite fair binary table has a five-pattern readout

*One Local Probe* §§19–21, 22D. We give the class bit its own register,
using twice as many labels as the paper. Within each class the labels
are bit vectors on X with one extra sign bit. This also works when X has
a single element, with no choice of a distinguished setting.
-/

noncomputable section
namespace Distinctions.Probe.Fair
open Quartic Five Real Filter Topology

def sign (a : Bool) : ℝ := if a then 1 else -1

@[simp] theorem sign_abs (a : Bool) : |sign a| = 1 := by cases a <;> norm_num [sign]

variable {X Y : Type} (C : X → Y → ℝ)

def table (x : X) (a : Bool) (y : Y) (b : Bool) :=
  (1 + sign b * (sign a * C x y)) / 4

theorem fair (x : X) (y : Y) (s : Bool) :
    table C x true y s + table C x false y s = 1/2 ∧
    table C x s y true + table C x s y false = 1/2 := by
  cases s <;> norm_num [table,sign] <;> ring

theorem table_nonneg (hC : ∀ x y, |C x y| ≤ 1) (x : X) (a : Bool) (y : Y) (b : Bool) :
    0 ≤ table C x a y b := by
  have h : |sign b * (sign a * C x y)| ≤ 1 := by simpa [abs_mul] using hC x y
  unfold table
  linarith only [(abs_le.mp h).1]

abbrev Label (X : Type) := (X → ZMod 2) × ZMod 2

private theorem double (i : Label X) : i+i = 0 := by
  have h : ∀ a : ZMod 2, a+a = 0 := by decide
  exact Prod.ext (funext fun _ => h _) (h _)

private theorem neg_label (i : Label X) : -i = i := neg_eq_of_add_eq_zero_right (double i)

variable [DecidableEq X]

def code (p : X × Bool) : Label X :=
  (fun i => if i = p.1 then 1 else 0, if p.2 then 1 else 0)

theorem code_injective : Function.Injective (code (X := X)) := by
  rintro ⟨x,a⟩ ⟨x',a'⟩ h
  have hx : x = x' := by
    by_contra hne
    have he := congrArg (fun z : Label X => z.1 x) h
    simp [code,hne] at he
  subst x'
  have ha := congrArg Prod.snd h
  cases a <;> cases a' <;> simp_all [code]

def response (y : Y) : Label X → ℝ :=
  Function.extend code (fun p => sign p.2 * C p.1 y) (fun _ => 0)

def kernel (d : Y × Bool) (i j : Label X) :=
  sign d.2 * response C d.1 (i+j)

theorem kernel_bound (hC : ∀ x y, |C x y| ≤ 1) (d : Y × Bool) (i j : Label X) :
    |kernel C d i j| ≤ 1 := by
  rw [kernel, abs_mul, sign_abs, one_mul]
  unfold response
  by_cases h : ∃ p, code p = i+j
  · obtain ⟨p,hp⟩ := h
    rw [← hp,code_injective.extend_apply,abs_mul,sign_abs,one_mul]
    exact hC _ _
  · rw [Function.extend_apply' _ _ _ h]
    norm_num

theorem kernel_code (x : X) (a : Bool) (y : Y) (b : Bool) :
    (1 + kernel C (y,b) 0 (code (x,a))) / 4 = table C x a y b := by
  rw [kernel,zero_add,response,code_injective.extend_apply]
  rfl

variable [Fintype X]

def gate (x : X) (a : Bool) := marker (Equiv.addLeft (code (x,a)))

theorem gate_invariant (x : X) (a : Bool) (d : Y × Bool) (z : State (Label X)) :
    readout (kernel C d) ((gate x a).val.val z) = readout (kernel C d) z := by
  refine marker_invariant _ _ (fun i j => by simp [kernel, add_comm]) ?_ z
  intro i j
  change kernel C d (code (x,a)+i) (code (x,a)+j) = _
  unfold kernel
  rw [add_add_add_comm, double, zero_add]

theorem all_histories (hC : ∀ x y, |C x y| ≤ 1) (y : Y) (w : History (Label X)) :
    let q := fun b => readout (kernel C (y,b)) (w.val blank)
    (∀ b, 0 ≤ q b ∧ q b ≤ 1/2) ∧
    q true + q false = total (w.val blank).2.1 (w.val blank).2.2 := by
  refine ⟨fun b => readout_bounds (kernel_bound C hC _ ) _ ((w.property blank).trans blank_norm), ?_⟩
  have hn : kernel C (y,false) = -kernel C (y,true) := by
    funext i j
    simp [kernel,sign]
  dsimp only
  rw [hn]
  exact (nonsignalling _ _ _).1

theorem rank_five (y : Y) {θ : ℝ} (h : Aperiodic θ) :
    Module.finrank ℝ (patterns (profiles (kernel C) θ)) = 5 :=
  profiles_rank _ (y,true) h

omit [Fintype X] in
private theorem code_at_zero (x : X) (a : Bool) :
    (Equiv.addLeft (code (x,a))).symm 0 = code (x,a) := by
  simp [Equiv.addLeft_symm_apply, neg_label]

theorem weak_readout {t : ℕ → ℝ} (hn : ∀ n, sin (t n) ≠ 0)
    (hc : Tendsto (fun n => cos (t n)) atTop (𝓝 1))
    (hs : Tendsto (fun n => sin (t n)) atTop (𝓝 0))
    (x : X) (a : Bool) (y : Y) (b : Bool) :
    Tendsto (fun n => comparison base (gate x a) (kernel C (y,b)) (t n)) atTop
        (𝓝 (table C x a y b)) ∧
    Tendsto (fun n => comparison (gate x a) base (kernel C (y,b)) (t n)) atTop
        (𝓝 (table C x a y b)) := by
  constructor
  · simpa only [gate,base_marker_rate,code_at_zero,kernel_code] using
      comparison_limit base (gate x a) (kernel C (y,b)) hn hc hs
  · simpa only [gate,marker_base_rate,code_at_zero,kernel_code] using
      comparison_limit (gate x a) base (kernel C (y,b)) hn hc hs

theorem consistency {t : ℕ → ℝ} (hn : ∀ n, sin (t n) ≠ 0)
    (hc : Tendsto (fun n => cos (t n)) atTop (𝓝 1))
    (hs : Tendsto (fun n => sin (t n)) atTop (𝓝 0))
    (x : X) (a a' : Bool) (ha : a ≠ a') (d : Y × Bool) :
    Tendsto (fun n => comparison (gate x a) (gate x a') (kernel C d) (t n))
      atTop (𝓝 (1/2)) := by
  have h : (Equiv.addLeft (code (x,a))).symm 0 ≠ (Equiv.addLeft (code (x,a'))).symm 0 := by
    rw [code_at_zero, code_at_zero]
    exact fun he => ha (congrArg Prod.snd (code_injective he))
  simpa only [gate,marker_marker_rate _ _ _ h] using
    comparison_limit (gate x a) (gate x a') (kernel C d) hn hc hs

/-- The classical signs and strength used for the fixed readout. -/
def fullValue (x : X) (y : Y) (b : Bool) :=
  click (kernel C (y,b)) (atLabel 0 (√2 / 2)) (atLabel (code (x,true)) (√2 / 2))

theorem full_value (x : X) (y : Y) (b : Bool) :
    fullValue C x y b = table C x true y b := by
  have h : (√2 / 2)^2 = 1/2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h' : (√2 / 2)^4 = 1/4 := by rw [show 4 = 2*2 by decide, pow_mul, h]; norm_num
  rw [fullValue, click_atLabel, h', h, ← kernel_code]
  ring

section Exchange
variable {I : Type} [DecidableEq I] [Fintype I]

/-- A reversible exchange between the blank and a chosen odd coordinate. -/
private def exchangeMap (m : I) : State I →ₗ[ℝ] State I where
  toFun z := ((z.2.2 m,z.1.2),z.2.1, Function.update z.2.2 m z.1.1)
  map_add' := by
    intros
    ext <;> simp [Function.update_apply]
    split <;> simp
  map_smul' := by intros; ext <;> simp [Function.update_apply]

omit [Fintype I] in
private theorem exchange_twice (m : I) : Function.Involutive (exchangeMap m) := by
  intro z
  simp [exchangeMap]

private theorem exchange_norm (m : I) (z : State I) : normSq (exchangeMap m z) = normSq z := by
  have he (x : I → ℝ) : energy x = x m ^ 2 + ∑ i ∈ Finset.univ.erase m, x i ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun i => x i ^ 2) (Finset.mem_univ m)).symm
  have hu : ∑ i ∈ Finset.univ.erase m, (Function.update z.2.2 m z.1.1 i)^2 =
      ∑ i ∈ Finset.univ.erase m, z.2.2 i ^ 2 := by
    exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  simp only [normSq, exchangeMap, LinearMap.coe_mk, AddHom.coe_mk, he,
    Function.update_self, hu]
  ring

private def exch (m : I) : Move I where
  toFun := exchangeMap m
  invFun := exchangeMap m
  left_inv := exchange_twice m
  right_inv := exchange_twice m
  map_add' := map_add _
  map_smul' := map_smul _

variable [Zero I]

/-- Apply the ordinary all-plane π/4 pulse to the blank, then exchange
the remaining blank amplitude with the designated odd label. -/
def detector (m : I) : History I :=
  ⟨exch m * (turn (π/4) : Move I), by
    intro z
    rw [LinearEquiv.mul_apply]
    change normSq (exchangeMap m (turn (π/4) z)) = _
    rw [exchange_norm, turn_norm]⟩

theorem detector_endpoint (m : I) :
    (detector m).val blank = ((0,0),atLabel 0 (√2 / 2),atLabel m (√2 / 2)) := by
  change exchangeMap m (turn (π/4) blank) = _
  rw [turn_blank, Real.sin_pi_div_four, Real.cos_pi_div_four]
  ext <;> simp [exchangeMap, Function.update_apply, atLabel]

end Exchange

theorem original_table (x : X) (a : Bool) (y : Y) (b : Bool) :
    let q := readout (kernel C (y,b)) ((detector (code (x,true))).val blank)
    (if a then q else 1/2 - q) = table C x a y b := by
  rw [detector_endpoint]
  change (if a then fullValue C x y b else 1/2 - fullValue C x y b) = _
  rw [full_value]
  cases a
  · exact sub_eq_of_eq_add ((fair C x y b).1.symm.trans (add_comm _ _))
  · rfl

/-- A sequence of actual even powers of a single gate. -/
def phase (θ : ℝ) (k : ℕ → ℤ) (n : ℕ) := ((2*k n : ℤ) : ℝ) * θ

theorem pulse_is_power (F : Frame (Label X)) (θ : ℝ) (k : ℕ → ℤ) (n : ℕ) :
    pulse F (phase θ k n) =
      F.val.val * ((turn θ : Move (Label X))^(2*k n)) * F.val.val⁻¹ := by
  rw [turn_zpow]
  rfl

/-- The calibrations and insertion rank hold on the very same histories.
Both orders of the marker comparison are included. For the consistency
check each ordered pair of distinct markers contributes 1/2 per remote
sign, hence one after summing over the signs. -/
structure Certified (θ : ℝ) (k : ℕ → ℤ) : Prop where
  powers : ∀ n, 0 < k n
  rank : ∀ _ : Y, Module.finrank ℝ (patterns (profiles (kernel C) θ)) = 5
  allowed : ∀ (y : Y) (w : History (Label X)),
    let q := fun b => readout (kernel C (y,b)) (w.val blank)
    (∀ b, 0 ≤ q b ∧ q b ≤ 1/2) ∧ q true + q false = total (w.val blank).2.1 (w.val blank).2.2
  original : ∀ x a y b,
    let q := readout (kernel C (y,b)) ((detector (code (x,true))).val blank)
    (if (a : Bool) then q else 1/2 - q) = table C x a y b
  cos_limit : Tendsto (fun n => cos (phase θ k n)) atTop (𝓝 1)
  sin_limit : Tendsto (fun n => sin (phase θ k n)) atTop (𝓝 0)
  positive : ∀ n, 0 < sin (phase θ k n)^4
  dark : Tendsto (fun n => sin (phase θ k n)^4) atTop (𝓝 0)
  comparison_forward : ∀ x a y b,
    Tendsto (fun n => comparison base (gate x a) (kernel C (y,b)) (phase θ k n))
      atTop (𝓝 (table C x a y b))
  comparison_reverse : ∀ x a y b,
    Tendsto (fun n => comparison (gate x a) base (kernel C (y,b)) (phase θ k n))
      atTop (𝓝 (table C x a y b))
  consistency_limit : ∀ x a a', a ≠ a' → ∀ d,
    Tendsto (fun n => comparison (gate x a) (gate x a') (kernel C d) (phase θ k n))
      atTop (𝓝 (1/2))

theorem certify (hC : ∀ x y, |C x y| ≤ 1) {θ : ℝ} (hθ : Aperiodic θ) :
    ∃ k, Certified C θ k := by
  obtain ⟨k,hk,hp,hc,hs⟩ := hθ.returns
  have hn : ∀ n, sin (phase θ k n) ≠ 0 := by
    intro n
    exact hθ _ (ne_of_gt (mul_pos (by decide) (hk n)))
  refine ⟨k,hk,fun y => rank_five C y hθ,all_histories C hC,original_table C,hc,hs,hp,?_,
    fun x a y b => (weak_readout C hn hc hs x a y b).1,
    fun x a y b => (weak_readout C hn hc hs x a y b).2,consistency C hn hc hs⟩
  simpa [phase] using hs.pow 4

/-- One explicit angle works uniformly in the number of settings and the
chosen entries of the fair correlation table. -/
theorem five_patterns (hC : ∀ x y, |C x y| ≤ 1) :
    ∃ k, Certified C (√2 * π) k := certify C hC sqrt_two_step

def PR (x y : Bool) : ℝ := if x && y then -1 else 1

theorem perfect_box : (∃ k, Certified PR (√2 * π) k) ∧
    PR false false + PR false true + PR true false - PR true true = 4 := by
  constructor
  · exact five_patterns PR (by intro x y; cases x <;> cases y <;> norm_num [PR])
  · norm_num [PR]

/-- Marker translations are commuting involutions on the entire state
space, including states away from the comparison rays. -/
theorem gate_sq (x : X) (a : Bool) : (gate x a).val.val * (gate x a).val.val = 1 := by
  apply LinearEquiv.ext
  intro z
  change (z.1,(fun i => z.2.1 (code (x,a) + (code (x,a) + i))),
    (fun i => z.2.2 (code (x,a) + (code (x,a) + i)))) = z
  simp only [← add_assoc, double, zero_add]

theorem gate_commute (x v : X) (a b : Bool) :
    Commute (gate x a).val.val (gate v b).val.val := by
  change (gate x a).val.val * (gate v b).val.val = (gate v b).val.val * (gate x a).val.val
  apply LinearEquiv.ext
  intro z
  let f (p q : Label X) : State (Label X) :=
    (z.1,fun i => z.2.1 (p + (q+i)),fun i => z.2.2 (p + (q+i)))
  change f (code (v,b)) (code (x,a)) = f (code (x,a)) (code (v,b))
  simp only [f, ← add_assoc, add_comm (code (v,b)) (code (x,a))]

end Distinctions.Probe.Fair
