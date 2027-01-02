module

public import Spacetime.Lift
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# The absolutely convergent exponential on the coherent path sector

The parameter z may be any complex number. Set z = -i g t for coupling g
and elapsed time t. No algorithm for sampling a phase is required.
-/
noncomputable section
namespace PathLift
open PathPulse

variable {C : Type} [DecidableEq C] {k : ℕ} {I : Type} [Fintype I]
variable {α : Type}

def term (z : ℂ) (G : (α → ℂ) → (α → ℂ)) (v : α → ℂ) (x : α) (n : ℕ) : ℂ :=
  z ^ n / (n.factorial : ℂ) * G^[n] v x

def flow (z : ℂ) (G : (α → ℂ) → (α → ℂ)) (v : α → ℂ) (x : α) : ℂ :=
  ∑' n : ℕ, term z G v x n


theorem lap_bound (v : Phase k → ℂ) : ‖lap v‖ ≤ 4 * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro t
  have h (u : Phase k) : ‖v t - v u‖ ≤ ‖v‖ + ‖v‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm v t) (norm_le_pi_norm v u))
  have hl : ‖left v t‖ ≤ ‖v‖ + ‖v‖ := by
    unfold left
    split
    · exact h _
    · rw [norm_zero]; positivity
  have hr : ‖right v t‖ ≤ ‖v‖ + ‖v‖ := by
    unfold right
    split
    · exact h _
    · rw [norm_zero]; positivity
  exact (norm_add_le _ _).trans ((add_le_add hl hr).trans (le_of_eq (by ring)))

theorem iter_bound (v : Phase k → ℂ) (n : ℕ) : ‖lap^[n] v‖ ≤ 4^n * ‖v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (lap_bound _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem converges (z : ℂ) (v : Phase k → ℂ) (t : Phase k) :
    Summable (term z lap v t) := by
  apply Summable.of_norm_bounded ((Real.summable_pow_div_factorial (‖z‖ * 4)).mul_right ‖v‖)
  intro n
  simp only [term,norm_mul,norm_div,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ ‖z‖ ^ n / n.factorial * (4 ^ n * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ t).trans (iter_bound v n)) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem evaluate_terms (z : ℂ) (a : I → ℕ → C) (ha : ∀ i, Proper (a i) k)
    (hk : 2 ≤ k) (sep : ∀ i j, (∀ s, s ≤ k → a i s = a j s) → i = j)
    (v : I → Phase k → ℂ) (i : I) (t : Phase k) :
    term z H (bank a v) (state (a i) t) = term z lap (v i) t := by
  funext n
  rw [term, joint_powers a ha, joint_evaluate a ha hk sep]
  rfl

theorem exterior_terms (z : ℂ) (a : I → ℕ → C) (ha : ∀ i, Proper (a i) k)
    (v : I → Phase k → ℂ) {x : Word C k}
    (hx : ¬∃ p : I × Phase k, state (a p.1) p.2 = x) :
    term z H (bank a v) x = fun _ => 0 := by
  funext n
  rw [term,joint_powers a ha,bank_zero _ _ hx,mul_zero]

theorem converges_physical (z : ℂ) (a : I → ℕ → C) (ha : ∀ i, Proper (a i) k)
    (hk : 2 ≤ k) (sep : ∀ i j, (∀ s, s ≤ k → a i s = a j s) → i = j)
    (v : I → Phase k → ℂ) (x : Word C k) :
    Summable (term z H (bank a v) x) := by
  by_cases h : ∃ p : I × Phase k, state (a p.1) p.2 = x
  · obtain ⟨⟨i,t⟩,rfl⟩ := h
    rw [evaluate_terms z a ha hk sep v i t]
    exact converges _ _ _
  rw [exterior_terms z a ha v h]
  exact summable_zero

theorem exact_flow (z : ℂ) (a : I → ℕ → C) (ha : ∀ i, Proper (a i) k)
    (hk : 2 ≤ k) (sep : ∀ i j, (∀ s, s ≤ k → a i s = a j s) → i = j)
    (v : I → Phase k → ℂ) :
    flow z H (bank a v) = bank a (fun i => flow z lap (v i)) := by
  funext x
  by_cases h : ∃ p : I × Phase k, state (a p.1) p.2 = x
  · obtain ⟨⟨i,t⟩,rfl⟩ := h
    rw [flow,evaluate_terms z a ha hk sep v i t,joint_evaluate a ha hk sep _ i t]
    rfl
  rw [flow,exterior_terms z a ha v h,bank_zero _ _ h,tsum_zero]


/-- With one chosen proper word there is no k ≥ 2 condition. -/
theorem single_flow (z : ℂ) {a : ℕ → C} (ha : Proper a k)
    (v : Phase k → ℂ) :
    (∀ x, Summable (term z H (embed a v) x)) ∧
    flow z H (embed a v) = embed a (flow z lap v) := by
  have part (x : Word C k) :
      Summable (term z H (embed a v) x) ∧
      flow z H (embed a v) x = embed a (flow z lap v) x := by
    by_cases hx : ∃ t : Phase k, state a t = x
    · obtain ⟨t,rfl⟩ := hx
      have h : term z H (embed a v) (state a t) = term z lap v t := by
        funext n
        rw [term,all_powers ha,evaluate ha]
        rfl
      rw [flow,h,evaluate ha]
      exact ⟨converges _ _ _,rfl⟩
    have h : term z H (embed a v) x = fun _ => 0 := by
      funext n
      rw [term,all_powers ha,away _ hx,mul_zero]
    rw [flow,h,away _ hx,tsum_zero]
    exact ⟨summable_zero,rfl⟩
  exact ⟨fun x => (part x).1, funext fun x => (part x).2⟩

#print axioms lap_bound
#print axioms iter_bound
#print axioms converges
#print axioms evaluate_terms
#print axioms exterior_terms
#print axioms converges_physical
#print axioms exact_flow
#print axioms single_flow

end PathLift
