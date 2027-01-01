module

public import Distinctions.Observer.ReturnRoomErrors

@[expose] public section

/-!
# A decoder may act jointly and leak out of the code

Trace nonincrease bounds the sum of squared norms in each input
column. Projecting onto just the diagonal entries preserves that
inequality. No decomposition of a decoder into single-block operations
is required.
-/

noncomputable section
namespace Distinctions.Observer.ReturnRoom.Errors

variable {k : ℕ} {R : Type*} [Fintype R]

/-- Coefficients are normalized by the square root of the code dimension,
so the total budget is one. The column inequality is the restriction of
the trace bound to each basis input. -/
def Columns (a : R → Code k → Code k → ℂ) : Prop :=
  ∀ x, (∑ r, ∑ y, ‖a r y x‖^2) ≤ (1 / 4 : ℝ)^k

def diagonal (a : R → Code k → Code k → ℂ) (r : R) : Diagonal k :=
  (WithLp.equiv 2 (Code k → ℂ)).symm (fun x => a r x x)

theorem budget (a : R → Code k → Code k → ℂ) (h : Columns a) :
    ∑ r, ‖diagonal a r‖^2 ≤ 1 := by
  simp_rw [PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _x : Code k, (1 / 4 : ℝ)^k := by
      apply Finset.sum_le_sum
      intro x _
      apply le_trans _ (h x)
      apply Finset.sum_le_sum
      intro r _
      exact Finset.single_le_sum (f := fun y => ‖a r y x‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
    _ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Code, Fintype.card_fun,
        Fintype.card_fin, Letter, Fintype.card_prod, Fintype.card_bool, Nat.cast_pow,
        Nat.cast_mul, Nat.cast_ofNat]
      rw [← mul_pow]
      norm_num

theorem leak_bound (a : R → Code k → Code k → ℂ) (h : Columns a) :
    score (diagonal a) ≤ (1 / 2 : ℝ)^k := joint_bound _ (budget a h)

/-- The normalized identity decoder spends exactly the available
column budget and attains the same bound. -/
def direct (k : ℕ) (_ : Unit) (y x : Code k) : ℂ :=
  if y = x then error (k:=k) (fun _ => none) x else 0

theorem sharp (k : ℕ) :
    Columns (direct k) ∧ score (diagonal (direct k)) = (1 / 2 : ℝ)^k := by
  constructor
  · intro x
    have e : error (k:=k) (fun _ => none) x = (1/2 : ℂ)^k := by
      change (∏ i : Fin k, entry none (x i)) = _
      simp [entry]
    simp only [direct, e, Fintype.sum_unique]
    rw [Finset.sum_eq_single x]
    · simp only [if_true, norm_pow]
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    · intro y _ ne
      simp [ne]
    · simp
  · have e : diagonal (direct k) = (fun _ : Unit => error (k:=k) (fun _ => none)) := by
      funext u
      ext x
      change (if x = x then _ else _) = _
      rw [if_pos rfl]
    rw [e]
    exact (identity_attains k).2

end Distinctions.Observer.ReturnRoom.Errors

