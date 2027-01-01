module

public import Distinctions.Observer.ReturnBlock
public import Distinctions.Observer.ReturnSeed

@[expose] public section

/-!
# Meeting both endpoint prices with the same bank

Use coordinates (four-letter parity, initial cell). The final cell is
the xor of these coordinates. Each reference makes the parity fair
and independent of the cell at its own end. The preparation may
correlate them. The three seed letters play no role in the cost.
-/

noncomputable section
namespace Distinctions.Observer.ReturnArrow
open Real Finset ReturnPath

abbrev Pair := Bool × Bool

def turn : Pair ≃ Pair where
  toFun x := (x.1,x.2 ^^ x.1)
  invFun x := (x.1,x.2 ^^ x.1)
  left_inv x := by simp
  right_inv x := by simp

def law (u e : ℝ) (x : Pair) := cell u e x.1 x.2
def reference (u e : ℝ) (x : Pair) := row u e x.2 / 2

theorem law_mass (u e : ℝ) : ∑ x, law u e x = 1 := by
  simp [Fintype.sum_prod_type,Fintype.sum_bool,law,cell]
  ring

theorem fair_marginal (u e : ℝ) (d : Bool) : ∑ m, law u e (d,m) = 1/2 := by
  cases d <;> simp [law,cell,Fintype.sum_bool]

theorem reference_mass (u e : ℝ) : ∑ x, reference u e x = 1 := by
  simp [Fintype.sum_prod_type,Fintype.sum_bool,reference,row,cell]
  ring

theorem reference_pos {u e : ℝ} (lo : 0 < u+e) (hi : u+e < 1) (x : Pair) :
    0 < reference u e x := by
  unfold reference row
  cases x.2 <;> simp only [cell] <;> linarith

theorem reverse_law (u e : ℝ) (x : Pair) : law u e (turn x) = law (1/2-u) e x := by
  rcases x with ⟨d,m⟩
  cases d <;> cases m <;> simp [law,turn,cell]

variable {u e : ℝ}

theorem one_cell (hu : u ∈ Set.Icc (0:ℝ) (1/2)) (he : e ∈ Set.Icc (0:ℝ) (1/2))
    (lo : 0 < u+e) (hi : u+e < 1) : cost (law u e) (reference u e) = price u e := by
  have ratio (d m : Bool) : law u e (d,m) / reference u e (d,m) = code u e d m := by
    have pos : 0 < row u e m / 2 := reference_pos lo hi (d,m)
    rw [code,if_neg (show row u e m ≠ 0 by linarith)]
    simp only [law,reference,div_div_eq_mul_div,mul_comm]
  unfold cost
  rw [Fintype.sum_prod_type]
  simp_rw [ratio]
  change table u e (fun d m => log (code u e d m)) / log 2 = _
  rw [price_identity hu he, mul_div_cancel_right₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne']

/-- Only exclude degenerate marginals so relative entropy can use a
strictly positive reference. Exact service with e = 0 is included. -/
theorem both (K : ℕ) (hu : 0 < u) (hh : u < 1/2) (he : e ∈ Set.Icc (0:ℝ) (1/2)) :
    let p := block (I := Fin K) (law u e)
    cost p (block (reference u e)) = K * price u e ∧
    cost p (block (fun x => reference (1/2-u) e (turn x))) = K * price (1/2-u) e := by
  have ll : 0 < u+e := by linarith [he.1]
  have lh : u+e < 1 := by linarith [he.2]
  have rl : 0 < 1/2-u+e := by linarith [he.1]
  have rh : 1/2-u+e < 1 := by linarith [he.2]
  have rev : cost (law u e) (fun x => reference (1/2-u) e (turn x)) = price (1/2-u) e := by
    rw [← one_cell (show 1/2-u ∈ Set.Icc (0:ℝ) (1/2) from ⟨by linarith,by linarith⟩)
      he rl rh]
    unfold cost
    rw [← turn.sum_comp (fun x => law u e x * log (law u e x / reference (1/2-u) e (turn x)))]
    simp only [reverse_law, show ∀ x, turn (turn x) = x from turn.left_inv]
  dsimp only
  rw [block_cost _ _ (law_mass u e) (fun x => (reference_pos ll lh x).ne'),
      block_cost _ _ (law_mass u e) (fun x => (reference_pos rl rh (turn x)).ne'),
      Fintype.card_fin, one_cell ⟨hu.le,hh.le⟩ he ll lh, rev]
  exact ⟨rfl,rfl⟩

theorem tie (K : ℕ) :
    let p := block (I := Fin K) (law (1/4) 0)
    let q := reference (1/4) 0
    cost p (block q) = K * price (1/4) 0 ∧
    cost p (block (fun x => q (turn x))) = K * price (1/4) 0 := by
  simpa only [show (1:ℝ)/2-1/4=1/4 by norm_num] using
    both (u := 1/4) (e := 0) K (by norm_num) (by norm_num) ⟨le_rfl,by norm_num⟩

/-- No positive-weight history at zero error can fail an event test. -/
theorem supported {K : ℕ} (x : Word K) (a : Fin K → Bool)
    (pos : block (law u 0) (fun i => (challenge i x,a i)) ≠ 0) (i : Fin K) :
    bank x a i = past i x ∨ bank x a i = future i x := by
  apply valid_bank x a _ i
  intro j hj
  cases h : a j with
  | false => rfl
  | true =>
    exfalso
    apply pos
    apply prod_eq_zero (mem_univ j)
    simp [law,hj,h,cell]

end Distinctions.Observer.ReturnArrow
