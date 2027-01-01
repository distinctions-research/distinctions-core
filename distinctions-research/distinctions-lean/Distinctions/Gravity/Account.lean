module

public import Distinctions.Return.Challenged
public import Distinctions.Return.Charge
public import Distinctions.Capacity.Current

@[expose] public section

/-! A closed circuit is insensitive to redistributing a price between endpoints. -/
noncomputable section
namespace Distinctions.Gravity
open Matrix Distinctions Distinctions.Return
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem shift_price (T : Matrix ι ι ℝ) (c : ι → ι → ℝ)
    (u : ι → ℝ) (m : ℕ) :
    coefficient T (marked T (fun i j => c i j + u i - u j)) m =
    coefficient T (marked T c) m := by
  have he : marked T (fun i j => c i j + u i - u j) =
      marked T c + diagonal u * T - T * diagonal u := by
    ext i j
    simp only [marked,of_apply,Matrix.sub_apply,Matrix.add_apply,diagonal_mul,mul_diagonal]
    ring
  have hh : trace (diagonal u * T * T^(m-1)) =
      trace (T * diagonal u * T^(m-1)) := by
    rw [Matrix.trace_mul_cycle T (diagonal u) (T^(m-1)), ← pow_succ,
        Matrix.mul_assoc, ← pow_succ', trace_mul_comm]
  rw [he,coefficient,coefficient,sub_mul,add_mul,trace_sub,trace_add,hh,add_sub_cancel_right]

theorem price_bounds (T : Matrix ι ι ℝ) (hn : ∀ i j, 0 ≤ T i j) (m : ℕ)
    (hm : 0 < m) (hp : 0 < trace (T ^ m)) (c : ι → ι → ℝ)
    (u : ι → ℝ) {lo hi : ℝ}
    (hs : ∀ i j, 0 < T i j → c i j + u i - u j ∈ Set.Icc lo hi) :
    coefficient T (marked T c) m ∈ Set.Icc lo hi := by
  rw [← shift_price T c u m]
  exact price_range T hn m hm hp _ (fun i j h _ => hs i j h)

theorem cohomologous (T : Matrix ι ι ℝ) (hn : ∀ i j, 0 ≤ T i j)
    {m : ℕ} (hm : 0 < m) (hp : 0 < trace (T ^ m)) (c : ι → ι → ℝ)
    (u : ι → ℝ) (price : ℝ)
    (hs : ∀ i j, 0 < T i j → c i j + u i - u j = price) :
    coefficient T (marked T c) m = price := by
  have h := price_bounds T hn m hm hp c u (lo:=price) (hi:=price)
    (fun i j h => by rw [hs i j h]; exact ⟨le_rfl,le_rfl⟩)
  exact le_antisymm h.2 h.1

theorem closed_response {κ : Type} [Fintype κ] [DecidableEq κ]
    {D : FiniteMatrixQuantum.Op κ → ℝ} {d : ℂ → ℝ} (meter : Meter D d) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ W : FiniteMatrixQuantum.Op κ, Wᴴ * W = 1 →
      ∀ (T : ℝ → Matrix ι ι ℝ) (c : ι → ι → ℝ) (u : ι → ℝ) (price : ℝ),
      (∀ i j, 0 ≤ T 0 i j) →
      (∀ i j, 0 < T 0 i j → c i j + u i - u j = price) →
      (∀ i j, HasDerivAt (fun t => T t i j) (-D W * marked (T 0) c i j) 0) →
      ∀ m : ℕ, 0 < m → 0 < trace (T 0 ^ m) →
      HasDerivAt (fun t => -Real.log (survival T m t))
        ((m:ℝ) * price * (a * damage W)) 0 := by
  obtain ⟨a,ha,h⟩ := meter.response (κ:=ι)
  refine ⟨a,ha,fun W hW T c u price hn hs hd m hm hp => ?_⟩
  have k := (h W hW T (marked (T 0) c) hd m hp).2
  rwa [cohomologous (T 0) hn hm hp c u price hs] at k

omit [DecidableEq ι] in
theorem no_net_source (T : ι → ι → ℝ) (p g : ι → ℝ) {a : ℝ}
    (ha : a ≠ 0) (he : ∀ i, Capacity.generator T p i = a * g i) :
    ∑ i, g i = 0 := by
  have hh := Capacity.generator_total T p
  simp_rw [he, ← Finset.mul_sum] at hh
  exact (mul_eq_zero.mp hh).resolve_left ha

end Distinctions.Gravity
