module

public import Distinctions.Observer.SustainFlow

@[expose] public section

noncomputable section
namespace Distinctions.Observer.Recruit
open Law

/-- Conditional expectation of an observable of (change in count, change in reserve).
This keeps the correlations between payment and training. -/
def Law.avg (w : Law) (g : ℤ → ℤ → ℝ) :=
  w.fu * g 1 2 + w.fd * g (-1) 2 + w.fs * g 0 2 +
  w.bu * g 1 (-4) + w.bd * g (-1) (-4) + w.bs * g 0 (-4) + w.idle * g 0 (-1)

variable {w : Law}

theorem Law.mono (hw : w.valid) {f g : ℤ → ℤ → ℝ}
    (h : ∀ i j : ℤ, -1 ≤ i → i ≤ 1 → -4 ≤ j → f i j ≤ g i j) :
    w.avg f ≤ w.avg g := by
  obtain ⟨_,_,_,_,_,_,_⟩ := hw
  unfold avg
  gcongr <;> apply h <;> decide

theorem Law.linear (w : Law) (f g : ℤ → ℤ → ℝ) (c : ℝ) :
    w.avg (fun i j => f i j + g i j + c) = w.avg f + w.avg g + c := by
  unfold avg idle sale buy
  ring

theorem Law.affine (w : Law) (f : ℤ → ℤ → ℝ) (a c : ℝ) :
    w.avg (fun i j => a * f i j + c) = a * w.avg f + c := by
  unfold avg idle sale buy
  ring

theorem Law.flat (w : Law) (c : ℝ) : w.avg (fun _ _ => c) = c := by
  unfold avg idle sale buy
  ring

theorem Law.count (w : Law) (g : ℤ → ℝ) :
    w.avg (fun i _ => g i) = w.up * g 1 + w.down * g (-1) + (1-w.up-w.down) * g 0 := by
  unfold avg idle sale buy up down
  ring

theorem Law.money (w : Law) (g : ℤ → ℝ) :
    w.avg (fun _ j => g j) = w.sale * g 2 + w.buy * g (-4) + (1-w.sale-w.buy) * g (-1) := by
  unfold avg idle sale buy
  ring

theorem counts_nonneg {k l : ℤ} (hk : 0 ≤ k) (hl : 0 ≤ l) (h : 2 < k+l) :
    0 ≤ mixed k l ∧ 0 ≤ same k l := by
  have ht : 0 < total ((k:ℝ)+l) := by
    have t : (2:ℝ) < k+l := by exact_mod_cast h
    unfold total
    have a : (0:ℝ) < k+l-2 := by linarith
    have b : (0:ℝ) < k+l-1 := by linarith
    have c : (0:ℝ) < k+l := by linarith
    positivity
  unfold mixed same
  by_cases h0 : k = 0
  · simp [h0]
  by_cases h1 : k = 1
  · simp [h1]
  have h2 : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have a : (0:ℝ) ≤ k-2 := by linarith
  have b : (0:ℝ) ≤ k-1 := by linarith
  constructor <;> positivity

theorem stochastic {k l : ℤ} (hk : 0 ≤ k) (hl : 0 ≤ l) (h : 2 < k+l)
    {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) : (law e k l).valid := by
  obtain ⟨m,s⟩ := counts_nonneg hk hl h
  obtain ⟨m',s'⟩ := counts_nonneg hl hk (by omega)
  have t : (2:ℝ) < k+l := by exact_mod_cast h
  have a : 0 ≤ 1-e := by linarith
  have A : agree k l ≤ 1 := by linarith [(triple_split t).1]
  have B : 0 ≤ (law e k l).idle := by
    rw [idle,(trade e t).1,(trade e t).2]
    nlinarith [mul_nonneg a (sub_nonneg.mpr A), mul_nonneg he (sub_nonneg.mpr A)]
  refine ⟨?_,?_,?_,?_,?_,?_,B⟩ <;> simp only [law] <;> positivity

def kernel (n k : ℤ) := law (1/64) k (32*n-k : ℤ)

theorem kernel_valid {n k : ℤ} (hn : 1 ≤ n) (hk : 0 ≤ k) (ht : k ≤ 32*n) :
    (kernel n k).valid := stochastic hk (by omega) (by omega) (by norm_num) (by norm_num)

end Distinctions.Observer.Recruit
