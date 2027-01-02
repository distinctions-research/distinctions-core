module

public import Spacetime.Triangles

/-! G32 Depth. Index zero is the absorbing lower boundary. The hit
probabilities must obey the finite fair-step law up to the two boundaries.
The memory bound is for a classical exact decoder. -/
@[expose] public section
namespace G32

theorem affine (u : ℕ → ℝ) (N : ℕ) (base : u 0 = 0)
    (step : ∀ i, i+2 ≤ N → 2*u (i+1) = u i + u (i+2)) :
    ∀ j ≤ N, u j = j * u 1 := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero => simp [base]
  | one => simp
  | more j ih ik =>
    intro h
    have a := ih (by omega)
    have b := ik (by omega)
    push_cast at b ⊢
    linarith [step j h]

theorem hit (u : ℕ → ℝ) (b : ℕ) (base : u 0 = 0) (top : u (2*b+3) = 1)
    (step : ∀ i, i+2 ≤ 2*b+3 → 2*u (i+1) = u i + u (i+2)) :
    u 1 = 1/(2*(b:ℝ)+3) := by
  have h := affine u _ base step _ (le_refl (2*b+3))
  rw [top] at h
  push_cast at h
  exact (eq_div_iff (by positivity)).mpr (by linarith)

/-- A query selected after encoding must be answerable for every index.
The old job must also be retrievable from the same state. -/
theorem needed {Job State : Type} [Fintype Job] [Fintype State]
    (m : ℕ) (put : Job → (Fin m → Bool) → State)
    (get : State → Job) (ask : State → Fin m → Bool)
    (old : ∀ j x, get (put j x) = j) (all : ∀ j x i, ask (put j x) i = x i) :
    Fintype.card Job * 2^m ≤ Fintype.card State := by
  let enc : Job × (Fin m → Bool) → State := fun p => put p.1 p.2
  have inj : Function.Injective enc := by
    rintro ⟨j,x⟩ ⟨k,y⟩ e
    change put j x = put k y at e
    exact Prod.ext (by rw [← old j x, e, old]) (funext fun i => by change x i = y i; rw [← all j x i,e,all])
  simpa using Fintype.card_le_of_injective enc inj

theorem one_more (d b : ℕ) (hd : 0 < d) : d*2^b < d*2^(b+1) := by
  rw [pow_succ, ← mul_assoc]
  have : 0 < d*2^b := by positivity
  omega
end G32
