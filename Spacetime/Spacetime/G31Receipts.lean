module

public import Spacetime.Triangles
public import Mathlib.Analysis.Real.Sqrt

/-! G31 Rigidity §§4,6. Conditional algebra after the rank and shell reductions. -/
@[expose] public section
noncomputable section
namespace G31

theorem parity_test (a k c s : ℝ) (hc : 1 < c) (hs : s ≠ 0)
    (pos : a*(c-1/c)-6*k*s^3 = 0) (neg : a*(c-1/c)-6*k*(-s)^3 = 0) :
    a = 0 ∧ k = 0 := by
  have d : 0 < c-1/c := by
    have : 1/c < 1 := (div_lt_iff₀ (by linarith : 0 < c)).mpr (by linarith)
    linarith
  have e : a*(c-1/c) = 0 := by linarith
  have f : k*s^3 = 0 := by linarith
  exact ⟨(mul_eq_zero.mp e).resolve_right d.ne', (mul_eq_zero.mp f).resolve_right (pow_ne_zero _ hs)⟩

def release (M δ : ℝ) := δ-δ^2/(2*M)
def receipt (N η : ℝ) := η+η^2/(2*N)
def decode (M N u v : ℝ) :=
  M*(1-Real.sqrt (1-2/M*Real.sqrt (receipt N u * receipt N v)))

theorem recover_product (M N δ u v : ℝ) (hm : 0 < M) (hd : 0 ≤ δ) (small : δ ≤ M)
    (prod : receipt N u * receipt N v = (release M δ)^2) : decode M N u v = δ := by
  have h : 0 ≤ release M δ := by
    unfold release
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith
  unfold decode
  rw [prod, Real.sqrt_sq h]
  have eq : 1-2/M*release M δ = ((M-δ)/M)^2 := by unfold release; field_simp; ring
  rw [eq, Real.sqrt_sq (div_nonneg (sub_nonneg.mpr small) hm.le)]
  field_simp
  ring

theorem recover (M N δ u v r : ℝ) (hm : 0 < M) (hd : 0 ≤ δ) (small : δ ≤ M)
    (hr : 0 < r) (plus : receipt N u = release M δ*r)
    (minus : receipt N v = release M δ/r) : decode M N u v = δ := by
  apply recover_product M N δ u v hm hd small
  rw [plus,minus]
  field_simp

theorem branch_ambiguity (M δ : ℝ) (hm : 0 < M) :
    release M (2*M-δ) = release M δ := by unfold release; field_simp; ring
/-- Two senders have the same incoming energy and momentum, as do the
two receivers. The six mass shells encode conservation with a linear
signal of momentum ±k and energy k. No unknown momentum is read. -/
theorem from_shells (M N δ u v E p B q k l : ℝ)
    (hm : 0 < M) (hn : 0 < N) (hd : 0 ≤ δ) (small : δ ≤ M)
    (sender : E^2-p^2=M^2) (receiver : B^2-q^2=N^2)
    (ep : (E-k)^2-(p-k)^2=(M-δ)^2) (em : (E-l)^2-(p+l)^2=(M-δ)^2)
    (ap : (B+k)^2-(q+k)^2=(N+u)^2) (am : (B+l)^2-(q-l)^2=(N+v)^2) :
    decode M N u v = δ := by
  have a : k*(E-p) = M*release M δ := by
    unfold release
    field_simp
    nlinarith
  have b : l*(E+p) = M*release M δ := by
    unfold release
    field_simp
    nlinarith
  have c : k*(B-q) = N*receipt N u := by
    unfold receipt
    field_simp
    nlinarith
  have d : l*(B+q) = N*receipt N v := by
    unfold receipt
    field_simp
    nlinarith
  have kl : k*l = (release M δ)^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hm.ne')
    calc
      _ = k*(E-p)*(l*(E+p)) := by rw [← sender]; ring
      _ = _ := by rw [a,b]; ring
  have prod : receipt N u * receipt N v = (release M δ)^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hn.ne')
    calc
      _ = (N*receipt N u)*(N*receipt N v) := by ring
      _ = k*l*(B^2-q^2) := by rw [← c,← d]; ring
      _ = _ := by rw [kl,receiver]
  exact recover_product M N δ u v hm hd small prod
end G31
