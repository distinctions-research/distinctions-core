module

public import Std

@[expose] public section

/-!
# A lower bound on failure in a finite preparation test

All counts use one finite sample space of size N. The two endpoint events
for each sign must factor across the endpoints, but the two signs may
overlap at one endpoint. The input on mixed lifts and blank overlaps is
a count bound. We do not infer it from a microscopic law here.
-/
namespace Distinctions.Observer.RallyFormation

/-- At a site the two signs have equal counts by reflection. Their union
fits in N and their overlap occupies at most one sample in 64. -/
structure End (N : Nat) where
  hits : Bool → Nat
  both : Nat
  reflect : hits false = hits true
  union : hits false + hits true ≤ N + both
  overlap : 64*both ≤ N

theorem single {N : Nat} (e : End N) (s : Bool) : 128*e.hits s ≤ 65*N := by
  have := e.reflect
  have := e.union
  have := e.overlap
  cases s <;> omega

/-- The two endpoints have disjoint input cones. Only like signs can
account for a pass outside the exceptional samples. -/
structure Test (N : Nat) where
  left : End N
  right : End N
  joint : Bool → Nat
  factor : ∀ s, joint s * N = left.hits s * right.hits s
  passed : Nat
  exception : Nat
  cover : passed ≤ joint false + joint true + exception

theorem pair {N : Nat} (e : Test N) (h : 0 < N) (s : Bool) :
    16384*e.joint s ≤ 4225*N := by
  have a := Nat.mul_le_mul (single e.left s) (single e.right s)
  rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm 65, ← e.factor] at a
  rw [← Nat.mul_assoc, ← Nat.mul_assoc 4225] at a
  exact Nat.le_of_mul_le_mul_right a h

/-- Writing n = k + 10, the envelope covers 2r + 17 centers as soon as
r + 2 ≤ 2^k. The blank-overlap term is weakened to one more unit per center. -/
theorem envelope (k : Nat) (hk : 1 ≤ k) :
    640*((2*2^k+13)*(26*(k+10)+73)) ≤ 4^(k+10) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k; decide
    have grow := Nat.mul_le_mul
      (show 2*2^(k+1)+13 ≤ 2*(2*2^k+13) by rw [Nat.pow_succ]; omega)
      (show 26*(k+1+10)+73 ≤ 2*(26*(k+10)+73) by omega)
    rw [Nat.mul_mul_mul_comm 2 _ 2, show k+1+10 = k+10+1 by omega] at grow
    rw [show k+1+10 = k+10+1 by omega, Nat.pow_succ 4]
    have := ih (by omega)
    omega

theorem allowance {r k N bad : Nat} (width : r+2 ≤ 2^k)
    (cost : bad * 4^(k+10) ≤ (2*r+17)*(26*(k+10)+73)*N) :
    640*bad ≤ N := by
  have hk : 1 ≤ k := by
    by_cases h : k = 0
    · subst k; simp at width
    · omega
  have a := Nat.mul_le_mul_right (26*(k+10)+73)
    (show 2*r+17 ≤ 2*2^k+13 by omega)
  have b := Nat.le_trans (Nat.mul_le_mul_left 640 a) (envelope k hk)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4^(k+10) from Nat.pow_pos (by decide))
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ cost) (by
    rw [← Nat.mul_assoc, Nat.mul_comm N]
    exact Nat.mul_le_mul_right _ b)

/-- The event being counted is failure somewhere in the box. -/
theorem formation {r k N : Nat} (e : Test N) (h : 0 < N) (width : r+2 ≤ 2^k)
    (cost : e.exception * 4^(k+10) ≤ (2*r+17)*(26*(k+10)+73)*N) :
    48*N < 100*(N-e.passed) := by
  have := pair e h true
  have := pair e h false
  have := allowance width cost
  have := e.cover
  omega

end Distinctions.Observer.RallyFormation
