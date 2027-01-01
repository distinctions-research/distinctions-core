module

public import LegacyMode

@[expose] public section

/-!
# A limit using the opening alone

Assume a uniform exit hazard s. Normalize A by s, so H = Θ A/s is
the signed entrance density, a contraction. B is the difference
of eventual exit effects. With P = 2C-1 nonnegative,

    P ≤ ‖B‖² + E/s = ⟨B, ΘH⟩ ≤ x+y

where x,y are the absolute even and odd contributions to this inner
product. Put V = ‖B_even‖² and L = 2E/s. Then 2V+L ≤ 1−P and
x² ≤ V. Apply LegacyMode.congestion to the paths preparing H alone.
This gives y² ≤ (sK)L, even when the subsequent pending state evolves.
The lemmas below clear the denominators on scale M with sK = a/b.
They assume the response and the two overlap bounds. In particular
the opening paths must use edges charged by the pending energy.
-/

namespace LegacyOpening

theorem slack (M P T V L : Int) (parity : T = P+2*V) (energy : L ≤ M-T) :
    2*V+L ≤ M-P := by omega

theorem weighted_square (a b M x y V L : Int) :
    a*(b+2*a)*M*(2*V+L)-2*a*b*((x+y)*(x+y)) =
      (b+2*a)*(2*a*(M*V-x*x)+(a*M*L-b*(y*y))) +
      (2*a*x-b*y)*(2*a*x-b*y) := by
  renewal_poly

theorem opening_bound {M P V L x y a b : Int}
    (mass : 0 < M) (paid : 0 < a) (base : 0 < b) (score : 0 ≤ P)
    (signal : P ≤ x+y) (room : 2*V+L ≤ M-P)
    (even : x*x ≤ M*V) (odd : b*(y*y) ≤ a*M*L) :
    (2*b)*Seed.sq P ≤ (b+2*a)*M*(M-P) := by
  have r := Int.mul_nonneg (show 0 ≤ 2*a by omega)
    (show 0 ≤ M*V-x*x by omega)
  have c := Int.mul_nonneg (show 0 ≤ b+2*a by omega)
    (show 0 ≤ 2*a*(M*V-x*x)+(a*M*L-b*(y*y)) by omega)
  have d := Seed.sq_nn (2*a*x-b*y)
  unfold Seed.sq at d ⊢
  have z := weighted_square a b M x y V L
  have g := Int.mul_le_mul_of_nonneg_left room
    (Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ b+2*a by omega))
      (show 0 ≤ M by omega))
  have l := Int.mul_le_mul_of_nonneg_left (Int.mul_self_le_mul_self score signal)
    (Int.mul_nonneg (show 0 ≤ 2*a by omega) (show 0 ≤ b by omega))
  apply Int.le_of_mul_le_mul_left _ paid
  rw [show a*(2*b*(P*P)) = 2*a*b*(P*P) by ac_rfl,
    show a*((b+2*a)*M*(M-P)) = a*(b+2*a)*M*(M-P) by ac_rfl]
  omega

theorem opening_length {M P V L x y a b k : Int}
    (mass : 0 < M) (paid : 0 < a) (base : 0 < b) (score : 0 ≤ P)
    (signal : P ≤ x+y) (room : 2*V+L ≤ M-P)
    (even : x*x ≤ M*V) (odd : b*(y*y) ≤ a*M*L)
    (ok : 999691056*M ≤ 1000000000*P)
    (nonneg : 0 ≤ k) (balanced : a ≤ k*k*b) : 57 ≤ k := by
  have h := opening_bound mass paid base score signal room even odd
  have f := LegacyMode.target mass (by omega : 0 ≤ b+2*a) (by omega : 0 < 2*b) h ok
  by_cases d : k ≤ 56
  · have w := Int.mul_le_mul_of_nonneg_right (Int.mul_self_le_mul_self nonneg d)
      (Int.le_of_lt base)
    omega
  omega

end LegacyOpening
