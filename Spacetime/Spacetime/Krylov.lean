module

public import Spacetime.Retry
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic

/-!
# Checking a joint commutant by two small determinants

For a diagonal label use the columns v, Tv, ... and choose a square
minor of the positive powers restricted to pairs of differently labelled
coordinates. Here T can be a linear combination of the Hamiltonian and
the label. Nonzero determinants modulo any modulus certify a scalar
complex joint commutant. This proves the implication used in the
five-worker calculation. It does not evaluate the large minors.
-/

@[expose] public section
noncomputable section
namespace Retry.Krylov
open Matrix
variable {n : ℕ} {R : Type} [CommRing R]

abbrev Index (n : ℕ) := Fin (n+1)
abbrev Square (n : ℕ) (R : Type) := Matrix (Index n) (Index n) R

def orbit (T : Square n R) (v : Index n → R) : Square n R :=
  of fun i j => ((T ^ j.val) *ᵥ v) i

def cross (T : Square n R) (l r : Fin n → Index n) : Matrix (Fin n) (Fin n) R :=
  of fun i j => (T ^ (j.val+1)) (l i) (r i)

def poly (T : Square n ℂ) (x : Index n → ℂ) : Square n ℂ :=
  ∑ i, x i • T ^ i.val

theorem at_seed (T : Square n ℂ) (x v : Index n → ℂ) :
    poly T x *ᵥ v = orbit T v *ᵥ x := by
  unfold poly
  rw [Matrix.sum_mulVec]
  funext i
  rw [Finset.sum_apply, Matrix.mulVec_apply, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

theorem poly_commute (T : Square n ℂ) (x : Index n → ℂ) :
    Commute (poly T x) T := by
  change (∑ i, x i • T ^ i.val) * T = T * (∑ i, x i • T ^ i.val)
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mul, Matrix.mul_smul, ← pow_succ, ← pow_succ']

theorem determined {A B T : Square n ℂ} {v : Index n → ℂ}
    (hK : (orbit T v).det ≠ 0) (ha : Commute A T) (hb : Commute B T)
    (h : A *ᵥ v = B *ᵥ v) : A = B := by
  have aux : A * orbit T v = B * orbit T v := by
    ext i j
    change (A *ᵥ (T ^ j.val) *ᵥ v) i = (B *ᵥ (T ^ j.val) *ᵥ v) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (ha.pow_right j.val).eq,
      (hb.pow_right j.val).eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h]
  have e := congrArg (fun M => M * (orbit T v)⁻¹) aux
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hK),
    Matrix.mul_one] using e

theorem cyclic {A T : Square n ℂ} {v : Index n → ℂ} (hK : (orbit T v).det ≠ 0)
    (ha : Commute A T) : ∃ x, A = poly T x := by
  let x := (orbit T v)⁻¹ *ᵥ A *ᵥ v
  refine ⟨x, determined hK ha (poly_commute T x) ?_⟩
  rw [at_seed]
  unfold x
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hK),
    Matrix.one_mulVec]

theorem zero_cross {A : Square n ℂ} {p : Index n → ℂ} (hp : Commute A (diagonal p))
    {i j : Index n} (h : p i ≠ p j) : A i j = 0 := by
  have e := congrFun (congrFun hp.eq i) j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at e
  by_contra ha
  exact h (mul_right_cancel₀ ha e.symm)

theorem scalar_of_minor {T : Square n ℂ} {x : Index n → ℂ}
    {l r : Fin n → Index n} (hW : (cross T l r).det ≠ 0)
    (diff : ∀ i, l i ≠ r i) (vanish : ∀ i, poly T x (l i) (r i) = 0) :
    poly T x = x 0 • (1 : Square n ℂ) := by
  have off : cross T l r *ᵥ (fun j => x j.succ) = 0 := by
    funext i
    have e := vanish i
    rw [poly, Matrix.sum_apply, Fin.sum_univ_succ] at e
    simp only [Fin.val_zero, pow_zero, Matrix.smul_apply, Matrix.one_apply_ne (diff i),
      mul_zero, zero_add, smul_eq_mul, Fin.val_succ] at e
    rw [Matrix.mulVec_apply, dotProduct]
    refine Eq.trans ?_ e
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  have t := congrArg (fun y => (cross T l r)⁻¹ *ᵥ y) off
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hW),
    Matrix.one_mulVec, Matrix.mulVec_zero] at t
  have null (j : Fin n) : x j.succ = 0 := congrFun t j
  rw [poly, Fin.sum_univ_succ]
  simp [null]

theorem certifies {T H : Square n ℂ} {v p : Index n → ℂ}
    {l r : Fin n → Index n} (hK : (orbit T v).det ≠ 0)
    (hW : (cross T l r).det ≠ 0) (different : ∀ i, p (l i) ≠ p (r i))
    {s t : ℂ} (mix : T = s • H + t • diagonal p) : ScalarJoint H (diagonal p) := by
  intro A ah ap
  have comm : Commute A T := by
    change A * T = T * A
    simp only [mix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ah, ap]
  obtain ⟨x, hx⟩ := cyclic hK comm
  refine ⟨x 0, hx.trans (scalar_of_minor hW (fun i e => different i (congrArg p e)) ?_)⟩
  intro i
  rw [← hx]
  exact zero_cross ap (different i)

variable {K : Type} [CommRing K]

theorem orbit_map (f : R →+* K) (T : Square n R) (v : Index n → R) :
    (orbit T v).map f = orbit (T.map f) (f ∘ v) := by
  ext i j
  simp only [Matrix.map_apply, orbit, Matrix.of_apply, RingHom.map_mulVec, Matrix.map_pow]

theorem cross_map (f : R →+* K) (T : Square n R) (l r : Fin n → Index n) :
    (cross T l r).map f = cross (T.map f) l r := by
  ext i j
  simp only [cross, Matrix.of_apply, ← Matrix.map_pow, Matrix.map_apply]

theorem lift_det {d : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι] (A : Matrix ι ι ℤ)
    (h : (A.map (Int.castRingHom (ZMod d))).det ≠ 0) :
    (A.map (Int.castRingHom ℂ)).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at *
  intro z
  have v : A.det = 0 := by
    change (A.det : ℂ) = 0 at z
    exact_mod_cast z
  exact h (by rw [v, map_zero])

/-- Nonzero determinants computed with modular arithmetic suffice.
The modulus need not itself be prime. -/
theorem from_residues {d : ℕ} (T : Square n ℤ) (v : Index n → ℤ)
    {l r : Fin n → Index n} {H : Square n ℂ} {p : Index n → ℂ}
    (hK : (orbit (T.map (Int.castRingHom (ZMod d))) ((Int.castRingHom (ZMod d)) ∘ v)).det ≠ 0)
    (hW : (cross (T.map (Int.castRingHom (ZMod d))) l r).det ≠ 0)
    (different : ∀ i, p (l i) ≠ p (r i))
    {s t : ℂ} (mix : T.map (Int.castRingHom ℂ) = s • H + t • diagonal p) :
    ScalarJoint H (diagonal p) := by
  rw [← orbit_map] at hK
  rw [← cross_map] at hW
  have k := lift_det _ hK
  have w := lift_det _ hW
  rw [orbit_map] at k
  rw [cross_map] at w
  exact certifies k w different mix

end Retry.Krylov
