module
public import Spacetime.Workers
public import Spacetime.Krylov

/-!
# Retry obstruction for the five-worker matrix

The energy argument uses an infimum directly. It does not require
preparation or construction of a ground vector. A modular certificate
is optional. FiveWorkers proves the joint commutant by sparse vectors.
-/

@[expose] public section
noncomputable section
namespace Workers
open Matrix Retry
open scoped ComplexOrder MatrixOrder

abbrev Sq := Matrix Site Site ℂ

def integerH (a b : ℤ) : Matrix Site Site ℤ :=
  of fun i j => (if i = j then bias a b i else 0) +
    10 * ∑ k : Letter, ((if i = j then 1 else 0) - (if step k i = j then 1 else 0))

def H (a b : ℤ) : Sq := (1 / 20 : ℂ) • (integerH a b).map (Int.castRingHom ℂ)

def label (i : Site) : ℂ := if changes i then 1 else 0
def bit : Sq := diagonal label

def col (u : State) : Matrix Site Unit ℂ := of fun i _ => (u i : ℂ)

theorem applied (a b : ℤ) (u : State) (i : Site) :
    (H a b * col u) i () = (1 / 20 : ℂ) * (op a b u i : ℂ) := by
  rw [H, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  congr 1
  simp only [integerH, Matrix.map_apply, Matrix.of_apply, col, Int.coe_castRingHom,
    op, Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_sub, Int.cast_ite, Int.cast_zero,
    Int.cast_one, Int.cast_ofNat, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat, add_mul,
    Finset.sum_add_distrib]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp [sub_mul, ite_mul]

theorem compression (a b : ℤ) (u : State) :
    ((col u)ᴴ * (H a b * col u)) () () = (1 / 20 : ℂ) * (form a b u : ℂ) := by
  rw [Matrix.mul_apply]
  simp only [applied]
  simp only [Matrix.conjTranspose_apply, col, Matrix.of_apply,
    Complex.star_def, Complex.conj_ofReal, form, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem norm_col (u : State) : ((col u)ᴴ * col u) () () = (size u : ℂ) := by
  simp [Matrix.mul_apply, size, col, pow_two]

theorem lower_bound {a b : ℤ} {r : ℝ} (h : r • (1 : Sq) ≤ H a b) : r ≤ bottom a b := by
  have lower (u : State) : r * 20 * size u ≤ form a b u := by
    have t := Matrix.le_iff.mp (Retry.compress h (col u))
    have k := (Complex.nonneg_iff.mp (t.diag_nonneg (i := ()))).1
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc, Matrix.sub_apply,
      compression, Matrix.smul_apply, norm_col] at k
    norm_num [Complex.real_smul, Complex.mul_re] at k
    linarith
  have t : 0 < size (fun _ => 1) :=
    Finset.sum_pos (fun _ _ => by norm_num) Finset.univ_nonempty
  apply le_csInf
  · exact ⟨_, (fun _ => 1), (fun _ => 1), add_pos t t, rfl⟩
  · rintro y ⟨u,w,hp,rfl⟩
    rw [le_div_iff₀ (by positivity)]
    linarith [lower u, lower w]

/-- The calculation to be checked independently for the two unequal loads. -/
def shifted (a b : ℤ) : Matrix Site Site ℤ :=
  integerH a b + (diagonal (fun i => if changes i then (11 : ℤ) else 0) : Matrix Site Site ℤ)

def seed (i : Site) : ℤ := (i.val : ℤ) + 1

open Retry.Krylov in
def Minors (a b : ℤ) : Prop :=
  let φ := Int.castRingHom (ZMod 10009)
  let T := (shifted a b).map φ
  (orbit (n := 59) T (φ ∘ seed)).det ≠ 0 ∧
  ∃ l r : Fin 59 → Site, (∀ i, changes (l i) ≠ changes (r i)) ∧
    (cross T l r).det ≠ 0

theorem certified (a b : ℤ) (ok : Minors a b) : ScalarJoint (H a b) bit := by
  obtain ⟨orbit, l, r, diff, off⟩ := ok
  apply Retry.Krylov.from_residues (n := 59) (shifted a b) seed orbit off _
    (s := 20) (t := 11)
  · ext i j
    by_cases h : i = j
    · subst j
      simp [H, shifted, Matrix.map_apply, label]
    simp [H, shifted, Matrix.map_apply, h]
  · intro i
    have ne := diff i
    unfold label
    cases e : changes (l i) <;> cases f : changes (r i) <;> simp_all

theorem selfAdjoint : bit.IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [bit, label]
  · simp [bit, h, Ne.symm h]

variable {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
  {S : Matrix κ Site ℂ} {F : Matrix τ Site ℂ} {a b : ℤ} {d e : ℝ}

/-- d is the incoming calibration offset, e the completed energy floor.
On failure the minimum energy cannot fall below the calibrated input floor.
Translation invariance of success is unchanged by adding a scalar offset. -/
structure Boundary (S : Matrix κ Site ℂ) (F : Matrix τ Site ℂ) (a b : ℤ) (d e : ℝ) : Prop where
  iso : Sᴴ * S + Fᴴ * F = 1
  stationary : Sᴴ * S * H a b = H a b * (Sᴴ * S)
  safe : Protect F bit
  account : Account S F (H a b + d • (1 : Sq)) e (bottom a b + d) 0

theorem no_route (ok : ScalarJoint (H a b) bit) (r : Boundary S F a b d e)
    (rise : bottom a b + d < e) : S = 0 := by
  obtain ⟨z,hz⟩ := ok _ r.stationary
    (keeps_effect r.iso selfAdjoint r.safe)
  have hs := (Matrix.posSemidef_conjTranspose_mul_self S).diag_nonneg (i := (0 : Site))
  rw [hz, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hs
  obtain ⟨p,im⟩ := Complex.nonneg_iff.mp hs
  have he : Sᴴ * S = z.re • (1 : Sq) := by
    rw [hz, ← Complex.coe_smul]
    congr 1
    apply Complex.ext <;> simp [im]
  have hf : Fᴴ * F = (1-z.re) • (1 : Sq) := by
    rw [sub_smul, one_smul, ← he]
    exact eq_sub_of_add_eq' r.iso
  have hh : (e * z.re + (bottom a b + d) * (1-z.re) - d) • (1 : Sq) ≤ H a b := by
    have t := service_floor r.account
    rw [he, hf, smul_smul, smul_smul, ← add_smul, zero_smul, add_zero] at t
    rw [sub_smul]
    exact sub_le_iff_le_add.mpr t
  have bound := lower_bound hh
  have he0 : z.re = 0 := by nlinarith
  rw [he0, zero_smul] at he
  exact Matrix.conjTranspose_mul_self_eq_zero.mp he

/-- Opposite requests with arbitrary independent offsets, different
outputs and no common delivery time. The joint condition is used only
in the two input sectors. -/
theorem one_blocked_of_joint {K₁ K₂ : Type} [Fintype K₁] [DecidableEq K₁] [Fintype K₂]
    [DecidableEq K₂] {T : Matrix K₁ Site ℂ} {G : Matrix K₂ Site ℂ}
    (c : ℝ) (f g : ℤ → ℝ)
    (ok13 : ScalarJoint (H 1 3) bit) (ok31 : ScalarJoint (H 3 1) bit)
    (first : Boundary S F 1 3 (c + f 1 + g 3) (adjusted c f g 1 1))
    (second : Boundary T G 3 1 (c + f 3 + g 1) (adjusted c f g 3 3)) :
    S = 0 ∨ T = 0 := by
  rcases uphill c f g with h | h
  · left
    apply no_route ok13 first
    unfold adjusted at *
    linarith
  · right
    apply no_route ok31 second
    unfold adjusted at *
    linarith

end Workers
