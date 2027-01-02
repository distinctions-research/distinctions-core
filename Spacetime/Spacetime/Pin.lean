module
public import Spacetime.Forbidden
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
/-!
# Isolating one configuration without a full rank calculation

For the 1,3 loads the successful projection constrains the image of each
of sites 0 and 52. The first and second compressed powers leave only
those two coordinates available. The fourth moments separate the two
remaining coordinates. No assumptions on the commuting matrix other
than commutation with the Hamiltonian and the actual-move bit are used.
-/

@[expose] public section
noncomputable section
namespace Workers.Pin
open Matrix
abbrev V := Site → ℂ
def W : Sq := (integerH 1 3).map (Int.castRingHom ℂ)
def unit (i : Site) : V := Pi.single i 1
def project (v : Site → ℤ) : Site → ℤ := fun i => if changes i then v i else 0
def push := action 1 3
def e (x : Site) : Site → ℤ := fun i => if i = x then 1 else 0
def lift (v : Site → ℤ) : V := fun i => (v i : ℂ)

theorem wh : W = (20 : ℂ) • H 1 3 := by
  rw [H, smul_smul, show (20:ℂ)*(1/20)=1 by norm_num, one_smul, W]

theorem apply_W (v : V) (i : Site) :
    (W *ᵥ v) i =
    let d : Letter → ℂ := fun k => v i - v (step k i)
    (bias 1 3 i : ℂ) * v i + 10 * (d 0 + d 1 + d 2 + d 3 + d 4 + d 5) := by
  have h : (W *ᵥ v) i = (bias 1 3 i : ℂ) * v i + 10 * ∑ k : Letter, (v i - v (step k i)) := by
    simp only [W, Matrix.mulVec, dotProduct, integerH, Matrix.map_apply, Matrix.of_apply,
      Int.coe_castRingHom, Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_sub, Int.cast_ite,
      Int.cast_zero, Int.cast_one, Int.cast_ofNat, add_mul, Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp [sub_mul, ite_mul]
  rw [h]
  simp only [Letter, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  ring_nf
  rfl

theorem prod (v : Site → ℤ) : W *ᵥ lift v = lift (push v) := by
  funext i
  rw [apply_W]
  simp [lift,push,action]

theorem proj (v : Site → ℤ) : bit *ᵥ lift v = lift (project v) := by
  funext i
  rw [bit, mulVec_diagonal]
  simp [lift, project, label, ite_mul]

theorem u (x : Site) : unit x = lift (e x) := by
  ext i
  simp [unit, Pi.single_apply, lift, e]

def old (i : Site) : Prop := i = 0 ∨ i = 52
instance (i : Site) : Decidable (old i) := by unfold old; infer_instance

set_option maxHeartbeats 2000000 in
theorem cert : ∀ x, old x → ∀ i, project (e x) i = e x i ∧
    project (push (e x)) i = push (e x) i ∧
    project (push (push (e x))) i = 84 * push (e x) i - 964 * e x i := by
  decide +kernel

theorem seed (x : Site) (hx : old x) :
    bit *ᵥ unit x = unit x ∧ bit *ᵥ W *ᵥ unit x = W *ᵥ unit x ∧
    bit *ᵥ W *ᵥ W *ᵥ unit x = (84:ℂ) • (W *ᵥ unit x) - (964:ℂ) • unit x := by
  rw [u, prod, prod, proj, proj, proj]
  refine ⟨congrArg lift (funext fun i => (cert _ hx i).1),
    congrArg lift (funext fun i => (cert _ hx i).2.1), ?_⟩
  funext i
  simp [lift, (cert _ hx i).2.2]

/-- A row is listed in letter order, including the idle letters. -/
theorem row (i a b c d e f : Site) (energy : ℤ)
    (h : step 0 i = a ∧ step 1 i = b ∧ step 2 i = c ∧ step 3 i = d ∧
      step 4 i = e ∧ step 5 i = f ∧ bias 1 3 i = energy) (v : V) :
    (W *ᵥ v) i = (energy : ℂ) * v i + 10 * ((v i - v a) + (v i - v b)
      + (v i - v c) + (v i - v d) + (v i - v e) + (v i - v f)) := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  exact apply_W v i

/- First remove the 36 sites where the bit is zero. In 18 of those rows
the equation for W v removes one further site at a time. The second power
removes four more. The equations retain multiplicities of parallel letters. -/
set_option maxHeartbeats 6000000 in
theorem restricted {v : V} (q : bit *ᵥ v = v) (r : bit *ᵥ W *ᵥ v = W *ᵥ v)
    (s : bit *ᵥ W *ᵥ W *ᵥ v = (84:ℂ) • (W *ᵥ v) - (964:ℂ) • v) :
    v = v 0 • unit 0 + v 52 • unit 52 := by
  have off (i : Site) (hi : changes i = false) : v i = 0 := by
    have u := congrFun q i
    rw [bit, mulVec_diagonal, label, hi] at u
    simpa using u.symm
  have gone (i : Site) (hi : changes i = false) : (W *ᵥ v) i = 0 := by
    have u := congrFun r i
    rw [bit, mulVec_diagonal, label, hi] at u
    simpa using u.symm
  have law (i : Site) (hi : changes i = true) :
      (W *ᵥ W *ᵥ v) i = 84 * (W *ᵥ v) i - 964 * v i := by
    have u := congrFun s i
    rw [bit, mulVec_diagonal, label, hi] at u
    simpa using u
  have w1 := off 1 (by decide +kernel)
  have w3 := off 3 (by decide +kernel)
  have w5 := off 5 (by decide +kernel)
  have w8 := off 8 (by decide +kernel)
  have w11 := off 11 (by decide +kernel)
  have w13 := off 13 (by decide +kernel)
  have w15 := off 15 (by decide +kernel)
  have w18 := off 18 (by decide +kernel)
  have w20 := off 20 (by decide +kernel)
  have w21 := off 21 (by decide +kernel)
  have w22 := off 22 (by decide +kernel)
  have w23 := off 23 (by decide +kernel)
  have w24 := off 24 (by decide +kernel)
  have w25 := off 25 (by decide +kernel)
  have w26 := off 26 (by decide +kernel)
  have w27 := off 27 (by decide +kernel)
  have w28 := off 28 (by decide +kernel)
  have w29 := off 29 (by decide +kernel)
  have w30 := off 30 (by decide +kernel)
  have w31 := off 31 (by decide +kernel)
  have w32 := off 32 (by decide +kernel)
  have w33 := off 33 (by decide +kernel)
  have w34 := off 34 (by decide +kernel)
  have w35 := off 35 (by decide +kernel)
  have w36 := off 36 (by decide +kernel)
  have w37 := off 37 (by decide +kernel)
  have w38 := off 38 (by decide +kernel)
  have w39 := off 39 (by decide +kernel)
  have w41 := off 41 (by decide +kernel)
  have w43 := off 43 (by decide +kernel)
  have w45 := off 45 (by decide +kernel)
  have w48 := off 48 (by decide +kernel)
  have w51 := off 51 (by decide +kernel)
  have w53 := off 53 (by decide +kernel)
  have w55 := off 55 (by decide +kernel)
  have w58 := off 58 (by decide +kernel)
  have row1 := row 1 1 1 11 10 1 1 (2) (by decide +kernel)
  have w10 : v 10 = 0 := by
    have t := gone 1 (by decide +kernel)
    rw [row1, w1, w11] at t
    linear_combination (-1/10 : ℂ) * t
  have row5 := row 5 5 5 15 17 5 5 (4) (by decide +kernel)
  have w17 : v 17 = 0 := by
    have t := gone 5 (by decide +kernel)
    rw [row5, w5, w15] at t
    linear_combination (-1/10 : ℂ) * t
  have row8 := row 8 8 8 18 16 8 8 (-2) (by decide +kernel)
  have w16 : v 16 = 0 := by
    have t := gone 8 (by decide +kernel)
    rw [row8, w8, w18] at t
    linear_combination (-1/10 : ℂ) * t
  have row11 := row 11 31 34 1 2 23 23 (2) (by decide +kernel)
  have w2 : v 2 = 0 := by
    have t := gone 11 (by decide +kernel)
    rw [row11, w1, w11, w23, w31, w34] at t
    linear_combination (-1/10 : ℂ) * t
  have row15 := row 15 35 32 5 4 25 24 (4) (by decide +kernel)
  have w4 : v 4 = 0 := by
    have t := gone 15 (by decide +kernel)
    rw [row15, w5, w15, w24, w25, w32, w35] at t
    linear_combination (-1/10 : ℂ) * t
  have row18 := row 18 33 36 8 9 28 29 (-2) (by decide +kernel)
  have w9 : v 9 = 0 := by
    have t := gone 18 (by decide +kernel)
    rw [row18, w8, w18, w28, w29, w33, w36] at t
    linear_combination (-1/10 : ℂ) * t
  have row20 := row 20 44 41 20 20 10 10 (2) (by decide +kernel)
  have w44 : v 44 = 0 := by
    have t := gone 20 (by decide +kernel)
    rw [row20, w10, w20, w41] at t
    linear_combination (-1/10 : ℂ) * t
  have row21 := row 21 41 44 21 21 13 12 (2) (by decide +kernel)
  have w12 : v 12 = 0 := by
    have t := gone 21 (by decide +kernel)
    rw [row21, w13, w21, w41, w44] at t
    linear_combination (-1/10 : ℂ) * t
  have row22 := row 22 47 47 22 22 12 13 (2) (by decide +kernel)
  have w47 : v 47 = 0 := by
    have t := gone 22 (by decide +kernel)
    rw [row22, w12, w13, w22] at t
    linear_combination (-1/20 : ℂ) * t
  have row24 := row 24 40 40 24 24 16 15 (4) (by decide +kernel)
  have w40 : v 40 = 0 := by
    have t := gone 24 (by decide +kernel)
    rw [row24, w15, w16, w24] at t
    linear_combination (-1/20 : ℂ) * t
  have row25 := row 25 45 42 25 25 15 16 (4) (by decide +kernel)
  have w42 : v 42 = 0 := by
    have t := gone 25 (by decide +kernel)
    rw [row25, w15, w16, w25, w45] at t
    linear_combination (-1/10 : ℂ) * t
  have row27 := row 27 42 45 27 27 19 19 (4) (by decide +kernel)
  have w19 : v 19 = 0 := by
    have t := gone 27 (by decide +kernel)
    rw [row27, w27, w42, w45] at t
    linear_combination (-1/20 : ℂ) * t
  have row28 := row 28 43 46 28 28 18 17 (-2) (by decide +kernel)
  have w46 : v 46 = 0 := by
    have t := gone 28 (by decide +kernel)
    rw [row28, w17, w18, w28, w43] at t
    linear_combination (-1/10 : ℂ) * t
  have row29 := row 29 49 49 29 29 17 18 (-2) (by decide +kernel)
  have w49 : v 49 = 0 := by
    have t := gone 29 (by decide +kernel)
    rw [row29, w17, w18, w29] at t
    linear_combination (-1/20 : ℂ) * t
  have row30 := row 30 14 14 30 30 40 40 (2) (by decide +kernel)
  have w14 : v 14 = 0 := by
    have t := gone 30 (by decide +kernel)
    rw [row30, w30, w40] at t
    linear_combination (-1/20 : ℂ) * t
  have row41 := row 41 21 20 51 50 33 32 (2) (by decide +kernel)
  have w50 : v 50 = 0 := by
    have t := gone 41 (by decide +kernel)
    rw [row41, w20, w21, w32, w33, w41, w51] at t
    linear_combination (-1/10 : ℂ) * t
  have row45 := row 45 25 27 55 57 35 36 (4) (by decide +kernel)
  have w57 : v 57 = 0 := by
    have t := gone 45 (by decide +kernel)
    rw [row45, w25, w27, w35, w36, w45, w55] at t
    linear_combination (-1/10 : ℂ) * t
  have row48 := row 48 23 23 58 56 38 37 (-2) (by decide +kernel)
  have w56 : v 56 = 0 := by
    have t := gone 48 (by decide +kernel)
    rw [row48, w23, w37, w38, w48, w58] at t
    linear_combination (-1/10 : ℂ) * t
  have row6 := row 6 6 6 19 19 6 6 (-2) (by decide +kernel)
  have row19 := row 19 39 39 6 6 27 27 (-2) (by decide +kernel)
  have w6 : v 6 = 0 := by
    have t := law 6 (by decide +kernel)
    rw [row6, row6, row19, w19, w27, w39] at t
    push_cast at t
    linear_combination (1/176 : ℂ) * t
  have row7 := row 7 7 7 14 14 7 7 (4) (by decide +kernel)
  have row14 := row 14 30 30 7 7 26 26 (4) (by decide +kernel)
  have w7 : v 7 = 0 := by
    have t := law 7 (by decide +kernel)
    rw [row7, row7, row14, w14, w26, w30] at t
    linear_combination (1 / -76 : ℂ) * t
  have row54 := row 54 54 54 47 47 54 54 (4) (by decide +kernel)
  have row47 := row 47 22 22 54 54 39 39 (4) (by decide +kernel)
  have w54 : v 54 = 0 := by
    have t := law 54 (by decide +kernel)
    rw [row54, row54, row47, w22, w39, w47] at t
    linear_combination (1 / -76 : ℂ) * t
  have row59 := row 59 59 59 46 46 59 59 (-2) (by decide +kernel)
  have row46 := row 46 26 28 59 59 34 34 (-2) (by decide +kernel)
  have w59 : v 59 = 0 := by
    have t := law 59 (by decide +kernel)
    rw [row59, row59, row46, w26, w28, w34, w46] at t
    push_cast at t
    linear_combination (1/176 : ℂ) * t
  funext i
  fin_cases i <;> simp [unit, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51, w53, w54, w55, w56, w57, w58, w59]

theorem support (E : Sq) (h : E * W = W * E) (p : E * bit = bit * E)
    (i : Site) (hi : old i) :
    E *ᵥ unit i = (E *ᵥ unit i) 0 • unit 0 + (E *ᵥ unit i) 52 • unit 52 := by
  obtain ⟨a,b,c⟩ := seed i hi
  have cross (v : V) : W *ᵥ E *ᵥ v = E *ᵥ W *ᵥ v := by rw [mulVec_mulVec, ← h, ← mulVec_mulVec]
  have test (v : V) : bit *ᵥ E *ᵥ v = E *ᵥ bit *ᵥ v := by rw [mulVec_mulVec, ← p, ← mulVec_mulVec]
  apply restricted
  · rw [test, a]
  · rw [cross, test, b]
  · rw [cross, cross, test, c, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]

def fourth (i j : Site) : ℤ := push (push (push (push (e i)))) j

theorem fourth_apply (i j : Site) : (W^4 *ᵥ unit i) j = (fourth i j : ℂ) := by
  rw [show W^4 = W*(W*(W*W)) by simp [pow_succ, Matrix.mul_assoc],
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    u, prod, prod, prod, prod]
  rfl

theorem moments :
    fourth 0 0 = 3843856 ∧ fourth 0 52 = 0 ∧ fourth 52 52 = 3923856 := by decide +kernel

theorem unit_at (E : Sq) (i j : Site) : (E *ᵥ unit j) i = E i j := by
  simp [unit]

theorem entry (E : Sq) (v : V) (i : Site) : (E *ᵥ v) i = (Eᵀ *ᵥ unit i) ⬝ᵥ v := by
  have t : Eᵀ *ᵥ unit i = E.row i := by funext j; exact unit_at _ _ _
  rw [t, Matrix.mulVec_apply]

theorem pin (E : Sq) (h : E * H 1 3 = H 1 3 * E) (p : E * bit = bit * E) :
    ∃ c : ℂ, E *ᵥ (Pi.single (0 : Site) 1 : Site → ℂ) =
      c • (Pi.single (0 : Site) 1 : Site → ℂ) := by
  have tw : Wᵀ = W := by
    have u := Forbidden.hermitian_H 1 3
    ext i j
    have t := congrFun (congrFun u.eq i) j
    rw [show H 1 3 = (1/20 : ℂ) • W by rfl] at t
    simp [W, Matrix.map_apply] at t ⊢
    exact t
  have tb : bitᵀ = bit := by simp [bit]
  have ew : E * W = W * E := by rw [wh, Matrix.mul_smul, Matrix.smul_mul, h]
  have l := support E ew p 0 (by decide)
  have r := support Eᵀ (by simpa [tw] using (congrArg Matrix.transpose ew.symm))
    (by simpa [tb] using (congrArg Matrix.transpose p.symm)) 52 (by decide)
  have comm : Commute E W := ew
  have t := congrFun (congrArg (fun A : Sq => A *ᵥ unit 0) (comm.pow_right 4).eq) 52
  change ((E * W ^ 4) *ᵥ unit 0) 52 = ((W ^ 4 * E) *ᵥ unit 0) 52 at t
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, entry E, r, l,
    add_dotProduct, smul_dotProduct, smul_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply] at t
  simp only [unit_at E, unit_at Eᵀ, Matrix.transpose_apply] at t l
  have coord (i : Site) (v : V) : unit i ⬝ᵥ v = v i := by simp [unit]
  rw [coord, coord, fourth_apply, fourth_apply, fourth_apply, moments.1, moments.2.1, moments.2.2] at t
  norm_num at t
  have hz : E 52 0 = 0 := t
  rw [hz, zero_smul, add_zero] at l
  exact ⟨_,l⟩

end Workers.Pin
