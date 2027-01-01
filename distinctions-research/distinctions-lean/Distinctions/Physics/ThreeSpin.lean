module

public import Distinctions.Physics.Swaps

@[expose] public section

/-!
# The three-spin encoding and a six-spin Bell experiment

*The Physics of a Record* §§8 and 11. In the sector with one minority
bit the two multiplicity columns are proportional to (1,1,-2) and
(1,-1,0), ordered by the position of that bit. A consistent sign in
the complementary sector makes collective determinant-one matrices
act on the spin index alone. All swap tests act on the eight-dimensional
physical space. The two spectator spins are averaged independently.
-/

noncomputable section
namespace Distinctions.Physics.ThreeSpin

open Matrix FiniteMatrixQuantum
open scoped Kronecker ComplexOrder

abbrev Bit := Fin 2
abbrev Triple := Bit × Bit × Bit

def flip12 (x : Triple) : Triple := (x.2.1, x.1, x.2.2)
def flip23 (x : Triple) : Triple := (x.1, x.2.2, x.2.1)
def flip13 (x : Triple) : Triple := (x.2.2, x.2.1, x.1)

def permute (p : Triple → Triple) : Op Triple :=
  of fun x y => if y = p x then 1 else 0

def S12 := permute flip12
def S23 := permute flip23
def S13 := permute flip13

theorem permute_left {ι : Type} (p : Triple → Triple) (A : Matrix Triple ι ℂ)
    (x : Triple) (i : ι) : (permute p * A) x i = A (p x) i := by
  simp [mul_apply, permute, ite_mul]

theorem permute_reflection (p : Triple → Triple) (hp : Function.Involutive p) :
    Reflection (permute p) := by
  constructor
  · unfold IsHermitian
    ext x y
    have h : x = p y ↔ y = p x := by
      constructor
      · rintro rfl
        exact (hp _).symm
      · rintro rfl
        exact (hp _).symm
    simp [permute, h]
  · ext x y
    rw [permute_left]
    simp [permute, hp x, Matrix.one_apply, eq_comm]

theorem swap_tests : Reflection S12 ∧ Reflection S23 ∧ Reflection S13 :=
  ⟨permute_reflection _ (fun _ => rfl), permute_reflection _ (fun _ => rfl),
    permute_reflection _ (fun _ => rfl)⟩

private def alt (i j : Bit) : ℂ := if i = j then 0 else if i = 1 then 1 else -1

private def left (s : Bit) (x : Triple) : ℂ :=
  if x.2.1 = s then alt x.1 x.2.2 else 0

private def right (s : Bit) (x : Triple) : ℂ :=
  if x.1 = s then alt x.2.1 x.2.2 else 0

private def a : ℂ := (Real.sqrt 6 : ℂ) / 6
private def r : ℂ := (Real.sqrt 3 : ℂ)

private theorem a_sq : a^2 = 1/6 := by
  have h : (Real.sqrt 6 : ℂ)^2 = 6 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  rw [a, div_pow, h]
  norm_num

private theorem r_sq : r^2 = 3 := by
  unfold r
  exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

private theorem a_star : star a = a := by simp [a]
private theorem r_star : star r = r := by simp [r]

/-- Fixing the spin index gives an embedding of the multiplicity qubit.
The two building blocks are pair singlets with one free spin. -/
def V (s : Bit) : Matrix Triple Bit ℂ :=
  of fun x i => if i = 0 then a * (left s x + right s x)
    else a * r * (left s x - right s x)

theorem gram (s t : Bit) : (V s)ᴴ * V t = if s = t then 1 else 0 := by
  ext i j
  fin_cases s <;> fin_cases t <;> fin_cases i <;> fin_cases j <;>
    simp [mul_apply, Fintype.sum_prod_type, V, left, right, alt, Bit,
      Fin.sum_univ_two, Matrix.one_apply, a_star, r_star] <;>
    ring_nf <;> norm_num [r_sq, a_sq]

theorem isometry (s : Bit) : (V s)ᴴ * V s = 1 := by simp [gram]

theorem intertwine12 (s : Bit) : S12 * V s = V s * P12 := by
  ext x i
  rw [S12, permute_left]
  fin_cases i <;> simp [V, flip12, left, right, P12, Z, mul_apply, Fin.sum_univ_two, add_comm]
  ring

private theorem move23 (s : Bit) (x : Triple) :
    left s (flip23 x) = left s x - right s x ∧ right s (flip23 x) = -right s x := by
  obtain ⟨i,j,k⟩ := x
  fin_cases s <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [left, right, alt, flip23]

theorem intertwine23 (s : Bit) : S23 * V s = V s * P23 := by
  ext x i
  rw [S23, permute_left]
  fin_cases i <;> simp [V, (move23 s x).1, (move23 s x).2, P23, axis,
    mul_apply, Fin.sum_univ_two, ← show r = (Real.sqrt 3 : ℂ) from rfl] <;>
    ring_nf
  rw [r_sq]
  ring

theorem physical_conjugation : S12 * S23 * S12 = S13 := by
  rw [Matrix.mul_assoc]
  ext x y
  rw [S12, S23, permute_left, permute_left]
  rfl

theorem intertwine13 (s : Bit) : S13 * V s = V s * P13 := by
  rw [← physical_conjugation, ← swap_conjugation]
  simp only [Matrix.mul_assoc, intertwine12]
  rw [← Matrix.mul_assoc S23, intertwine23, Matrix.mul_assoc, ← Matrix.mul_assoc S12, intertwine12]
  simp only [Matrix.mul_assoc]

/-- Collective action on the three spin sites. -/
def collective (U : Qubit) := U ⊗ₖ (U ⊗ₖ U)

theorem invariant_tests (U : Qubit) :
    Commute S12 (collective U) ∧ Commute S23 (collective U) ∧ Commute S13 (collective U) := by
  have aux (p : Triple → Triple) (hp : Function.Involutive p)
      (h : ∀ x y, collective U (p x) y = collective U x (p y)) :
      Commute (permute p) (collective U) := by
    change permute p * _ = _ * permute p
    ext x y
    have he (z : Triple) : y = p z ↔ z = p y := by
      constructor <;> rintro rfl <;> exact (hp _).symm
    rw [permute_left, h]
    simp [mul_apply, permute, he, mul_ite]
  exact ⟨aux flip12 (fun _ => rfl) (fun x y => by simp only [collective, flip12, kroneckerMap_apply]; ring),
    aux flip23 (fun _ => rfl) (fun x y => by simp only [collective, flip23, kroneckerMap_apply]; ring),
    aux flip13 (fun _ => rfl) (fun x y => by simp only [collective, flip13, kroneckerMap_apply]; ring)⟩

private theorem alt_action (U : Qubit) (i j : Bit) :
    ∑ b, ∑ c, U i b * U j c * alt b c = U.det * alt i j := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, alt, det_fin_two] <;> ring

private theorem left_action (U : Qubit) (x : Triple) (s : Bit) :
    ∑ y, collective U x y * left s y = U.det * ∑ t, U t s * left t x := by
  simp [collective, left, Fintype.sum_prod_type, mul_ite]
  rw [mul_left_comm U.det, ← alt_action]
  simp only [Fin.sum_univ_two]
  ring

private theorem right_action (U : Qubit) (x : Triple) (s : Bit) :
    ∑ y, collective U x y * right s y = U.det * ∑ t, U t s * right t x := by
  simp [collective, right, Fintype.sum_prod_type, mul_ite]
  rw [mul_left_comm U.det, ← alt_action]
  simp only [Fin.sum_univ_two]
  ring

/-- Both spin sectors together. The first logical index transforms as a
physical spin and the second records the multiplicity. -/
def encode : Matrix Triple (Bit × Bit) ℂ :=
  of fun x j => V j.1 x j.2

theorem encode_isometry : encodeᴴ * encode = 1 := by
  ext ⟨s,i⟩ ⟨t,j⟩
  change ((V s)ᴴ * V t) i j = _
  rw [gram]
  by_cases h : s = t <;> simp [h, Matrix.one_apply]

private theorem column_action (U : Qubit) (x : Triple) (s i : Bit) :
    ∑ y, collective U x y * V s y i = U.det * ∑ t, U t s * V t x i := by
  have pull (d : ℂ) (f : Triple → ℂ) :
      ∑ y, collective U x y * (d * f y) = d * ∑ y, collective U x y * f y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  by_cases hi : i = 0 <;> simp only [V, of_apply, hi, if_true, if_false,
    pull, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    left_action, right_action]
  all_goals simp only [Fin.sum_univ_two]; ring

/-- The determinant factor also records the extension from SU(2) to
arbitrary complex 2 by 2 matrices. -/
theorem collective_action (U : Qubit) :
    collective U * encode = U.det • (encode * (U ⊗ₖ (1 : Qubit))) := by
  ext x ⟨s,i⟩
  change (∑ y, collective U x y * V s y i) = _
  rw [column_action]
  simp [smul_eq_mul, mul_apply, Fintype.sum_prod_type, encode, Matrix.one_apply, mul_ite,
    mul_comm]

theorem spin_action (U : Qubit) (h : U.det = 1) :
    collective U * encode = encode * (U ⊗ₖ (1 : Qubit)) := by
  rw [collective_action, h, one_smul]

theorem multiplicity_action {A : Op Triple} {B : Qubit} (h : ∀ s, A * V s = V s * B) :
    A * encode = encode * ((1 : Qubit) ⊗ₖ B) := by
  ext x ⟨s,i⟩
  change (A * V s) x i = _
  rw [h]
  simp [mul_apply, Fintype.sum_prod_type, encode, Matrix.one_apply, ite_mul, mul_ite]

theorem all_swaps :
    S12 * encode = encode * ((1 : Qubit) ⊗ₖ P12) ∧
    S23 * encode = encode * ((1 : Qubit) ⊗ₖ P23) ∧
    S13 * encode = encode * ((1 : Qubit) ⊗ₖ P13) :=
  ⟨multiplicity_action intertwine12, multiplicity_action intertwine23,
    multiplicity_action intertwine13⟩

/-- The orthogonal complement of the spin-times-multiplicity summand. -/
def symmetric : Op Triple := 1 - encode * encodeᴴ

theorem symmetric_projector :
    symmetric.IsHermitian ∧ symmetric * symmetric = symmetric ∧
    symmetric * encode = 0 ∧ symmetric.trace = 4 := by
  have hz : symmetric * encode = 0 := by
    rw [symmetric, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, encode_isometry,
      Matrix.mul_one, sub_self]
  refine ⟨?_, ?_, hz, ?_⟩
  · simp [symmetric, IsHermitian]
  · calc
      symmetric * symmetric = symmetric * (1 - encode * encodeᴴ) := rfl
      _ = _ := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hz, Matrix.zero_mul, sub_zero]
  · rw [symmetric, trace_sub, trace_mul_comm, encode_isometry, trace_one, trace_one]
    norm_num [Triple, Bit, Fintype.card_prod]

private theorem zero_norm {D : Op Triple} (h : (Dᴴ * D).trace = 0) : D = 0 := by
  change ∑ j, ∑ i, star (D i j) * D i j = 0 at h
  have hn (i j : Triple) : 0 ≤ star (D i j) * D i j := star_mul_self_nonneg _
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Finset.sum_nonneg (fun i _ => hn i j))).mp h
  ext i j
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i j)).mp
    (hz j (Finset.mem_univ _)) i (Finset.mem_univ _)
  simpa using he

private theorem fixed {A : Op Triple} {B : Qubit}
    (ha : Reflection A) (ht : A.trace = 4) (hb : B.trace = 0)
    (he : A * encode = encode * ((1 : Qubit) ⊗ₖ B)) :
    A * symmetric = symmetric := by
  obtain ⟨hh, hs, _, ht'⟩ := symmetric_projector
  have hp : (A * symmetric).trace = 4 := by
    rw [symmetric, Matrix.mul_sub, Matrix.mul_one, trace_sub, ht, ← Matrix.mul_assoc, he,
      trace_mul_cycle, encode_isometry, Matrix.one_mul, trace_kronecker, hb, mul_zero, sub_zero]
  have hq : (symmetric * A * symmetric).trace = 4 := by
    rw [trace_mul_cycle, hs, trace_mul_comm, hp]
  apply sub_eq_zero.mp
  apply zero_norm
  rw [conjTranspose_sub, conjTranspose_mul, ha.hermitian.eq, hh.eq, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_assoc symmetric A A,
    ha.sq, Matrix.mul_one, hs, ← Matrix.mul_assoc symmetric A]
  simp only [trace_sub, hq, ht', sub_self]

/-- The other four dimensions are symmetric under all three swaps. -/
theorem symmetric_fixed :
    S12 * symmetric = symmetric ∧ S23 * symmetric = symmetric ∧ S13 * symmetric = symmetric := by
  obtain ⟨h₁,h₂,h₃⟩ := all_swaps
  obtain ⟨s₁,s₂,s₃⟩ := swap_tests
  refine ⟨fixed s₁ ?_ ?_ h₁, fixed s₂ ?_ ?_ h₂, fixed s₃ ?_ ?_ h₃⟩ <;>
    norm_num [S12, S23, S13, permute, flip12, flip23, flip13, P12, P23, P13, Z, axis,
      trace, Fintype.sum_prod_type, Fin.sum_univ_two]
  all_goals norm_cast

/-- Multiplicity and symmetric pieces resolve each physical measurement. -/
theorem decomposition {A : Op Triple} {B : Qubit}
    (he : A * encode = encode * ((1 : Qubit) ⊗ₖ B)) (hs : A * symmetric = symmetric) :
    A = symmetric + encode * ((1 : Qubit) ⊗ₖ B) * encodeᴴ := by
  rw [← he, Matrix.mul_assoc, ← hs, ← Matrix.mul_add, symmetric, sub_add_cancel, Matrix.mul_one]

/-- Averaging the transpositions gives precisely the symmetric projector. -/
theorem swap_average : S12 + S23 + S13 = symmetric + symmetric + symmetric := by
  obtain ⟨a,b,c⟩ := all_swaps
  obtain ⟨d,e,f⟩ := symmetric_fixed
  rw [decomposition a d, decomposition b e, decomposition c f]
  have hz : encode * ((1 : Qubit) ⊗ₖ P12) * encodeᴴ + encode * ((1 : Qubit) ⊗ₖ P23) * encodeᴴ +
      encode * ((1 : Qubit) ⊗ₖ P13) * encodeᴴ = 0 := by
    rw [← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.mul_add,
      ← kronecker_add, ← kronecker_add, swap_sum, kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]
  conv_rhs => rw [← add_zero (symmetric + symmetric + symmetric), ← hz]
  ac_rfl

/-- The complement is exactly the common fixed subspace. Columns of W
are arbitrary vectors in the physical laboratory. -/
theorem fixed_iff {ι : Type} (W : Matrix Triple ι ℂ) :
    symmetric * W = W ↔ S12 * W = W ∧ S23 * W = W ∧ S13 * W = W := by
  constructor
  · intro hw
    have aux {A : Op Triple} (h : A * symmetric = symmetric) : A * W = W := by
      calc
        A * W = A * (symmetric * W) := by rw [hw]
        _ = W := by rw [← Matrix.mul_assoc, h, hw]
    exact ⟨aux symmetric_fixed.1, aux symmetric_fixed.2.1, aux symmetric_fixed.2.2⟩
  · rintro ⟨h₁,h₂,h₃⟩
    have h := congrArg (fun A : Op Triple => A * W) swap_average
    simp only [Matrix.add_mul, h₁,h₂,h₃] at h
    ext i j
    have he := congrArg (fun A : Matrix Triple ι ℂ => A i j) h
    simp only [Matrix.add_apply] at he
    linear_combination -he / 3

/-- Orthogonal decomposition of the physical space into two invariant
summands for any collective action. -/
theorem symmetric_invariant (U : Qubit) : Commute symmetric (collective U) := by
  obtain ⟨h₁,h₂,h₃⟩ := invariant_tests U
  have he := ((h₁.add_left h₂).add_left h₃).eq
  rw [swap_average] at he
  change symmetric * _ = _ * symmetric
  ext i j
  have h := congrArg (fun A : Op Triple => A i j) he
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply] at h
  linear_combination h / 3

/-- The physical laboratory pair, for fixed spectator spin indices. -/
def embedPair (p : Bit × Bit) : Matrix (Triple × Triple) (Bit × Bit) ℂ :=
  V p.1 ⊗ₖ V p.2

theorem pair_isometry (p : Bit × Bit) : (embedPair p)ᴴ * embedPair p = 1 := by
  have h : (embedPair p)ᴴ = (V p.1)ᴴ ⊗ₖ (V p.2)ᴴ := by
    ext x y
    simp [embedPair, mul_comm]
  rw [h, embedPair, ← mul_kronecker_mul, isometry, isometry, one_kronecker_one]

def sector (p : Bit × Bit) : Op (Triple × Triple) :=
  embedPair p * bellPair * (embedPair p)ᴴ

theorem sector_density (p : Bit × Bit) : Density (sector p) := by
  refine ⟨bellPair_density.psd.mul_mul_conjTranspose_same _, ?_⟩
  rw [sector, trace_mul_cycle, pair_isometry, Matrix.one_mul, bellPair_density.normalized]

theorem sector_mean (p : Bit × Bit) {A B : Op Triple} {a b : Qubit}
    (ha : ∀ s, A * V s = V s * a) (hb : ∀ s, B * V s = V s * b) :
    mean (sector p) (A ⊗ₖ B) = mean bellPair (a ⊗ₖ b) := by
  have h : (A ⊗ₖ B) * embedPair p = embedPair p * (a ⊗ₖ b) := by
    rw [embedPair, ← mul_kronecker_mul, ha, hb, mul_kronecker_mul]
  rw [mean, mean, sector, Matrix.mul_assoc, trace_mul_cycle,
    Matrix.mul_assoc (embedPair p)ᴴ, h, ← Matrix.mul_assoc, pair_isometry,
    Matrix.one_mul, trace_mul_comm]

private theorem neg13 (s : Bit) : (-S13) * V s = V s * (-P13) := by
  rw [Matrix.neg_mul, intertwine13, Matrix.mul_neg]

theorem sector_chsh (p : Bit × Bit) :
    mean (sector p) (bell S12 S23 (-S13) S12) = 5/2 := by
  rw [bell, mean_add, mean_add, mean_sub,
    sector_mean p intertwine12 neg13, sector_mean p intertwine12 intertwine12,
    sector_mean p intertwine23 neg13, sector_mean p intertwine23 intertwine12,
    ← mean_add, ← mean_sub, ← mean_add]
  exact swap_chsh

/-- Independent maximally mixed spin factors with a Bell pair on the
multiplicity qubits. There is no projection or conditional acceptance
in the measurement. -/
def state : Op (Triple × Triple) := (1/4 : ℝ) • ∑ p, sector p

theorem state_density : Density state := by
  constructor
  · have h : (∑ p, sector p).PosSemidef := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
      exact ((sector_density _).psd.add (sector_density _).psd).add
        ((sector_density _).psd.add (sector_density _).psd)
    have hs := h.mul_mul_conjTranspose_same ((1/2 : ℝ) • (1 : Op (Triple × Triple)))
    rw [conjTranspose_smul, star_trivial, conjTranspose_one, smul_mul_assoc, Matrix.one_mul,
      mul_smul_comm, Matrix.mul_one, smul_smul, show (1/2 : ℝ)*(1/2) = 1/4 by norm_num] at hs
    exact hs
  · rw [state, trace_smul, trace_sum]
    norm_num [fun p => (sector_density p).normalized, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.real_smul]

private theorem constant_mean {A : Op (Triple × Triple)} {c : ℝ}
    (h : ∀ p, mean (sector p) A = c) : mean state A = c := by
  unfold mean at *
  rw [state, smul_mul_assoc, trace_smul, Complex.smul_re, smul_eq_mul, Matrix.sum_mul,
    trace_sum, Complex.re_sum]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, h]
  ring

theorem physical_mean {A B : Op Triple} {a b : Qubit}
    (ha : ∀ s, A * V s = V s * a) (hb : ∀ s, B * V s = V s * b) :
    mean state (A ⊗ₖ B) = mean bellPair (a ⊗ₖ b) :=
  constant_mean fun p => sector_mean p ha hb

theorem physical_correlations :
    mean state (S12 ⊗ₖ (-S13)) = 1/2 ∧ mean state (S12 ⊗ₖ S12) = 1 ∧
    mean state (S23 ⊗ₖ (-S13)) = 1/2 ∧ mean state (S23 ⊗ₖ S12) = -1/2 := by
  rw [physical_mean intertwine12 neg13, physical_mean intertwine12 intertwine12,
    physical_mean intertwine23 neg13, physical_mean intertwine23 intertwine12]
  exact swap_correlations

/-- Physical six-spin score on the full pair of eight-dimensional labs. -/
theorem physical_chsh : mean state (bell S12 S23 (-S13) S12) = 5/2 :=
  constant_mean sector_chsh

private theorem rotate_V (U : Qubit) (h : U.det = 1) (s : Bit) :
    collective U * V s = ∑ t, U t s • V t := by
  ext x i
  have he := congrArg (fun A : Matrix Triple (Bit × Bit) ℂ => A x (s,i)) (spin_action U h)
  simpa [mul_apply, encode, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, Matrix.sum_apply,
    smul_eq_mul, mul_comm] using he

private theorem rotate_pair (U W : Qubit) (hu : U.det = 1) (hw : W.det = 1) (p : Bit × Bit) :
    (collective U ⊗ₖ collective W) * embedPair p =
      ∑ q, (U ⊗ₖ W) q p • embedPair q := by
  rw [embedPair, ← mul_kronecker_mul, rotate_V U hu, rotate_V W hw]
  ext x y
  simp only [kroneckerMap_apply, Matrix.sum_apply, smul_apply, smul_eq_mul, embedPair,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem invariant_mix (R : Op (Triple × Triple)) (C : Op (Bit × Bit))
    (hc : C * Cᴴ = 1) (hr : ∀ p, R * embedPair p = ∑ q, C q p • embedPair q) :
    R * state * Rᴴ = state := by
  have h (p : Bit × Bit) : R * sector p * Rᴴ =
      ∑ q, ∑ t, (C q p * star (C t p)) • (embedPair q * bellPair * (embedPair t)ᴴ) := by
    rw [sector, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ Rᴴ,
      ← conjTranspose_mul, hr]
    simp only [conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rw [state, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [h]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  have hrow (t : Bit × Bit) : ∑ p, C q p * star (C t p) = if q = t then 1 else 0 := by
    change (C * Cᴴ) q t = _
    rw [hc, Matrix.one_apply]
  simp only [← Finset.sum_smul, hrow]
  simp [ite_smul, sector]

/-- The preparation is invariant even when the laboratories rotate
their three spins independently. -/
theorem state_invariant (U W : Qubit) (hu : U.det = 1) (hw : W.det = 1)
    (hu' : U * Uᴴ = 1) (hw' : W * Wᴴ = 1) :
    (collective U ⊗ₖ collective W) * state * (collective U ⊗ₖ collective W)ᴴ = state := by
  apply invariant_mix _ (U ⊗ₖ W) _ (rotate_pair U W hu hw)
  rw [adjoint_tensor, ← mul_kronecker_mul, hu', hw', one_kronecker_one]

end Distinctions.Physics.ThreeSpin
