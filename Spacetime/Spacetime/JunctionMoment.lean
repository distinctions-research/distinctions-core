module
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum

/-!
# The fourth moment of a cursor with arbitrary unitary hops

D18 sections 19–21. The internal index can include every stationary job.
We compute the trace directly from the fourth power of a block matrix.
The only geometric data are counts of backtracks and one-route destinations.
We do not prescribe a lattice, edge colors or a factorization of the hops.
-/

@[expose] public section
noncomputable section
namespace Distinctions.JunctionMoment
open Matrix Finset
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

abbrev Block (I : Type*) := Matrix I I ℂ

def energy (U : Block I) : ℝ := Complex.reAddGroupHom (trace (Uᴴ * U))

omit [DecidableEq I] in
theorem entries (U : Block I) :
    energy U = ∑ i, ∑ j, Complex.normSq (U j i) := by
  unfold energy
  rw [Matrix.trace, map_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [diag_apply, Matrix.mul_apply, map_sum, conjTranspose_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self]
  exact sum_congr rfl fun _ _ => Complex.ofReal_re _

omit [DecidableEq I] in
theorem positive (U : Block I) : 0 ≤ energy U := by
  rw [entries]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [DecidableEq I] in
theorem faithful (U : Block I) : energy U = 0 ↔ U = 0 := by
  rw [entries, sum_eq_zero_iff_of_nonneg
    (fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _)]
  constructor
  · intro h
    ext i j
    have hh := (sum_eq_zero_iff_of_nonneg
      (fun _ _ => Complex.normSq_nonneg _)).mp (h j (mem_univ _))
    exact Complex.normSq_eq_zero.mp (hh i (mem_univ _))
  · rintro rfl
    simp

variable (K : Matrix V V (Block I))

/-- A route from x to y is specified by its intermediate vertex. -/
def routes (x y : V) : Finset V := by
  classical
  exact univ.filter fun z => K y z ≠ 0 ∧ K z x ≠ 0

omit [DecidableEq I] [DecidableEq V] in
theorem route_iff (x y z : V) :
    z ∈ routes K x y ↔ K y z ≠ 0 ∧ K z x ≠ 0 := by
  classical
  simp [routes]

theorem expand (x y : V) :
    (K ^ 2) y x = ∑ z ∈ routes K x y, K y z * K z x := by
  rw [sq, Matrix.mul_apply]
  refine (sum_subset (subset_univ _) ?_).symm
  intro z _ hz
  rw [route_iff] at hz
  by_cases h : K y z = 0
  · rw [h, zero_mul]
  · rw [show K z x = 0 from Classical.byContradiction fun g => hz ⟨h,g⟩, mul_zero]

structure Hops : Prop where
  reverse : ∀ x y, K x y = (K y x)ᴴ
  unit : ∀ x y, K y x ≠ 0 → (K y x)ᴴ * K y x = 1

variable {K}

theorem home (h : Hops K) (x : V) :
    (K ^ 2) x x = (routes K x x).card • (1 : Block I) := by
  rw [expand, ← sum_const]
  refine sum_congr rfl fun z hz => ?_
  rw [h.reverse x z, h.unit x z ((route_iff K x x z).mp hz).2]

theorem single (h : Hops K) {x y : V} (one : (routes K x y).card = 1) :
    energy ((K ^ 2) y x) = Fintype.card I := by
  obtain ⟨z, hz⟩ := card_eq_one.mp one
  have mem := (route_iff K x y z).mp (by simp [hz])
  rw [expand, hz, sum_singleton, energy, conjTranspose_mul, mul_assoc,
    ← mul_assoc (K y z)ᴴ, h.unit z y mem.1, one_mul, h.unit x z mem.2, trace_one]
  exact Complex.natCast_re _

theorem backtrack (h : Hops K) (x : V) (six : (routes K x x).card = 6) :
    energy ((K ^ 2) x x) = 36 * Fintype.card I := by
  rw [home h, six, energy, conjTranspose_smul, conjTranspose_one, smul_mul_assoc,
    mul_smul_comm, one_mul, trace_smul, trace_smul, trace_one, map_nsmul, map_nsmul]
  change (6 : ℕ) • (6 : ℕ) • (Fintype.card I : ℂ).re = _
  rw [Complex.natCast_re, nsmul_eq_mul, nsmul_eq_mul]
  norm_num
  ring

theorem fourth_block (h : Hops K) (x : V) :
    Complex.reAddGroupHom (trace ((K ^ 4) x x)) = ∑ y, energy ((K ^ 2) y x) := by
  have rev : Kᴴ = K := by
    ext i j : 1
    rw [conjTranspose_apply, Matrix.star_eq_conjTranspose, ← h.reverse i j]
  have rev2 : (K ^ 2)ᴴ = K ^ 2 := by rw [conjTranspose_pow, rev]
  rw [show 4 = 2 + 2 from rfl, pow_add, Matrix.mul_apply, trace_sum, map_sum]
  refine sum_congr rfl fun y _ => ?_
  have t := congrArg (fun M : Matrix V V (Block I) => M x y) rev2
  simp only [conjTranspose_apply, Matrix.star_eq_conjTranspose] at t
  rw [← t, energy]

def straight (K : Matrix V V (Block I)) (x : V) :=
  univ.filter fun y => (routes K x y).card = 1

def corners (K : Matrix V V (Block I)) (x : V) :=
  univ.filter fun y => y ≠ x ∧ 2 ≤ (routes K x y).card

/-- Six returning paths and six destinations with one path.
There is no limit on the number of routes to a remaining destination. -/
structure Counts (K : Matrix V V (Block I)) : Prop where
  six : ∀ x, (routes K x x).card = 6
  axial : ∀ x, (straight K x).card = 6

theorem at_site (h : Hops K) (g : Counts K) (x : V) :
    Complex.reAddGroupHom (trace ((K ^ 4) x x)) =
      42 * Fintype.card I + ∑ y ∈ corners K x, energy ((K ^ 2) y x) := by
  rw [fourth_block h]
  have split (y : V) : energy ((K ^ 2) y x) =
      ((if y = x then 36 * (Fintype.card I : ℝ) else 0) +
      (if (routes K x y).card = 1 then (Fintype.card I : ℝ) else 0)) +
      (if y ≠ x ∧ 2 ≤ (routes K x y).card then energy ((K ^ 2) y x) else 0) := by
    by_cases e : y = x
    · subst y
      simp [backtrack h x (g.six x), g.six x]
    by_cases a : (routes K x y).card = 1
    · simp [single h a, a, e]
    by_cases b : 2 ≤ (routes K x y).card
    · simp [e, a, b]
    have empty := card_eq_zero.mp (show (routes K x y).card = 0 by omega)
    have z : (K ^ 2) y x = 0 := by rw [expand, empty, sum_empty]
    simp [e, a, b, (faithful _).mpr z]
  have axial : ∑ y : V, (if (routes K x y).card = 1 then (Fintype.card I : ℝ) else 0) =
      6 * Fintype.card I := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    change ((straight K x).card : ℝ) * _ = _
    rw [g.axial]
    norm_num
  conv_lhs =>
    arg 2
    ext y
    rw [split y]
  rw [sum_add_distrib, sum_add_distrib, axial, sum_ite_eq', ite_eq_left (mem_univ x),
    corners, sum_filter]
  ring

/-- The real part of the trace of the fourth power divided by the dimension. -/
def kappa (K : Matrix V V (Block I)) : ℝ :=
  Complex.reAddGroupHom (trace (trace (K ^ 4))) /
    ((Fintype.card V : ℝ) * Fintype.card I)

variable [Nonempty V] [Nonempty I]

theorem excess (h : Hops K) (g : Counts K) :
    kappa K - 42 = (∑ x, ∑ y ∈ corners K x, energy ((K ^ 2) y x)) /
      ((Fintype.card V : ℝ) * Fintype.card I) := by
  have dim : 0 < (Fintype.card V : ℝ) * Fintype.card I := by positivity
  unfold kappa
  rw [show trace (K ^ 4) = ∑ x, (K ^ 4) x x from rfl, trace_sum, map_sum]
  simp only [at_site h g, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem lower (h : Hops K) (g : Counts K) : 42 ≤ kappa K := by
  rw [← sub_nonneg, excess h g]
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => positive _) (by positivity)

theorem minimum_iff (h : Hops K) (g : Counts K) :
    kappa K = 42 ↔ ∀ x, ∀ y ∈ corners K x, (K ^ 2) y x = 0 := by
  have dim : 0 < (Fintype.card V : ℝ) * Fintype.card I := by positivity
  rw [← sub_eq_zero, excess h g, div_eq_zero_iff, or_iff_left dim.ne',
    sum_eq_zero_iff_of_nonneg (fun x _ => sum_nonneg fun y _ => positive _)]
  simp only [mem_univ, forall_true_left]
  refine forall_congr' fun x => ?_
  rw [sum_eq_zero_iff_of_nonneg (fun y _ => positive _)]
  simp only [faithful]

/-- Two paths around any square have opposite amplitudes at the minimum. -/
theorem square (h : Hops K) (g : Counts K) (minim : kappa K = 42)
    {x y i j : V} (diff : y ≠ x) (ne : i ≠ j) (paths : routes K x y = {i,j}) :
    K y i * K i x = -(K y j * K j x) := by
  have mem : y ∈ corners K x := by simp [corners, diff, paths, ne]
  have eq := (minimum_iff h g).mp minim x y mem
  rw [expand, paths, sum_pair ne] at eq
  exact eq_neg_of_add_eq_zero_left eq

/-- The sign cancels under conjugation for every internal observable. -/
theorem transport (h : Hops K) (g : Counts K) (minim : kappa K = 42)
    {x y i j : V} (diff : y ≠ x) (ne : i ≠ j) (paths : routes K x y = {i,j})
    (A : Block I) :
    (K y i * K i x) * A * (K y i * K i x)ᴴ =
      (K y j * K j x) * A * (K y j * K j x)ᴴ := by
  rw [square h g minim diff ne paths, conjTranspose_neg, neg_mul, neg_mul, mul_neg, neg_neg]

section Approximate
omit [Nonempty I] [Nonempty V] [DecidableEq I]

theorem pair_bound (A B : Block I) :
    energy (A + B) ≤ 2 * (energy A + energy B) := by
  have e : energy (A + B) + energy (A - B) = 2 * (energy A + energy B) := by
    simp only [energy, conjTranspose_add, conjTranspose_sub, add_mul, mul_add, sub_mul,
      mul_sub, trace_add, trace_sub, map_add, map_sub]
    ring
  linarith only [e,positive (A - B)]

theorem reverse_energy (A : Block I) : energy Aᴴ = energy A := by
  rw [energy, energy, conjTranspose_conjTranspose, trace_mul_comm]

end Approximate

omit [Nonempty I]
theorem on_left (W A : Block I) (w : Wᴴ * W = 1) :
    energy (W * A) = energy A := by
  rw [energy, energy, conjTranspose_mul, mul_assoc, ← mul_assoc Wᴴ, w, one_mul]

theorem on_right (A W : Block I) (w : W * Wᴴ = 1) :
    energy (A * W) = energy A := by
  rw [← reverse_energy (A * W), conjTranspose_mul, on_left, reverse_energy]
  rwa [conjTranspose_conjTranspose]

/-- A per-square estimate even away from the fourth-moment minimum. The
observable can be any unitary, including a Pauli on an arbitrary job. -/
theorem transport_bound (U V A : Block I)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (ha : Aᴴ * A = 1) (ha' : A * Aᴴ = 1) :
    energy (U * A * Uᴴ - V * A * Vᴴ) ≤ 4 * energy (U + V) := by
  have split : U * A * Uᴴ - V * A * Vᴴ =
      (U + V) * A * Uᴴ + -(V * (A * (U + V)ᴴ)) := by
    rw [conjTranspose_add, add_mul, add_mul, mul_add, mul_add, ← mul_assoc V, ← mul_assoc V]
    abel
  have first : energy ((U + V) * A * Uᴴ) = energy (U + V) := by
    rw [on_right _ _ (by rwa [conjTranspose_conjTranspose]), on_right _ _ ha']
  have second : energy (-(V * (A * (U + V)ᴴ))) = energy (U + V) := by
    rw [← neg_mul, on_left _ _ (by rw [conjTranspose_neg, neg_mul, mul_neg, neg_neg, hv]),
      on_left _ _ ha, reverse_energy]
  rw [split]
  exact (pair_bound _ _).trans (by rw [first, second]; exact le_of_eq (by ring))

omit [Nonempty V]

omit [DecidableEq V] in
theorem route_unit (h : Hops K) {x y i : V} (hi : i ∈ routes K x y) :
    (K y i * K i x)ᴴ * (K y i * K i x) = 1 := by
  obtain ⟨u,v⟩ := (route_iff K x y i).mp hi
  rw [conjTranspose_mul, mul_assoc, ← mul_assoc (K y i)ᴴ, h.unit i y u, one_mul, h.unit x i v]

/-- Square exchanges cost at most four times that corner's term in the
unnormalized fourth-moment excess. This estimate is independent of the
number of internal registers. -/
theorem square_error (h : Hops K) {x y i j : V}
    (ne : i ≠ j) (paths : routes K x y = {i,j})
    (A : Block I) (ha : Aᴴ * A = 1) (ha' : A * Aᴴ = 1) :
    energy ((K y i * K i x) * A * (K y i * K i x)ᴴ -
      (K y j * K j x) * A * (K y j * K j x)ᴴ) ≤ 4 * energy ((K ^ 2) y x) := by
  rw [expand, paths, sum_pair ne]
  exact transport_bound _ _ A
    (route_unit h (by simp [paths])) (route_unit h (by simp [paths])) ha ha'

end Distinctions.JunctionMoment
