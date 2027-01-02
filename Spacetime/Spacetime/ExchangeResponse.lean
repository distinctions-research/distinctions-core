module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Which local disturbances survive a change of names?

Finite results for a product background of uniform letters and a swap medium.
All amplitudes use the unnormalized uniform vector. Normalization cannot
change a vanishing amplitude. The heat comparison below proves the sign of
the local defect. Heat propagation and large-distance estimates are separate.
Tested with Lean and Mathlib 4.37.1.
-/

@[expose] public section
noncomputable section
namespace ExchangeResponse

section Selection
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]

/-- A local operator is insensitive to a simultaneous permutation of its letters. -/
def Invariant (A : (I → C) → (I → C) → ℂ) : Prop :=
  ∀ (g : Equiv.Perm C) x y, A (g ∘ x) (g ∘ y) = A x y

/-- Apply the operator to the uniform product vector. -/
def emitted (A : (I → C) → (I → C) → ℂ) (x : I → C) : ℂ := ∑ y, A x y

omit [DecidableEq C] in
theorem emitted_invariant {A : (I → C) → (I → C) → ℂ} (h : Invariant A)
    (g : Equiv.Perm C) (x : I → C) : emitted A (g ∘ x) = emitted A x := by
  unfold emitted
  rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl I) g) (A (g ∘ x))]
  exact Finset.sum_congr rfl (fun y _ => h g x y)

/-- Sum over the unnamed sites with a fixed letter at site i. -/
def marginal (v : (I → C) → ℂ) (i : I) (a : C) : ℂ :=
  ∑ x, if x i = a then v x else 0

theorem marginal_constant {A : (I → C) → (I → C) → ℂ} (h : Invariant A)
    (i : I) (a b : C) : marginal (emitted A) i a = marginal (emitted A) i b := by
  let g := Equiv.swap a b
  have hg : g a = b := Equiv.swap_apply_left a b
  unfold marginal
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl I) g)
    (fun x => if x i = b then emitted A x else 0))
  refine Finset.sum_congr rfl fun x _ => ?_
  change (if x i = a then emitted A x else 0) =
    if g (x i) = b then emitted A (g ∘ x) else 0
  have he : g (x i) = b ↔ x i = a := by rw [← hg, g.injective.eq_iff]
  rw [emitted_invariant h, if_congr he rfl rfl]

/-- No one-mark component at any site. d is any zero-sum test covector.
The result permits arbitrary operator support and an arbitrary finite alphabet. -/
theorem no_one_mark [Nonempty C] {A : (I → C) → (I → C) → ℂ}
    (h : Invariant A) (i : I) (d : C → ℂ) (hd : ∑ a, d a = 0) :
    ∑ x, d (x i) * emitted A x = 0 := by
  obtain ⟨b⟩ := ‹Nonempty C›
  calc
    _ = ∑ a, d a * marginal (emitted A) i a := by
      simp only [marginal, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm (s := Finset.univ (α := C))]
      simp
    _ = ∑ a, d a * marginal (emitted A) i b := by
      exact Finset.sum_congr rfl fun a _ => congrArg (d a * ·) (marginal_constant h i a b)
    _ = 0 := by rw [← Finset.sum_mul, hd, zero_mul]

end Selection

section Pair
/-- An invariant, unnormalized two-letter excitation for a four-name cell.
It is three on equal pairs and minus one on unequal pairs. -/
def pair (i j : Fin 4) : ℂ := if i = j then 3 else -1

theorem pair_invariant (g : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pair (g i) (g j) = pair i j := by simp [pair]

theorem pair_zero_sum (i : Fin 4) : ∑ j, pair i j = 0 := by
  have he (j : Fin 4) : pair i j = (if i = j then (4 : ℂ) else 0) - 1 := by
    unfold pair
    split <;> norm_num
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Fintype.sum_ite_eq]
  simp

theorem pair_nonzero : pair 0 0 ≠ 0 := by norm_num [pair]

/-- A complete cell holds two letters. The pair excitation is orthogonal
to the uniform background by pair_zero_sum. -/
abbrev Cell := Fin 4 × Fin 4

def excitation (z : Cell) := pair z.1 z.2

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Amplitude of a superposition with one excited cell and constant
background everywhere else. -/
def wave (a : V → ℂ) (z : V → Cell) := ∑ x, a x * excitation (z x)

/-- Edges can be listed in any orientation. Each term exchanges whole cells. -/
def exchange {E : Type} [Fintype E] (u v : E → V) (J : E → ℂ)
    (ψ : (V → Cell) → ℂ) (z : V → Cell) :=
  ∑ e, J e * (ψ z - ψ (z ∘ Equiv.swap (u e) (v e)))

def laplace {E : Type} [Fintype E] (u v : E → V) (J : E → ℂ)
    (a : V → ℂ) (x : V) :=
  ∑ e, J e * (a x - a (Equiv.swap (u e) (v e) x))

/-- Exact intertwining on any finite weighted graph, for the modified
generator with joint swaps. No claim that separate swaps implement it. -/
theorem joint_transport {E : Type} [Fintype E] (u v : E → V) (J : E → ℂ)
    (a : V → ℂ) (z : V → Cell) :
    exchange u v J (wave a) z = wave (laplace u v J a) z := by
  unfold exchange wave laplace
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := V)) (t := Finset.univ (α := E))]
  refine Finset.sum_congr rfl fun e _ => ?_
  let g := Equiv.swap (u e) (v e)
  have ht : (∑ x, a x * excitation ((z ∘ g) x)) = ∑ x, a (g x) * excitation (z x) := by
    rw [← Equiv.sum_comp g (fun x => a x * excitation ((z ∘ g) x))]
    simp [g]
  rw [ht, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The elementary three-letter collision exchanges two names throughout
when precisely two occur. Returns its first output letter. -/
def firstOutput (a i j : Fin 4) : Fin 4 :=
  if a = i then j else if a = j ∨ i = j then i else a

/-- For a uniformly mixed ancilla the partial expectation of I − F on
two targets is diagonal. Whenever F changes the targets it also changes
the ancilla. Count four times each diagonal entry. -/
def hits (i j : Fin 4) : ℕ :=
  (Finset.univ.filter fun a => firstOutput a i j ≠ a).card

theorem hits_eq : ∀ i j, hits i j = if i = j then 3 else 2 := by decide

theorem fixed_ancilla : ∀ a i j, firstOutput a i j = a →
    firstOutput i a j = i ∧ firstOutput j a i = j := by decide

/-- The effective port on the uniform background emits the scalar pair.
This is a single partial expectation, not a continuous reduction. -/
theorem port_decomposition (i j : Fin 4) :
    (hits i j : ℂ) / 4 = 9 / 16 + pair i j / 16 := by
  rw [hits_eq]
  unfold pair
  split <;> norm_num

/-- Uniform expectation of a diagonal two-letter observable. -/
def average (f : Fin 4 → Fin 4 → ℂ) := (∑ i, ∑ j, f i j) / 16

def port (i j : Fin 4) : ℂ := (hits i j : ℂ) / 4

theorem launch_energy : average port = 9 / 16 := by
  norm_num [average, port, hits_eq, Fin.sum_univ_succ]

/-- With one independent port at each end, the static cross term for a
jointly transported pair has this coefficient multiplying the scalar
Green function. Scalar strengths can differ. The diagonal entries are real.
This identity does not establish how to generate paired transport. -/
theorem coefficient (s t : ℂ) :
    average (fun i j => (s * (port i j - average port)) *
      (t * (port i j - average port))) =
      (s * average port) * (t * average port) / 27 := by
  rw [launch_energy]
  norm_num [average, port, hits_eq, Fin.sum_univ_succ]
  ring

/-- The independent and joint exchange generators disagree on this amplitude.
At (i,j,k,l), separate transport has gain pair(k,j)+pair(i,l) and
loss 2 pair(i,j). Joint transport has gain pair(k,l) and loss pair(i,j). -/
theorem split_not_joint :
    ¬ ∃ c : ℂ, ∀ i j k l : Fin 4,
      pair k j + pair i l - 2 * pair i j = c * (pair k l - pair i j) := by
  rintro ⟨c,h⟩
  have h' := h 0 0 1 1
  norm_num [pair] at h'

end Pair

section Exclusion
/-- Local defect in the evolution of a product of one-site heat solutions.
a and b are the two one-site values. da and db omit the edge between
them. Exclusion blocks exactly the jumps across that edge. -/
theorem blocked_edge (a b da db rate : ℝ) :
    ((da + rate * (b - a)) * b + a * (db + rate * (a - b))) -
    (da * b + a * db) = rate * (a - b)^2 := by ring

theorem blocked_edge_nonneg (a b da db rate : ℝ) (hr : 0 ≤ rate) :
    da * b + a * db ≤
    (da + rate * (b - a)) * b + a * (db + rate * (a - b)) := by
  rw [← sub_nonneg, blocked_edge]
  exact mul_nonneg hr (sq_nonneg _)

end Exclusion
end ExchangeResponse

#print axioms ExchangeResponse.no_one_mark
#print axioms ExchangeResponse.pair_zero_sum
#print axioms ExchangeResponse.joint_transport
#print axioms ExchangeResponse.fixed_ancilla
#print axioms ExchangeResponse.port_decomposition
#print axioms ExchangeResponse.coefficient
#print axioms ExchangeResponse.split_not_joint
#print axioms ExchangeResponse.blocked_edge_nonneg
