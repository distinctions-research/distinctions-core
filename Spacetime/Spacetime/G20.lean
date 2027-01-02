module

public import Mathlib.Tactic.Group
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-!
Gravity XX. Algebraic consequences of the two-test hypotheses.
Composition is multiplication, with the first operation on the right.
A local operator O in the group lemmas can be any resident unitary.
-/
namespace Distinctions.TwoTests

section GroupPart
variable {G : Type*} [Group G]

def hop (x y : G) : G := y * x⁻¹

def orderOp (A B : G) : G := (B * A)⁻¹ * (A * B)

def dress (u v w : G) : G := w⁻¹ * v * u

theorem bypass (a b alt O : G) (hp : b * a = alt) (h : Commute alt O) :
    a * O * a⁻¹ = b⁻¹ * O * b := by
  calc
    _ = b⁻¹ * (alt * O) * a⁻¹ := by rw [← hp]; group
    _ = _ := by rw [h.eq, ← hp]; group

theorem cancel_square (u v w z a b c d : G) :
    dress v b z * dress u a v = dress w d z * dress u c w ↔ b * a = d * c := by
  unfold dress
  have h (x y f : G) :
      z⁻¹ * y * f * (f⁻¹ * x * u) = z⁻¹ * (y * x) * u := by group
  rw [h, h]
  simp

theorem recover_hop (ux uy dx dy v : G) (hv : dress ux v uy = hop dx dy) :
    v = hop (ux * dx) (uy * dy) := by
  calc
    _ = uy * dress ux v uy * ux⁻¹ := by unfold dress; group
    _ = _ := by rw [hv]; unfold hop; group

theorem order_relation (a b : G) : a * b = b * a * orderOp a b := by
  unfold orderOp
  group

theorem trivial_order (a b : G) : orderOp a b = 1 ↔ Commute a b := by
  unfold orderOp
  rw [inv_mul_eq_iff_eq_mul, mul_one]
  rfl

theorem paired_iff {ax ay bx by' : G}
    (hxy : Commute ax by') (hyx : Commute ay bx) :
    Commute (hop ax ay) (hop bx by') ↔
      orderOp ay by' = (orderOp ax bx)⁻¹ := by
  change ay * ax⁻¹ * (by' * bx⁻¹) = by' * bx⁻¹ * (ay * ax⁻¹) ↔ _
  rw [hxy.inv_left.mul_mul_mul_comm, hyx.symm.inv_left.mul_mul_mul_comm]
  unfold orderOp
  rw [inv_mul_eq_iff_eq_mul]
  constructor
  · intro h
    calc
      _ = ay * by' * (ax⁻¹ * bx⁻¹) * (bx * ax) := by group
      _ = _ := by rw [h]; group
  · intro h
    rw [h]
    group

theorem same_order_if_involutive {ax ay bx by' : G}
    (hxy : Commute ax by') (hyx : Commute ay bx)
    (h : Commute (hop ax ay) (hop bx by'))
    (hi : orderOp ax bx * orderOp ax bx = 1) :
    orderOp ay by' = orderOp ax bx := by
  rw [(paired_iff hxy hyx).mp h]
  exact inv_eq_of_mul_eq_one_right hi

theorem left_frame (ax az b : G) :
    dress (ax * b) (hop ax az) (az * b) = 1 := by
  unfold dress hop
  group

theorem right_frame (a b c : G) :
    dress (a * b) (hop b c) (a * c) =
      (orderOp a c)⁻¹ * orderOp a b := by
  unfold dress hop orderOp
  group

theorem right_leaving {a b c : G} (h : Commute a c) :
    dress (a * b) (hop b c) (a * c) = orderOp a b := by
  rw [right_frame, (trivial_order a c).mpr h, inv_one, one_mul]

theorem right_entering {a b c : G} (h : Commute a b) :
    dress (a * b) (hop b c) (a * c) = (orderOp a c)⁻¹ := by
  rw [right_frame, (trivial_order a b).mpr h, mul_one]

theorem right_away {a b c : G} (h : Commute a b) (k : Commute a c) :
    dress (a * b) (hop b c) (a * c) = 1 :=
  (right_leaving k).trans ((trivial_order a b).mpr h)

theorem order_reflection {a b s : G}
    (hi : s * s = 1) (hs : s * (b * a) * s = a * b) :
    orderOp a b * s = (b * a)⁻¹ * s * (b * a) := by
  unfold orderOp
  rw [← hs, mul_assoc _ (s * (b * a) * s), mul_assoc (s * (b * a)) s s, hi, mul_one]
  group

theorem reflection_square {a b s : G}
    (hi : s * s = 1) (hs : s * (b * a) * s = a * b) :
    (orderOp a b * s) * (orderOp a b * s) = 1 := by
  rw [order_reflection hi hs]
  calc
    _ = (b * a)⁻¹ * (s * s) * (b * a) := by group
    _ = _ := by rw [hi]; group

end GroupPart

section Spectrum
open Module Module.End

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A single nonzero tuple component is enough. The second column family
    need only have zero joint kernel, not a preferred nonzero component. -/
theorem advance {q μ : K} {C : End K V} {D : ι → End K V}
    (hrel : ∀ j v, C (D j v) = q • D j (C v))
    (hcover : ∀ v : V, v ≠ 0 → ∃ j, D j v ≠ 0)
    (hμ : ∃ v, C.HasEigenvector μ v) :
    ∃ w, C.HasEigenvector (q * μ) w := by
  obtain ⟨v,hv⟩ := hμ
  obtain ⟨j,hj⟩ := hcover v hv.2
  refine ⟨D j v, ?_, hj⟩
  apply mem_eigenspace_iff.mpr
  rw [hrel, hv.apply_eq_smul, map_smul, smul_smul]

theorem eigen_orbit {q μ : K} {C : End K V} {D : ι → End K V}
    (hrel : ∀ j v, C (D j v) = q • D j (C v))
    (hcover : ∀ v : V, v ≠ 0 → ∃ j, D j v ≠ 0)
    (hμ : ∃ v, C.HasEigenvector μ v) (n : ℕ) :
    ∃ w, C.HasEigenvector (q ^ n * μ) w := by
  induction n with
  | zero => simpa using hμ
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact advance hrel hcover ih

variable [FiniteDimensional K V]

theorem finite_phase {q μ : K} {C : End K V} {D : ι → End K V}
    (hrel : ∀ j v, C (D j v) = q • D j (C v))
    (hcover : ∀ v : V, v ≠ 0 → ∃ j, D j v ≠ 0)
    (hμ : ∃ v, C.HasEigenvector μ v) (hμ0 : μ ≠ 0) (hq : q ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ n ≤ finrank K V ∧ q ^ n = 1 := by
  classical
  let f : Fin (finrank K V + 1) → K := fun i => q ^ i.val * μ
  have hf : ∀ i, ∃ v, C.HasEigenvector (f i) v :=
    fun i => eigen_orbit hrel hcover hμ i.val
  choose v hv using hf
  have hcoll : ¬Function.Injective f := by
    intro hi
    have h := (C.eigenvectors_linearIndependent' f hi v hv).fintype_card_le_finrank
    rw [Fintype.card_fin] at h
    exact Nat.not_succ_le_self _ h
  have step (i j : Fin (finrank K V + 1)) (hlt : i < j) (he : f i = f j) :
      ∃ n : ℕ, 0 < n ∧ n ≤ finrank K V ∧ q ^ n = 1 := by
    have hlt' : i.val < j.val := hlt
    refine ⟨j.val-i.val, Nat.sub_pos_of_lt hlt',
      le_trans (Nat.sub_le _ _) (Nat.le_of_lt_succ j.isLt), ?_⟩
    have heq : q ^ i.val = q ^ j.val := mul_right_cancel₀ hμ0 he
    apply mul_left_cancel₀ (pow_ne_zero i.val hq)
    rw [← pow_add, Nat.add_sub_of_le hlt'.le, mul_one]
    exact heq.symm
  by_contra hn
  apply hcoll
  intro i j he
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hn (step i j h he))
  · exact h
  · exact False.elim (hn (step j i h he.symm))

theorem binary_phase {q μ : K} {C : End K V} {D : ι → End K V}
    (hrel : ∀ j v, C (D j v) = q • D j (C v))
    (hcover : ∀ v : V, v ≠ 0 → ∃ j, D j v ≠ 0)
    (hμ : ∃ v, C.HasEigenvector μ v) (hμ0 : μ ≠ 0) (hq : q ≠ 0)
    (hdim : finrank K V ≤ 2) : q = 1 ∨ q = -1 := by
  obtain ⟨n,hpos,hmax,he⟩ := finite_phase hrel hcover hμ hμ0 hq
  have h : n = 1 ∨ n = 2 := by omega
  rcases h with rfl|rfl
  · exact Or.inl (by simpa using he)
  · exact sq_eq_one_iff.mp he

end Spectrum

section TwoColumns
open Module Module.End

variable {K V ι : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V]
  [Module K V] [FiniteDimensional K V] [Nontrivial V]

theorem joint_pair {C E : End K V} (hc : Commute C E) :
    ∃ (v : V) (μ ν : K), C.HasEigenvector μ v ∧ E.HasEigenvector ν v := by
  obtain ⟨μ,hμ⟩ := C.exists_eigenvalue
  let W := C.eigenspace μ
  have hinv : ∀ v ∈ W, E v ∈ W := by
    intro v hv
    have h : C (E v) = E (C v) :=
      congrArg (fun f : End K V => f v) hc.eq
    apply mem_eigenspace_iff.mpr
    rw [h, mem_eigenspace_iff.mp hv, map_smul]
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hμ
  let T : End K W := E.restrict hinv
  obtain ⟨ν,hν⟩ := T.exists_eigenvalue
  obtain ⟨v,hv⟩ := hν.exists_hasEigenvector
  have hne : (v : V) ≠ 0 := fun h => hv.2 (Submodule.coe_eq_zero.mp h)
  refine ⟨v,μ,ν,⟨v.property,hne⟩,⟨?_,hne⟩⟩
  exact mem_eigenspace_iff.mpr (congrArg (fun w : W => (w : V)) hv.apply_eq_smul)

/-- In a binary mobile output basis one column consists of just two operators.
    Both columns are assumed to have zero joint kernel. -/
theorem column_order {q : K} {C E : End K V} {D : ι → End K V}
    (hc : Commute C E)
    (hinj : ∀ v : V, C v = 0 → E v = 0 → v = 0)
    (hcover : ∀ v : V, v ≠ 0 → ∃ j, D j v ≠ 0)
    (hC : ∀ j v, C (D j v) = q • D j (C v))
    (hE : ∀ j v, E (D j v) = q • D j (E v))
    (hq : q ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ n ≤ finrank K V ∧ q ^ n = 1 := by
  obtain ⟨v,μ,ν,hμ,hν⟩ := joint_pair hc
  by_cases h : μ = 0
  · have hn : ν ≠ 0 := by
      intro hzero
      apply hμ.2
      apply hinj v
      · rw [hμ.apply_eq_smul, h, zero_smul]
      · rw [hν.apply_eq_smul, hzero, zero_smul]
    exact finite_phase hE hcover ⟨v,hν⟩ hn hq
  · exact finite_phase hC hcover ⟨v,hμ⟩ h hq

theorem qubit_sign {q : K} {C E : End K V} {D : ι → End K V}
    (hc : Commute C E)
    (hinj : ∀ v : V, C v = 0 → E v = 0 → v = 0)
    (hcover : ∀ v : V, v ≠ 0 → ∃ j, D j v ≠ 0)
    (hC : ∀ j v, C (D j v) = q • D j (C v))
    (hE : ∀ j v, E (D j v) = q • D j (E v))
    (hq : q ≠ 0) (hdim : finrank K V ≤ 2) :
    q = 1 ∨ q = -1 := by
  obtain ⟨n,hpos,hmax,he⟩ := column_order hc hinj hcover hC hE hq
  have h : n = 1 ∨ n = 2 := by omega
  rcases h with rfl|rfl
  · exact Or.inl (by simpa using he)
  · exact sq_eq_one_iff.mp he


omit [IsAlgClosed K] [FiniteDimensional K V] [Nontrivial V] in
/-- The standard column normalization with adjoint blocks as the two
    reconstruction maps is one instance of this purely algebraic condition. -/
theorem column_kernel {C E L R : End K V}
    (h : L * C + R * E = 1) (v : V) (hc : C v = 0) (he : E v = 0) :
    v = 0 := by
  have a : L (C v) + R (E v) = v :=
    congrArg (fun f : End K V => f v) h
  rw [hc, he, map_zero, map_zero, zero_add] at a
  exact a.symm

end TwoColumns

section Routes
variable {G X : Type*} [Group G] (A B : X → G)

/-- Endpoints and total work operation of an arbitrary finite asynchronous route.
    The edge relation can be restricted externally without affecting the result. -/
inductive Route : X → X → X → X → G → Prop where
  | nil (x y : X) : Route x y x y 1
  | left {x y u v z : X} {p : G} :
      Route x y u v p → Route x y z v (hop (A u) (A z) * p)
  | right {x y u v z : X} {p : G} :
      Route x y u v p → Route x y u z (hop (B v) (B z) * p)

theorem compose_dress (u v w p q : G) :
    dress u (q * p) w = dress v q w * dress u p v := by
  unfold dress
  group

/-- A work test commuting with all relative order operators commutes with
    the complete dressed path product, even for a path with backtracking. -/
theorem dressed_route {x y u v : X} {p O : G}
    (hO : ∀ a b, Commute (orderOp (A a) (B b)) O)
    (hr : Route A B x y u v p) :
    Commute (dress (A x * B y) p (A u * B v)) O := by
  induction hr with
  | nil =>
    simp [dress]
  | @left a b _ _ _ ih =>
    rw [compose_dress _ (A a * B b), left_frame, one_mul]
    exact ih
  | @right a b z _ _ ih =>
    rw [compose_dress _ (A a * B b), right_frame]
    exact ((hO a z).inv_left.mul_left (hO a b)).mul_left ih

theorem untouched_off_endpoints {x y u v : X} {p O : G}
    (hO : ∀ a b, Commute (orderOp (A a) (B b)) O)
    (hr : Route A B x y u v p)
    (hx : Commute (A x) O) (hy : Commute (B y) O)
    (hu : Commute (A u) O) (hv : Commute (B v) O) :
    Commute p O := by
  have h := dressed_route A B hO hr
  have h' := ((hu.mul_left hv).mul_left h).mul_left (hx.mul_left hy).inv_left
  have he : (A u * B v) * dress (A x * B y) p (A u * B v) *
      (A x * B y)⁻¹ = p := by unfold dress; group
  rwa [he] at h'

end Routes

section Consequences
variable {G X : Type*} [Group G] {A B : X → G}

theorem endpoint_test {x y u v : X} {p O : G}
    (hcross : ∀ a b, a ≠ b → Commute (A a) (B b))
    (hlocal : ∀ a, Commute (orderOp (A a) (B a)) O)
    (hr : Route A B x y u v p)
    (hx : Commute (A x) O) (hy : Commute (B y) O)
    (hu : Commute (A u) O) (hv : Commute (B v) O) :
    Commute p O := by
  refine untouched_off_endpoints A B ?_ hr hx hy hu hv
  intro a b
  by_cases h : a = b
  · subst b
    exact hlocal a
  · rw [(trivial_order _ _).mpr (hcross a b h)]
    exact Commute.one_left _

theorem quiet_hops (hcross : ∀ a b, a ≠ b → Commute (A a) (B b))
    (hlocal : ∀ a, orderOp (A a) (B a) = 1) (x y u v : X) :
    Commute (hop (A x) (A y)) (hop (B u) (B v)) := by
  have h (a b : X) : Commute (A a) (B b) := by
    by_cases he : a = b
    · subst b
      exact (trivial_order _ _).mp (hlocal a)
    · exact hcross a b he
  exact ((h y v).mul_right (h y u).inv_right).mul_left
    ((h x v).mul_right (h x u).inv_right).inv_left

theorem reflected_factor {a b s t t' : G}
    (hi : s * s = 1) (hs : s * t * s = t')
    (hr : orderOp a b * s = t * s * t⁻¹) :
    orderOp a b = t * t'⁻¹ := by
  have hs' : s⁻¹ = s := inv_eq_of_mul_eq_one_right hi
  rw [← hs, mul_inv_eq_iff_eq_mul.mp (show orderOp a b * s⁻¹ = t * s * t⁻¹ by
    rw [hs',hr])]
  simp only [mul_inv_rev, hs', mul_assoc]

end Consequences

#print axioms bypass
#print axioms cancel_square
#print axioms recover_hop
#print axioms order_relation
#print axioms trivial_order
#print axioms paired_iff
#print axioms same_order_if_involutive
#print axioms left_frame
#print axioms right_frame
#print axioms right_leaving
#print axioms right_entering
#print axioms right_away
#print axioms order_reflection
#print axioms reflection_square
#print axioms advance
#print axioms eigen_orbit
#print axioms finite_phase
#print axioms binary_phase
#print axioms joint_pair
#print axioms column_order
#print axioms qubit_sign
#print axioms column_kernel
#print axioms compose_dress
#print axioms dressed_route
#print axioms untouched_off_endpoints
#print axioms endpoint_test
#print axioms quiet_hops
#print axioms reflected_factor

end Distinctions.TwoTests
