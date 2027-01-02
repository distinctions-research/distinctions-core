module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

/-!
Gravity XVII. The exact interface is treated separately from any justification
of its physical hypotheses. Permutations act on the left.
-/
namespace Distinctions.TwoMoves
open Equiv
open scoped commutatorElement

variable {I A B : Type*}

/-- Restrict the moves to a reversible set of admissible records. -/
def onAccepted (T : I → Perm A) (ok : A → Prop)
    (stable : ∀ i q, ok (T i q) ↔ ok q) (i : I) : Perm {q // ok q} where
  toFun q := ⟨T i q, (stable i q).mpr q.property⟩
  invFun q := ⟨(T i).symm q, (stable i ((T i).symm q)).mp (by
    rw [Equiv.apply_symm_apply]
    exact q.property)⟩
  left_inv q := Subtype.ext (Equiv.symm_apply_apply (T i) q)
  right_inv q := Subtype.ext (Equiv.apply_symm_apply (T i) q)

/-- A common output with a hidden order has a unique earlier record exactly
when the induced action on the admissible sector is abelian. -/
theorem two_orders_iff (T : I → Perm A) (ok : A → Prop)
    (stable : ∀ i q, ok (T i q) ↔ ok q) :
    (∀ i j q, ok q → (T i).symm ((T j).symm q) = (T j).symm ((T i).symm q)) ↔
    let G := Subgroup.closure (Set.range (onAccepted T ok stable))
    ⁅G,G⁆ = ⊥ := by
  let U := onAccepted T ok stable
  change _ ↔ ⁅Subgroup.closure (Set.range U), Subgroup.closure (Set.range U)⁆ = ⊥
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.centralizer_closure,
    Subgroup.closure_le]
  constructor
  · intro h _ hk
    obtain ⟨i,rfl⟩ := hk
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨j,rfl⟩
    apply inv_injective
    rw [mul_inv_rev, mul_inv_rev]
    apply Perm.ext
    intro q
    exact Subtype.ext (h i j q q.property)
  · intro h i j q hq
    have hh : U i ∈ Subgroup.centralizer (Set.range U) :=
      h (Set.mem_range_self i)
    have e := congrArg Inv.inv
      (Subgroup.mem_centralizer_iff.mp hh (U j) (Set.mem_range_self j))
    rw [mul_inv_rev, mul_inv_rev] at e
    exact congrArg Subtype.val (DFunLike.congr_fun e (⟨q,hq⟩ : {q // ok q}))

section Switch
variable [DecidableEq A]

theorem switch_commutator (u v : Perm A) (h : u * v = v * u) (a b : A) :
    ⁅swap a b * u, v⁆ = swap a b * swap (v a) (v b) := by
  rw [commutatorElement_def, mul_inv_rev, swap_inv, mul_assoc (swap a b) u, h,
      ← mul_assoc, ← mul_assoc, mul_assoc _ u, mul_inv_cancel, mul_one]
  ext x
  simp only [Perm.mul_apply]
  exact congrArg (fun p : Perm A => swap a b (p x)) (Equiv.symm_trans_swap_trans a b v)

/-- A different conjugate of the switch forces every invariant record
to identify the endpoints. This holds even if no action on records is given. -/
theorem endpoint_collapse (u v : Perm A) (h : u * v = v * u) (a b : A)
    (shift : swap (v a) (v b) ≠ swap a b)
    (f : A → B) (fixed : ∀ x, f (⁅swap a b * u,v⁆ x) = f x) : f a = f b := by
  by_contra hab
  have neq : a ≠ b := fun e => hab (congrArg f e)
  rw [switch_commutator u v h] at fixed
  have ha : a = v a ∨ a = v b := by
    apply eq_or_eq_of_swap_apply_ne_self
    intro e
    have z := fixed a
    rw [Perm.mul_apply, e, swap_apply_left] at z
    exact hab z.symm
  have hb : b = v a ∨ b = v b := by
    apply eq_or_eq_of_swap_apply_ne_self
    intro e
    have z := fixed b
    rw [Perm.mul_apply, e, swap_apply_right] at z
    exact hab z
  apply shift
  rcases ha with e|e <;> rcases hb with d|d
  · exact (neq (e.trans d.symm)).elim
  · rw [← e, ← d]
  · rw [← e, ← d, swap_comm]
  · exact (neq (e.trans d.symm)).elim

variable [DecidableEq I]

/-- A switch edits destinations, with all other generators left intact. -/
def edit (T : I → Perm A) (i : I) (a b : A) (j : I) : Perm A :=
  if j = i then swap a b * T j else T j

abbrev groupOf (T : I → Perm A) : Subgroup (Perm A) := Subgroup.closure (Set.range T)

omit [DecidableEq A] [DecidableEq I] in
theorem in_group (T : I → Perm A) (i : I) : T i ∈ groupOf T :=
  Subgroup.subset_closure (Set.mem_range_self i)

theorem undo (T : I → Perm A) (i : I) (a b : A) :
    edit (edit T i a b) i a b = T := by
  funext j
  by_cases h : j = i
  · simp only [edit, ite_eq_left h]
    apply Perm.ext
    intro x
    simp only [Perm.mul_apply, swap_apply_self]
  · simp only [edit, ite_eq_right h]

/-- Every edited word has an original representative for an observable
which identifies the two ends after all original translations. -/
theorem translate_word (T : I → Perm A) (i : I) (a b : A) (f : A → B)
    (same : ∀ g ∈ groupOf T, f (g a) = f (g b))
    (u : Perm A) (hu : u ∈ groupOf (edit T i a b)) :
    ∃ v ∈ groupOf T, ∀ g ∈ groupOf T, ∀ x, f (g (u x)) = f (g (v x)) := by
  induction hu using Subgroup.closure_induction with
  | mem p hp =>
    obtain ⟨j,rfl⟩ := hp
    refine ⟨T j, in_group T j, ?_⟩
    intro g hg x
    unfold edit
    split
    · rw [Perm.mul_apply, swap_apply_def]
      split
      · rename_i e; rw [e]; exact (same g hg).symm
      split
      · rename_i e; rw [e]; exact same g hg
      · rfl
    · rfl
  | one => exact ⟨1, (groupOf T).one_mem, fun _ _ _ => rfl⟩
  | mul p q _ _ ih ik =>
    obtain ⟨u',hu',eu⟩ := ih
    obtain ⟨v',hv',ev⟩ := ik
    refine ⟨u' * v', (groupOf T).mul_mem hu' hv', ?_⟩
    intro g hg x
    exact (eu g hg (q x)).trans (ev (g*u') ((groupOf T).mul_mem hg hu') x)
  | inv p _ ih =>
    obtain ⟨u',hu',eu⟩ := ih
    refine ⟨u'⁻¹, (groupOf T).inv_mem hu', ?_⟩
    intro g hg x
    have e := eu (g*u'⁻¹) ((groupOf T).mul_mem hg ((groupOf T).inv_mem hu')) (p⁻¹ x)
    have k : p (p⁻¹ x) = x := p.apply_symm_apply x
    rw [k, Perm.mul_apply, Perm.mul_apply, show u'⁻¹ (u' (p⁻¹ x)) = p⁻¹ x from
      u'.symm_apply_apply _] at e
    exact e.symm

/-- The pointwise stabilizer of a record. -/
def invisible (f : A → B) : Subgroup (Perm A) where
  carrier := {u | ∀ x, f (u x) = f x}
  one_mem' _ := rfl
  mul_mem' := by
    intro p q hp hq x
    exact (hp (q x)).trans (hq x)
  inv_mem' := by
    intro p hp x
    have e := hp (p⁻¹ x)
    rw [show p (p⁻¹ x) = x from p.apply_symm_apply _] at e
    exact e.symm

/-- Exact characterization of observables fixed under the derived
subgroup after a single switch. No transitivity or finiteness required. -/
theorem switched_observables (T : I → Perm A) (i j : I) (ji : j ≠ i)
    (a b : A) (f : A → B)
    (abelian : ∀ u ∈ groupOf T, ∀ v ∈ groupOf T, u * v = v * u)
    (moved : swap (T j a) (T j b) ≠ swap a b) :
    let H := groupOf (edit T i a b)
    ⁅H,H⁆ ≤ invisible f ↔ ∀ g ∈ groupOf T, f (g a) = f (g b) := by
  let E := edit T i a b
  let H := groupOf E
  change ⁅H,H⁆ ≤ invisible f ↔ _
  constructor
  · intro h
    have us : swap a b * T i ∈ H := by
      have k := in_group E i
      simpa [E, H, edit] using k
    have vj : T j ∈ H := by
      have k := in_group E j
      simpa [H,E,edit,ji] using k
    have hc := Subgroup.commutator_mem_commutator us vj
    have old : ∀ g ∈ groupOf E, f (g a) = f (g b) := by
      intro g hg
      refine endpoint_collapse (T i) (T j) (abelian _ (in_group T i) _ (in_group T j))
        a b moved (fun x => f (g x)) ?_
      intro x
      have cg := (Subgroup.mem_normalizer_iff.mp
        (Subgroup.normalizer_commutator_ge_left H H hg) _).mp hc
      have e := h cg (g x)
      rw [Perm.mul_apply, show g⁻¹ (g x) = x from g.symm_apply_apply _, Perm.mul_apply] at e
      exact e
    intro u hu
    have m : u ∈ groupOf (edit E i a b) := by
      unfold E
      rw [undo]
      exact hu
    obtain ⟨v,hv,e⟩ := translate_word E i a b f old u m
    have z := e 1 (groupOf E).one_mem
    exact (z a).trans ((old v hv).trans (z b).symm)
  · intro same
    apply Subgroup.commutator_le.mpr
    intro p hp q hq
    obtain ⟨u,hu,eu⟩ := translate_word T i a b f same p hp
    obtain ⟨v,hv,ev⟩ := translate_word T i a b f same q hq
    have commute : ∀ x, f ((p*q) x) = f ((q*p) x) := by
      intro x
      have e₁ := (eu 1 (groupOf T).one_mem (q x)).trans (ev u hu x)
      have e₂ := (ev 1 (groupOf T).one_mem (p x)).trans (eu v hv x)
      have c := DFunLike.congr_fun (abelian _ hu _ hv) x
      exact e₁.trans ((congrArg f c).trans e₂.symm)
    intro x
    rw [commutatorElement_def, Perm.mul_apply, Perm.mul_apply (p*q) p⁻¹, commute,
      Perm.mul_apply, show p (p⁻¹ (q⁻¹ x)) = q⁻¹ x from p.apply_symm_apply _,
      show q (q⁻¹ x) = x from q.apply_symm_apply _]


/-- In a transitive commuting cover the surviving records are exactly
those which are periodic under the original translation from a to b. -/
theorem surviving_period (T : I → Perm A) (i j : I) (ji : j ≠ i)
    (a b : A) (f : A → B)
    (abelian : ∀ u ∈ groupOf T, ∀ v ∈ groupOf T, u * v = v * u)
    (moved : swap (T j a) (T j b) ≠ swap a b)
    (trans : ∀ x, ∃ g ∈ groupOf T, g a = x)
    (d : Perm A) (hd : d ∈ groupOf T) (step : d a = b) :
    let H := groupOf (edit T i a b)
    ⁅H,H⁆ ≤ invisible f ↔ Subgroup.zpowers d ≤ invisible f := by
  dsimp only
  have hs := switched_observables T i j ji a b f abelian moved
  dsimp only at hs
  rw [hs, Subgroup.zpowers_le]
  have comm : ∀ g ∈ groupOf T, d (g a) = g b := by
    intro g hg
    rw [← step]
    exact DFunLike.congr_fun (abelian _ hd _ hg) a
  constructor
  · intro h x
    obtain ⟨g,hg,rfl⟩ := trans x
    rw [comm g hg]
    exact (h g hg).symm
  · intro h g hg
    have e := h (g a)
    rw [comm g hg] at e
    exact e.symm

end Switch

def orbitOf (H : Subgroup (Perm A)) (x : A) : Set A :=
  {y | ∃ g ∈ H, g x = y}

theorem orbit_fixed (H : Subgroup (Perm A)) : H ≤ invisible (orbitOf H) := by
  intro u hu x
  ext y
  constructor
  · rintro ⟨g,hg,e⟩
    exact ⟨g*u, H.mul_mem hg hu, e⟩
  · rintro ⟨g,hg,e⟩
    refine ⟨g*u⁻¹,H.mul_mem hg (H.inv_mem hu),?_⟩
    rw [Perm.mul_apply, show u⁻¹ (u x) = x from u.symm_apply_apply _, e]

/-- Counting by a transversal of orbit sets. -/
theorem count_from_period (K G : Subgroup (Perm A)) (d : Perm A) (hd : d ∈ G)
    (abelian : ∀ u ∈ G, ∀ v ∈ G, u * v = v * u)
    (trans : ∀ x y, ∃ g ∈ G, g x = y)
    (same : ∀ f : A → Set A, K ≤ invisible f ↔ Subgroup.zpowers d ≤ invisible f) :
    Nat.card A = Nat.card (Set.range (orbitOf K)) * Nat.card (Subgroup.zpowers d) := by
  classical
  let R := Set.range (orbitOf K)
  let Z := Subgroup.zpowers d
  have zG : Z ≤ G := Subgroup.zpowers_le.mpr hd
  have hz : Z ≤ invisible (orbitOf K) := (same _).mp (orbit_fixed K)
  have hk : K ≤ invisible (orbitOf Z) := (same _).mpr (orbit_fixed Z)
  let r : R → A := fun p => Classical.choose p.property
  have hr (p : R) : orbitOf K (r p) = p.val := Classical.choose_spec p.property
  let F : R × Z → A := fun t => (t.2.val) (r t.1)
  have base (t : R × Z) : orbitOf K (F t) = t.1.val :=
    (hz t.2.property (r t.1)).trans (hr t.1)
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨p,g⟩ ⟨q,h⟩ eq
      have pq : p = q := Subtype.ext
        ((base (p,g)).symm.trans ((congrArg _ eq).trans (base (q,h))))
      subst q
      refine Prod.ext rfl ?_
      apply Subtype.ext
      apply Perm.ext
      intro x
      obtain ⟨u,hu,rfl⟩ := trans (r p) x
      calc
        _ = u (g.val (r p)) := DFunLike.congr_fun (abelian _ (zG g.property) u hu) _
        _ = u (h.val (r p)) := congrArg u eq
        _ = _ := DFunLike.congr_fun (abelian _ hu _ (zG h.property)) _
    · intro x
      let p : R := ⟨orbitOf K x,x,rfl⟩
      have hx : x ∈ orbitOf K (r p) := by
        rw [hr p]
        exact ⟨1, K.one_mem, rfl⟩
      obtain ⟨g,hg,e⟩ := hx
      have hy : x ∈ orbitOf Z (r p) := by
        rw [← hk hg (r p), e]
        exact ⟨1, Z.one_mem, rfl⟩
      obtain ⟨h,hh,eh⟩ := hy
      exact ⟨(p,⟨h,hh⟩),eh⟩
  exact (Nat.card_congr (Equiv.ofBijective F bij).symm).trans (Nat.card_prod _ _)

#print axioms two_orders_iff
#print axioms switch_commutator
#print axioms endpoint_collapse
#print axioms switched_observables
#print axioms surviving_period
#print axioms count_from_period


/-- Exact count after switching two destinations on one generator.
The old commuting action is transitive and an untouched generator
moves the switched unordered pair. Divide by the order for finite A. -/
theorem one_switch_count [DecidableEq A] [DecidableEq I] [Finite A]
    (T : I → Perm A) (i j : I) (ji : j ≠ i) (a b : A)
    (abelian : ∀ u ∈ groupOf T, ∀ v ∈ groupOf T, u * v = v * u)
    (moved : swap (T j a) (T j b) ≠ swap a b)
    (trans : ∀ x y, ∃ g ∈ groupOf T, g x = y)
    (d : Perm A) (hd : d ∈ groupOf T) (step : d a = b) :
    let H := groupOf (edit T i a b)
    Nat.card (Set.range (orbitOf ⁅H,H⁆)) = Nat.card A / orderOf d := by
  let H := groupOf (edit T i a b)
  have h := count_from_period ⁅H,H⁆ (groupOf T) d hd abelian trans
    (fun f => surviving_period T i j ji a b f abelian moved (trans a) d hd step)
  rw [Nat.card_zpowers] at h
  exact (Nat.div_eq_of_eq_mul_left (orderOf_pos d) h).symm

#print axioms one_switch_count

end Distinctions.TwoMoves
