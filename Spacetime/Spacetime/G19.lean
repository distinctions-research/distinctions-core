module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

/-!
Gravity XIX. Conjugated steps, reachable pairs and commutator fibers.
The directed pair relation is the union over all conjugates of the
given movements under the group that they generate.
-/
namespace Distinctions.ReturnWidth
open Equiv
open scoped commutatorElement

variable {I X G : Type*}

section Generation
variable [Group G] (T : I → G)

abbrev moves : Subgroup G := Subgroup.closure (Set.range T)
abbrev derived : Subgroup G := ⁅moves T, moves T⁆

def directions : Set G :=
  {u | ∃ g ∈ moves T, ∃ i, g * T i * g⁻¹ = u}

def witnesses : Set G :=
  {u | ∃ a ∈ directions T, ∃ b ∈ directions T, ⁅a,b⁆ = u}

theorem move_mem (i : I) : T i ∈ moves T :=
  Subgroup.subset_closure (Set.mem_range_self i)

theorem original_direction (i : I) : T i ∈ directions T :=
  ⟨1, (moves T).one_mem, i, by simp⟩

theorem directions_le : directions T ⊆ (moves T : Set G) := by
  rintro _ ⟨g,hg,i,rfl⟩
  exact (moves T).mul_mem ((moves T).mul_mem hg (move_mem T i)) ((moves T).inv_mem hg)

theorem rotate_direction {u g : G} (hg : g ∈ moves T) (hu : u ∈ directions T) :
    g * u * g⁻¹ ∈ directions T := by
  obtain ⟨k,hk,i,rfl⟩ := hu
  exact ⟨g*k, (moves T).mul_mem hg hk, i, by simp [mul_assoc]⟩

theorem rotate_witness {v g : G} (hg : g ∈ moves T) (hv : v ∈ witnesses T) :
    g * v * g⁻¹ ∈ witnesses T := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hv
  exact ⟨_,rotate_direction T hg ha,_,rotate_direction T hg hb,
    (conjugate_commutatorElement a b g).symm⟩

theorem rotate_subgroup {v g : G} (hg : g ∈ moves T)
    (hv : v ∈ Subgroup.closure (witnesses T)) :
    g * v * g⁻¹ ∈ Subgroup.closure (witnesses T) := by
  change MulAut.conj g v ∈ _
  induction hv using Subgroup.closure_induction with
  | mem u hu => exact Subgroup.subset_closure (rotate_witness T hg hu)
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul u v _ _ h k => rw [map_mul]; exact Subgroup.mul_mem _ h k
  | inv u _ h => rw [map_inv]; exact Subgroup.inv_mem _ h

theorem extend_left {v : G}
    (start : ∀ i, ⁅T i,v⁆ ∈ Subgroup.closure (witnesses T))
    {u : G} (hu : u ∈ moves T) :
    ⁅u,v⁆ ∈ Subgroup.closure (witnesses T) := by
  induction hu using Subgroup.closure_induction with
  | mem u hu => obtain ⟨i,rfl⟩ := hu; exact start i
  | one => rw [commutatorElement_one_left]; exact Subgroup.one_mem _
  | mul a b ha _ p q =>
    rw [commutatorElement_mul_left_eq_conj_mul]
    exact Subgroup.mul_mem _ (rotate_subgroup T ha q) p
  | inv a ha p =>
    rw [commutatorElement_inv_left, ← commutatorElement_inv]
    simpa only [inv_inv] using
      rotate_subgroup T ((moves T).inv_mem ha) ((Subgroup.closure (witnesses T)).inv_mem p)

/-- The finite-radius witness graph has exactly the derived-group orbits. -/
theorem local_generation : Subgroup.closure (witnesses T) = derived T := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact Subgroup.commutator_mem_commutator (directions_le T ha) (directions_le T hb)
  · apply Subgroup.commutator_le.mpr
    intro a ha b hb
    apply extend_left T _ ha
    intro i
    rw [← commutatorElement_inv]
    apply Subgroup.inv_mem
    apply extend_left T _ hb
    intro j
    exact Subgroup.subset_closure ⟨_,original_direction T j,_,original_direction T i,rfl⟩

end Generation

section Geometry
variable (T : I → Perm X)

def imageAt (S : Set (Perm X)) (x : X) : Set X := {y | ∃ a ∈ S, a x = y}
abbrev omega (x : X) := imageAt (directions T) x
abbrev fiber (x : X) := imageAt (derived T : Set (Perm X)) x
def transitive : Prop := ∀ x y : X, ∃ g ∈ moves T, g x = y
def stable (S : Set (Perm X)) : Prop :=
  ∀ ⦃g : Perm X⦄, g ∈ moves T → ∀ ⦃u⦄, u ∈ S → g * u * g⁻¹ ∈ S

theorem stable_derived : stable T (derived T : Set (Perm X)) := by
  intro g hg u hu
  exact (Subgroup.mem_normalizer_iff.mp
    (Subgroup.normalizer_commutator_ge_left (moves T) (moves T) hg) u).mp hu

theorem stable_directions : stable T (directions T) := by
  intro g hg u hu
  exact rotate_direction T hg hu

theorem transport {S : Set (Perm X)} (hs : stable T S) {g : Perm X}
    (hg : g ∈ moves T) {x y : X} (hy : y ∈ imageAt S x) :
    g y ∈ imageAt S (g x) := by
  obtain ⟨p,hp,rfl⟩ := hy
  refine ⟨_,hs hg hp,?_⟩
  rw [Perm.mul_apply, show g⁻¹ (g x) = x from g.symm_apply_apply _, Perm.mul_apply]

def imageEquiv {S : Set (Perm X)} (hs : stable T S) {g : Perm X}
    (hg : g ∈ moves T) (x : X) : imageAt S x ≃ imageAt S (g x) where
  toFun y := ⟨g y.val, transport T hs hg y.property⟩
  invFun y := ⟨g⁻¹ y.val, by
    have h := transport T hs ((moves T).inv_mem hg) y.property
    rw [show g⁻¹ (g x) = x from g.symm_apply_apply _] at h
    exact h⟩
  left_inv y := Subtype.ext (g.symm_apply_apply y.val)
  right_inv y := Subtype.ext (g.apply_symm_apply y.val)

theorem equal_fiber (ht : transitive T) (x y : X) :
    Nat.card (fiber T x) = Nat.card (fiber T y) := by
  obtain ⟨g,hg,rfl⟩ := ht x y
  exact Nat.card_congr (imageEquiv T (stable_derived T) hg x)

theorem equal_width (ht : transitive T) (x y : X) :
    Nat.card (omega T x) = Nat.card (omega T y) := by
  obtain ⟨g,hg,rfl⟩ := ht x y
  exact Nat.card_congr (imageEquiv T (stable_directions T) hg x)

def reachable : Set (X × X) := {z | ∃ g ∈ moves T, ∃ i : I, ∃ x : X, (g x,g (T i x)) = z}

theorem reachable_iff (x y : X) : (x,y) ∈ reachable T ↔ y ∈ omega T x := by
  constructor
  · rintro ⟨g,hg,i,z,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact transport T (stable_directions T) hg ⟨_,original_direction T i,rfl⟩
  · rintro ⟨_,⟨g,hg,i,rfl⟩,rfl⟩
    refine ⟨g,hg,i,g⁻¹ x,?_⟩
    rw [Perm.mul_apply,Perm.mul_apply,show g (g⁻¹ x) = x from g.apply_symm_apply _]

theorem pair_count (ht : transitive T) (x : X) :
    Nat.card (reachable T) = Nat.card X * Nat.card (omega T x) := by
  classical
  have he : ∀ y : X, Nonempty (omega T y ≃ omega T x) := by
    intro y
    obtain ⟨g,hg,rfl⟩ := ht x y
    exact ⟨(imageEquiv T (stable_directions T) hg x).symm⟩
  let e : ∀ y, omega T y ≃ omega T x := fun y => Classical.choice (he y)
  let f : reachable T ≃ X × omega T x :=
    { toFun := fun p => (p.val.1, e _ ⟨p.val.2, (reachable_iff T _ _).mp p.property⟩)
      invFun := fun p => ⟨(p.1, ((e p.1).symm p.2).val), (reachable_iff T _ _).mpr
        ((e p.1).symm p.2).property⟩
      left_inv := by rintro ⟨⟨a,b⟩,h⟩; simp
      right_inv := by rintro ⟨a,b⟩; simp }
  rw [Nat.card_congr f, Nat.card_prod]

theorem width_bound [Finite X] [Finite I] (x : X) :
    Nat.card (omega T x) ≤ Nat.card I * Nat.card (fiber T x) := by
  have h : ∀ y : omega T x, ∃ i, (T i)⁻¹ y.val ∈ fiber T x := by
    rintro ⟨_,_,⟨g,hg,i,rfl⟩,rfl⟩
    refine ⟨i,?_⟩
    have hy : (g * T i * g⁻¹) x ∈ fiber T (T i x) := by
      refine ⟨_,Subgroup.commutator_mem_commutator hg (move_mem T i),?_⟩
      rw [commutatorElement_def, Perm.mul_apply,
        show (T i)⁻¹ (T i x) = x from (T i).symm_apply_apply _]
    have hz := transport T (stable_derived T) ((moves T).inv_mem (move_mem T i)) hy
    rw [show (T i)⁻¹ (T i x) = x from (T i).symm_apply_apply _] at hz
    exact hz
  choose f hf using h
  let F : omega T x → I × fiber T x := fun y => (f y,⟨_,hf y⟩)
  let back : I × fiber T x → X := fun p => T p.1 p.2.val
  have recover (y : omega T x) : back (F y) = y.val := (T (f y)).apply_symm_apply _
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective F
  intro y z he
  apply Subtype.ext
  rw [← recover y, ← recover z, he]

def near (x y : X) : Prop := y ∈ omega T x ∨ x ∈ omega T y
def link (x y : X) : Prop := y ∈ imageAt (witnesses T) x

theorem link_symm {x y : X} (h : link T x y) : link T y x := by
  obtain ⟨u,⟨a,ha,b,hb,rfl⟩,rfl⟩ := h
  exact ⟨_,⟨b,hb,a,ha, (commutatorElement_inv a b).symm⟩,(⁅a,b⁆).symm_apply_apply _⟩

theorem link_four {x y : X} (h : link T x y) :
    ∃ p q r : X, near T x p ∧ near T p q ∧ near T q r ∧ near T r y := by
  obtain ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩ := h
  refine ⟨b⁻¹ x,a⁻¹ (b⁻¹ x),b (a⁻¹ (b⁻¹ x)),?_,?_,?_,?_⟩
  · exact Or.inr ⟨_,hb,b.apply_symm_apply _⟩
  · exact Or.inr ⟨_,ha,a.apply_symm_apply _⟩
  · exact Or.inl ⟨_,hb,rfl⟩
  · exact Or.inl ⟨_,ha,by simp only [commutatorElement_def,Perm.mul_apply]⟩

theorem link_component (x y : X) :
    Relation.ReflTransGen (link T) x y ↔ y ∈ fiber T x := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨1, (derived T).one_mem,rfl⟩
    | tail _ h ih =>
      obtain ⟨a,ha,rfl⟩ := ih
      obtain ⟨b,hb,rfl⟩ := h
      have h' : b ∈ derived T := local_generation T ▸ Subgroup.subset_closure hb
      exact ⟨_,(derived T).mul_mem h' ha,Perm.mul_apply b a x⟩
  · rintro ⟨u,hu,rfl⟩
    change u ∈ derived T at hu
    rw [← local_generation T] at hu
    induction hu using Subgroup.closure_induction generalizing x with
    | mem a ha => exact .single ⟨_,ha,rfl⟩
    | one => exact .refl
    | mul a b _ _ p q => exact (q x).trans (p (b x))
    | inv a _ p =>
      have h := p (a⁻¹ x)
      rw [show a (a⁻¹ x) = x from a.apply_symm_apply _] at h
      let : Std.Symm (link T) := ⟨fun _ _ => link_symm T⟩
      exact Relation.ReflTransGen.stdSymm.symm _ _ h

/-- Radius at most n in the original, undirected generator graph.
The start case allows any unused budget. -/
inductive Ball (x : X) : ℕ → X → Prop
  | start (n : ℕ) : Ball x n x
  | step {n : ℕ} {y : X} (h : Ball x n y) (i : I) (e : ℤ) (he : e.natAbs ≤ 1) :
      Ball x (n+1) ((T i ^ e) y)

abbrev liftStep (i : I) : moves T := ⟨T i,move_mem T i⟩

variable [Fintype I]

def position (c : I → ℤ) : Group.Abelianization (moves T) :=
  ∏ i, Group.Abelianization.of (liftStep T i) ^ c i

theorem abelian_walk {n : ℕ} {x y : X} (h : Ball T x n y) :
    ∃ (g : moves T) (c : I → ℤ), g.val x = y ∧ (∀ i, (c i).natAbs ≤ n) ∧
      Group.Abelianization.of g = position T c := by
  classical
  induction h with
  | start n =>
    refine ⟨1,fun _ => 0,rfl,by simp,by simp [position]⟩
  | step h i e he ih =>
    obtain ⟨g,c,rfl,hc,hg⟩ := ih
    refine ⟨liftStep T i ^ e * g,fun j => (if i = j then e else 0) + c j,?_,?_,?_⟩
    · rw [Subgroup.coe_mul, Subgroup.coe_zpow,Perm.mul_apply]
    · intro j
      apply (Int.natAbs_add_le _ _).trans
      have h' := hc j
      split <;> omega
    · rw [map_mul,map_zpow,hg]
      unfold position
      simp only [zpow_add,Finset.prod_mul_distrib]
      congr 1
      simp

omit [Fintype I] in
/-- Equal projected displacement leaves a discrepancy in the commutator fiber. -/
theorem residual (x : X) {g r : moves T} (h : Group.Abelianization.of g = Group.Abelianization.of r) :
    r.val⁻¹ (g.val x) ∈ fiber T x := by
  have hm : r⁻¹ * g ∈ commutator (moves T) := by
    rw [← Group.Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]
  have hd : (r⁻¹ * g).val ∈ derived T := by
    unfold derived
    rw [← Subgroup.map_subtype_commutator]
    exact ⟨_,hm,rfl⟩
  exact ⟨_,hd,rfl⟩

theorem growth [Finite X] (x : X) (n : ℕ) :
    Nat.card {y // Ball T x n y} ≤ (2*n+1) ^ Nat.card I * Nat.card (fiber T x) := by
  classical
  let Y := {y // Ball T x n y}
  choose g c hg hc hp using fun y : Y => abelian_walk T y.property
  let rep : Y → moves T := fun y =>
    Function.invFun (Group.Abelianization.of : moves T → _) (position T (c y))
  have hr (y : Y) : Group.Abelianization.of (g y) = Group.Abelianization.of (rep y) := by
    rw [hp y]
    exact (Function.invFun_eq ⟨g y,hp y⟩).symm
  let code : Y → I → Fin (2*n+1) := fun y i =>
    ⟨(c y i + n).toNat,by have := hc y i; omega⟩
  let rem : Y → fiber T x := fun y => ⟨_,residual T x (hr y)⟩
  let F : Y → (I → Fin (2*n+1)) × fiber T x := fun y => (code y,rem y)
  have hi : Function.Injective F := by
    intro y z he
    obtain ⟨he1,he2⟩ := Prod.mk.inj he
    have hcz : c y = c z := by
      funext i
      have hy := hc y i
      have hz := hc z i
      have h := congrArg Fin.val (congrFun he1 i)
      dsimp [code] at h
      omega
    have hrep : rep y = rep z := by simp only [rep,hcz]
    have hrem := congrArg Subtype.val he2
    change (rep y).val⁻¹ ((g y).val x) = (rep z).val⁻¹ ((g z).val x) at hrem
    rw [hrep,hg,hg] at hrem
    exact Subtype.ext (((rep z).val⁻¹).injective hrem)
  have hb := Nat.card_le_card_of_injective F hi
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin] at hb
  exact hb

theorem cubic {T : Fin 3 → Perm X} [Finite X] (x : X) (n b : ℕ)
    (hb : Nat.card (fiber T x) ≤ b) :
    Nat.card {y // Ball T x n y} ≤ (2*n+1)^3 * b := by
  have hg := growth T x n
  rw [Nat.card_fin] at hg
  exact hg.trans (Nat.mul_le_mul_left _ hb)

end Geometry

section Valence
variable (T : I → Perm X)

theorem inv_le : moves (fun i => (T i)⁻¹) ≤ moves T := by
  rw [moves,Subgroup.closure_le]
  rintro _ ⟨i,rfl⟩
  exact (moves T).inv_mem (move_mem T i)

theorem inv_moves : moves (fun i => (T i)⁻¹) = moves T := by
  apply le_antisymm (inv_le T)
  simpa only [inv_inv] using inv_le (fun i => (T i)⁻¹)

theorem reversed (x y : X) :
    y ∈ omega (fun i => (T i)⁻¹) x ↔ x ∈ omega T y := by
  rw [← reachable_iff,← reachable_iff]
  unfold reachable
  rw [inv_moves]
  constructor
  · rintro ⟨g,hg,i,z,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨g,hg,i,(T i)⁻¹ z,by rw [show T i ((T i)⁻¹ z) = z from (T i).apply_symm_apply _]⟩
  · rintro ⟨g,hg,i,z,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨g,hg,i,T i z,by rw [show (T i)⁻¹ (T i z) = z from (T i).symm_apply_apply _]⟩

theorem out_in [Finite X] (ht : transitive T) (x : X) :
    Nat.card (omega (fun i => (T i)⁻¹) x) = Nat.card (omega T x) := by
  let S := fun i => (T i)⁻¹
  have hs : transitive S := by
    unfold transitive S
    rw [inv_moves]
    exact ht
  have swap (z : X × X) : z ∈ reachable S ↔ z.swap ∈ reachable T := by
    obtain ⟨x,y⟩ := z
    exact (reachable_iff S x y).trans ((reversed T x y).trans (reachable_iff T y x).symm)
  let e : reachable S ≃ reachable T :=
    { toFun := fun z => ⟨z.val.swap, (swap z.val).mp z.property⟩
      invFun := fun z => ⟨z.val.swap, (swap z.val.swap).mpr z.property⟩
      left_inv := by rintro ⟨⟨a,b⟩,h⟩; rfl
      right_inv := by rintro ⟨⟨a,b⟩,h⟩; rfl }
  have h := Nat.card_congr e
  rw [pair_count S hs x,pair_count T ht x] at h
  have : Nonempty X := ⟨x⟩
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h

theorem valence [Finite X] (ht : transitive T) (x : X) :
    Nat.card {y // near T x y} ≤ 2 * Nat.card (omega T x) := by
  have eq : {y | near T x y} = omega T x ∪ omega (fun i => (T i)⁻¹) x := by
    ext y
    exact or_congr Iff.rfl (reversed T x y).symm
  change Nat.card ({y | near T x y} : Set X) ≤ _
  rw [Nat.card_coe_set_eq {y | near T x y},eq,two_mul]
  have h := Set.ncard_union_le (omega T x) (omega (fun i => (T i)⁻¹) x)
  rw [← Nat.card_coe_set_eq (omega T x),← Nat.card_coe_set_eq (omega (fun i => (T i)⁻¹) x),
    out_in T ht x] at h
  exact h

end Valence

section Contact
variable (T : I → Perm X)

theorem near_automorphism {g : Perm X} (hg : g ∈ moves T) (x y : X) :
    near T (g x) (g y) ↔ near T x y := by
  have f {u : Perm X} (hu : u ∈ moves T) {p q : X} (h : near T p q) : near T (u p) (u q) :=
    h.imp (transport T (stable_directions T) hu) (transport T (stable_directions T) hu)
  refine ⟨fun h => ?_,f hg⟩
  have h' := f ((moves T).inv_mem hg) h
  rw [show g⁻¹ (g x) = x from g.symm_apply_apply _,show g⁻¹ (g y) = y from g.symm_apply_apply _] at h'
  exact h'

theorem near_connected (ht : transitive T) (x y : X) : Relation.ReflTransGen (near T) x y := by
  obtain ⟨g,hg,rfl⟩ := ht x y
  induction hg using Subgroup.closure_induction generalizing x with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    exact .single (Or.inl ⟨_,original_direction T i,rfl⟩)
  | one => exact .refl
  | mul a b _ _ p q => exact (q x).trans (p (b x))
  | inv a _ p =>
    have h := p (a⁻¹ x)
    rw [show a (a⁻¹ x) = x from a.apply_symm_apply _] at h
    let : Std.Symm (near T) := ⟨fun _ _ h => Or.symm h⟩
    exact Relation.ReflTransGen.stdSymm.symm _ _ h

/-- Keep the full motion group, even for contacts of just one type. -/
def contacts (i : I) : Set (X × X) :=
  {z | ∃ g ∈ moves T, ∃ x : X, (g x,g (T i x)) = z}

theorem pair_upper [Fintype I] [Finite X] :
    Nat.card (reachable T) ≤ ∑ i, Nat.card (contacts T i) := by
  let f : (Σ i, contacts T i) → reachable T := fun p => ⟨p.2.val, by
    obtain ⟨g,hg,x,hx⟩ := p.2.property
    exact ⟨g,hg,p.1,x,hx⟩⟩
  have hs : Function.Surjective f := by
    rintro ⟨_,g,hg,i,x,rfl⟩
    exact ⟨⟨i,⟨_,g,hg,x,rfl⟩⟩,rfl⟩
  rw [← Nat.card_sigma]
  exact Nat.card_le_card_of_surjective f hs

theorem contact_degree [Fintype I] [Finite X] (ht : transitive T) (x : X) (w : ℕ)
    (hw : ∑ i, Nat.card (contacts T i) ≤ Nat.card X * w) :
    Nat.card {y // near T x y} ≤ 2*w := by
  have h := (pair_upper T).trans hw
  rw [pair_count T ht x] at h
  have : Nonempty X := ⟨x⟩
  exact (valence T ht x).trans (Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_left h Nat.card_pos))

theorem single_contact_upper [Finite X] (ht : transitive T) (base : X) (i : I) :
    Nat.card (contacts T i) ≤ Nat.card X * Nat.card (fiber T base) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  have h (p : contacts T i) : (T i)⁻¹ p.val.2 ∈ fiber T p.val.1 := by
    obtain ⟨_,g,hg,z,rfl⟩ := p
    have hy : g (T i z) ∈ fiber T (T i (g z)) := by
      refine ⟨_,Subgroup.commutator_mem_commutator hg (move_mem T i),?_⟩
      rw [commutatorElement_def, Perm.mul_apply,
        show (T i)⁻¹ (T i (g z)) = g z from (T i).symm_apply_apply _,
        Perm.mul_apply,show g⁻¹ (g z) = z from g.symm_apply_apply _,Perm.mul_apply]
    have hz := transport T (stable_derived T) ((moves T).inv_mem (move_mem T i)) hy
    rw [show (T i)⁻¹ (T i (g z)) = g z from (T i).symm_apply_apply _] at hz
    exact hz
  let f : contacts T i → Σ x, fiber T x := fun p => ⟨p.val.1,⟨_,h p⟩⟩
  let recover : (Σ x, fiber T x) → X × X := fun p => (p.1,T i p.2.val)
  have hf (p : contacts T i) : recover (f p) = p.val :=
    Prod.ext rfl ((T i).apply_symm_apply _)
  have hi : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    rw [← hf p,← hf q,he]
  have hh := Nat.card_le_card_of_injective f hi
  rw [Nat.card_sigma] at hh
  apply hh.trans
  have eq (x : X) := equal_fiber T ht x base
  simp only [eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card (α := X), le_refl]

end Contact

#print axioms local_generation
#print axioms equal_fiber
#print axioms equal_width
#print axioms reachable_iff
#print axioms pair_count
#print axioms width_bound
#print axioms link_symm
#print axioms link_four
#print axioms link_component
#print axioms near_automorphism
#print axioms near_connected
#print axioms pair_upper
#print axioms single_contact_upper
#print axioms valence
#print axioms contact_degree
#print axioms abelian_walk
#print axioms residual
#print axioms growth
#print axioms cubic

end Distinctions.ReturnWidth
