module

public import Distinctions.Observer.WitnessAccessCoefficients
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

/-!
# A wrong sign is visible on a product input

One commuting block family suffices. Restrict the blocks to the minus
space, find a common eigenvector there and take a single column of its
coordinates. No orthogonal decomposition is required.
-/
namespace Distinctions.Observer.WitnessAccess.Resident
open Module.End
noncomputable section
variable {K V I : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem joint (F : I → Module.End K V) (comm : ∀ i j, Commute (F i) (F j))
    (s : Finset I) (U : Submodule K V) (live : U ≠ ⊥)
    (stable : ∀ i x, x ∈ U → F i x ∈ U) :
    ∃ x ∈ U, x ≠ 0 ∧ ∀ i ∈ s, ∃ k : K, F i x = k • x := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨x,h,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
    exact ⟨x,h,n,by simp⟩
  | @insert i s _ ih =>
    letI : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr live
    obtain ⟨k,hk⟩ := Module.End.exists_eigenvalue ((F i).restrict (stable i))
    obtain ⟨u,e⟩ := hk.exists_hasEigenvector
    let W := U ⊓ eigenspace (F i) k
    have nz : W ≠ ⊥ := by
      intro bad
      have mem : (u : V) ∈ W :=
        ⟨u.2,mem_eigenspace_iff.mpr (congrArg Subtype.val e.apply_eq_smul)⟩
      rw [bad] at mem
      exact e.2 (Subtype.ext (Submodule.mem_bot K |>.mp mem))
    have inv : ∀ j x, x ∈ W → F j x ∈ W := by
      intro j x h
      refine ⟨stable _ _ h.1,mem_eigenspace_iff.mpr ?_⟩
      rw [show F i (F j x) = F j (F i x) from congrArg (fun f : Module.End K V => f x)
        (comm i j).eq, mem_eigenspace_iff.mp h.2, map_smul]
    obtain ⟨x,h,n,t⟩ := ih W nz inv
    refine ⟨x,h.1,n,fun j m => ?_⟩
    rcases Finset.mem_insert.mp m with rfl|m
    · exact ⟨k,mem_eigenspace_iff.mp h.2⟩
    · exact t j m

variable {B : Type} [Fintype B] [DecidableEq B]

def act (D : Matrix B B (Module.End K V)) : Module.End K (B → V) where
  toFun x i := ∑ j, D i j (x j)
  map_add' x y := by ext i; simp [Finset.sum_add_distrib]
  map_smul' r x := by ext i; simp [Finset.smul_sum]

omit [IsAlgClosed K] [FiniteDimensional K V] [DecidableEq B] in
theorem act_mul (D E : Matrix B B (Module.End K V)) (x : B → V) :
    act (D * E) x = act D (act E x) := by
  ext i
  simp [act,Matrix.mul_apply,LinearMap.sum_apply,map_sum]
  exact Finset.sum_comm

omit [IsAlgClosed K] [FiniteDimensional K V] in
theorem act_one (x : B → V) : act (1 : Matrix B B (Module.End K V)) x = x := by
  ext i
  change ∑ j, (1 : Matrix B B (Module.End K V)) i j (x j) = x i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Matrix.one_apply, Ne.symm h]
  · simp

omit [IsAlgClosed K] [FiniteDimensional K V] in
theorem act_faithful (D : Matrix B B (Module.End K V)) (h : ∀ x, act D x = x) :
    D = 1 := by
  ext i j x
  have e := congrFun ((h (Pi.single j x)).trans (act_one (K := K) (Pi.single j x)).symm) i
  have entry (A : Matrix B B (Module.End K V)) :
      act A (Pi.single j x) i = A i j x := by
    change ∑ z, A i z ((Pi.single j x : B → V) z) = _
    rw [Finset.sum_eq_single j]
    · simp
    · intro z _ h
      simp [Pi.single_eq_of_ne h]
    · simp
  exact (entry D).symm.trans (e.trans (entry 1))

def simultaneous (F : Module.End K V) : Module.End K (B → V) where
  toFun x i := F (x i)
  map_add' x y := by ext i; simp
  map_smul' k x := by ext i; simp

omit [DecidableEq B] in
theorem common_vector (D : Matrix B B (Module.End K V)) (a : K)
    (comm : ∀ i j k l, Commute (D i j) (D k l)) (live : eigenspace (act D) a ≠ ⊥) :
    ∃ x : B → V, x ≠ 0 ∧ act D x = a • x ∧
      ∀ i j, ∃ k : K, ∀ b, D i j (x b) = k • x b := by
  let U := eigenspace (act D) a
  let F := fun ij : B × B => simultaneous (B := B) (D ij.1 ij.2)
  have pair (i j k l : B) (x : V) : D i j (D k l x) = D k l (D i j x) :=
    congrArg (fun f : Module.End K V => f x) (comm i j k l).eq
  have com (i j : B × B) : Commute (F i) (F j) := by
    show F i * F j = F j * F i
    ext x b
    exact pair _ _ _ _ _
  have inv (i : B × B) (x : B → V) (h : x ∈ U) : F i x ∈ U := by
    have e : act D (F i x) = F i (act D x) := by
      ext b
      change ∑ j, D b j (D i.1 i.2 (x j)) = D i.1 i.2 (∑ j, D b j (x j))
      rw [map_sum]
      exact Finset.sum_congr rfl fun _ _ => pair _ _ _ _ _
    rw [mem_eigenspace_iff, e, mem_eigenspace_iff.mp h, map_smul]
  obtain ⟨x,h,n,t⟩ := joint F com Finset.univ U live inv
  refine ⟨x,n,mem_eigenspace_iff.mp h,fun i j => ?_⟩
  obtain ⟨k,e⟩ := t (i,j) (Finset.mem_univ _)
  exact ⟨k,fun b => congrFun e b⟩

variable [Fintype I]

omit [DecidableEq B] in
/-- Every eigenvalue admits a product eigenvector. -/
theorem product_spectrum (D : Matrix B B (Module.End K (I → K))) (a : K)
    (comm : ∀ i j k l, Commute (D i j) (D k l)) (live : eigenspace (act D) a ≠ ⊥) :
    ∃ (v : B → K) (w : I → K), v ≠ 0 ∧ w ≠ 0 ∧
      act D (fun j => v j • w) = a • (fun j => v j • w) := by
  obtain ⟨x,n,h,t⟩ := common_vector D a comm live
  obtain ⟨r,hr⟩ := Function.ne_iff.mp n
  obtain ⟨s,hs⟩ := Function.ne_iff.mp hr
  choose k hk using t
  let v := fun j => x j s
  have eig (i : B) : ∑ j, k i j * v j = a * v i := by
    have e := congrFun (congrFun h i) s
    change (∑ j, D i j (x j)) s = a * x i s at e
    simpa only [hk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using e
  refine ⟨v,x r,fun e => hs (congrFun e r),hr,?_⟩
  funext i
  change ∑ j, D i j (v j • x r) = a • v i • x r
  simp_rw [map_smul, hk, smul_smul, mul_comm (v _)]
  rw [← Finset.sum_smul, eig]

/-- One commuting family of blocks makes a nonidentity involution
detectable on an independent input. -/
theorem wrong_product (D : Matrix B B (Module.End K (I → K))) (sq : D*D = 1)
    (comm : ∀ i j k l, Commute (D i j) (D k l)) (bad : D ≠ 1) :
    ∃ (v : B → K) (w : I → K), v ≠ 0 ∧ w ≠ 0 ∧
      act D (fun j => v j • w) = -(fun j => v j • w) := by
  have live : eigenspace (act D) (-1) ≠ ⊥ := by
    intro dead
    apply bad
    apply act_faithful
    intro x
    have hx : act D x - x ∈ eigenspace (act D) (-1) := by
      rw [mem_eigenspace_iff, map_sub, ← act_mul, sq, act_one, neg_one_smul, neg_sub]
    rw [dead] at hx
    exact sub_eq_zero.mp ((Submodule.mem_bot K).mp hx)
  simpa only [neg_one_smul] using product_spectrum D (-1) comm live

end
end Distinctions.Observer.WitnessAccess.Resident
