module

public import Spacetime.ChoiRows
public import Spacetime.Switches

/-!
# A common work probe for phase gates with shared sites

The reference probe is constructed from the phases and one simultaneous
flip. The proof uses an arbitrary isometric processor acting on work and
a pure program, with no access to the reference.
-/

@[expose] public section
noncomputable section
namespace ForestProbe
open scoped ComplexInnerProductSpace TensorProduct
open TensorProduct Distinctions.Recursion.C12 Switches

variable {S W : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {Z : Type} [Fintype Z]

/-- Specify an isometry by its action on an orthonormal basis. -/
def lift (b : OrthonormalBasis Z ℂ S) (v : Z → S) (hv : Orthonormal ℂ v) :
    S →ₗᵢ[ℂ] S where
  toLinearMap := b.toBasis.constr ℂ v
  norm_map' x := by
    let L := b.toBasis.constr ℂ v
    have t (i) : L (b i) = v i := b.toBasis.constr_basis ℂ v i
    have h : ⟪L x,L x⟫ = ⟪x,x⟫ := by
      conv =>
        enter [1]
        rw [← b.sum_repr' x]
      conv =>
        enter [2]
        rw [← b.sum_repr' x]
      simp only [map_sum, map_smul,t, hv.inner_sum,b.orthonormal.inner_sum]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have hh : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

theorem lift_basis (b : OrthonormalBasis Z ℂ S) (v : Z → S) (hv : Orthonormal ℂ v) (i : Z) :
    lift b v hv (b i) = v i := b.toBasis.constr_basis ℂ v i

theorem signs (b : OrthonormalBasis Z ℂ S) (f : Z ≃ Z) (p : Z → Bit) :
    Orthonormal ℂ (fun z => sign (p z) • b (f z)) := by
  constructor
  · intro z
    rw [norm_smul,b.orthonormal.norm_eq_one]
    unfold sign
    split <;> simp
  · intro i j h
    rw [inner_smul_left, inner_smul_right,b.orthonormal.2 (f.injective.ne h),mul_zero,mul_zero]

def signed (b : OrthonormalBasis Z ℂ S) (f : Z ≃ Z) (p : Z → Bit) :=
  lift b _ (signs b f p)

theorem signed_basis (b : OrthonormalBasis Z ℂ S) (f : Z ≃ Z) (p : Z → Bit) (z) :
    signed b f p (b z) = sign (p z) • b (f z) := lift_basis ..

def state (b : OrthonormalBasis Z ℂ S) (w : OrthonormalBasis Z ℂ W)
    (c : ℂ) (p : Z → Bit) :=
  c • ∑ z, sign (p z) • (b z ⊗ₜ[ℂ] w z)

def bell (b : OrthonormalBasis Z ℂ S) (w : OrthonormalBasis Z ℂ W) (c : ℂ) :=
  c • ∑ z, b z ⊗ₜ[ℂ] w z

theorem matched (b : OrthonormalBasis Z ℂ S) (w : OrthonormalBasis Z ℂ W)
    (c : ℂ) (p : Z → Bit) (f : Z ≃ Z) (hf : ∀ z, f (f z) = z) :
    (signed b f (fun z => p (f z) - p z)).rTensor W (state b w c p) =
      (signed w f (fun _ => 0)).lTensor S (state b w c p) := by
  unfold state
  rw [map_smul, map_smul, map_sum, map_sum]
  congr 1
  refine Fintype.sum_equiv f _ _ fun i => ?_
  simp [signed_basis, hf, show sign 0 = 1 by simp [sign]]
  rw [smul_tmul',smul_smul,← sign_rule, add_sub_cancel,smul_tmul']

variable {E V X : Type} [Fintype E] [Fintype V] [Fintype X]
  {P A : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]

def flipAll (V : Type) := Equiv.addRight (1 : V → Bit)

omit [Fintype V] in
theorem twice (t : V → Bit) : flipAll V (flipAll V t) = t := by
  change t + 1 + 1 = t
  have h : (1 : V → Bit) + 1 = 0 := by
    funext i
    exact (by decide : (1:Bit) + 1 = 0)
  rw [add_assoc,h,add_zero]

variable [DecidableEq V]
def ref (b : OrthonormalBasis (V → Bit) ℂ S) (p : (V → Bit) → Bit) :=
  signed b (flipAll V) (fun z => p (flipAll V z) - p z)

def gate (l r : E → V) (m : E → Bit) (g : (V → Bit) → Bit) (t : V → Bit) :=
  phase l r m t + g t

def tag (l r : E → V) (m : E → Bit) (g : (V → Bit) → Bit) (t : V → Bit) :=
  sign (flipped l r m t + (g (flipAll V t) - g t))

theorem ref_action (l r : E → V) (b : OrthonormalBasis (V → Bit) ℂ S)
    (g : (V → Bit) → Bit) (m : E → Bit) (t : V → Bit) :
    ref b (gate l r m g) (b t) = tag l r m g t • b (flipAll V t) := by
  rw [ref,signed_basis,gate,gate,add_sub_add_comm]
  rfl

def orthTests {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p : X → P) (T : P →ₗᵢ[ℂ] H) (R : X → H →ₗᵢ[ℂ] H) : Prop :=
  Orthonormal ℂ fun x => R x (T (p x))

omit [Fintype X] in
theorem codes (l r : E → V) (m : X → E → Bit)
    (uniq : Function.Injective (parity l r ∘ m))
    (b : OrthonormalBasis (V → Bit) ℂ S) (w : OrthonormalBasis (V → Bit) ℂ W)
    (g : (V → Bit) → Bit) (c : ℂ) (h : ‖bell b w c‖ = 1)
    (D : W ⊗[ℂ] P →ₗᵢ[ℂ] W ⊗[ℂ] A) (p : X → P) (hp : ∀ x, ‖p x‖ = 1) :
    orthTests (H := S ⊗[ℂ] (W ⊗[ℂ] A)) p (prepared (S := S) (W := W) (E := A) (P := P) D (bell b w c) h)
      (fun x => (ref b (gate l r (m x) g)).rTensor (W ⊗[ℂ] A)) := by
  unfold orthTests
  dsimp only
  let R := fun x => ref b (gate l r (m x) g)
  let σ := fun x => tag l r (m x) g
  obtain ⟨norm, expand⟩ := signed_rows R σ b (fun z => b (flipAll V z)) w
    (fun z => b.orthonormal.norm_eq_one _) w.orthonormal (fun x => ref_action l r b g (m x)) c
  exact return_orthonormal D (bell b w c) h R p hp σ _ norm c expand
    (fun x z => real_sign _) (fun x y ne => cancel l r _ _ (uniq.ne ne)
      (fun z => g (flipAll V z) - g z))

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ P]

theorem finite_projects {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : Submodule ℂ H) (fin : FiniteDimensional ℂ K) : K.HasOrthogonalProjection := by
  have : CompleteSpace K := FiniteDimensional.completeSpace ℂ K
  infer_instance

def score {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : Submodule ℂ H) (fin : FiniteDimensional ℂ K) (v : H) : ℝ :=
  letI := finite_projects K fin
  ‖K.starProjection v‖ ^ 2

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Success is tested against the entire environment fibre of the desired state. -/
def fidelity (L : A →ₗ[ℂ] H) (v : H) : ℝ :=
  score (LinearMap.range L) (by infer_instance) v

def meanFidelity (p : X → P) (T : P →ₗᵢ[ℂ] H) (L : X → A →ₗ[ℂ] H) : ℝ :=
  (∑ x, fidelity (L x) (T (p x))) / Fintype.card X

def budget (p : X → P) (T : P →ₗᵢ[ℂ] H) (L : X → A →ₗ[ℂ] H) : Prop :=
  (Fintype.card X : ℝ) * (max 0 (2 * meanFidelity p T L - 1)) ^ 2 ≤ (Module.finrank ℂ P : ℝ)

omit [FiniteDimensional ℂ P] in
theorem ten (p : X → P) (T : P →ₗᵢ[ℂ] H) (L : X → A →ₗ[ℂ] H)
    (c : Fintype.card X = 1024) (d : Module.finrank ℂ P ≤ 2) (b : budget p T L) :
    meanFidelity p T L < 0.5221 := by
  unfold budget at b
  rw [c] at b
  push_cast at b
  exact ten_decisions (b.trans (by exact_mod_cast d))

def agrees (U : H →ₗᵢ[ℂ] H) (R : X → H →ₗᵢ[ℂ] H) (L : X → A →ₗ[ℂ] H) : Prop :=
  ∀ x e, R x (L x e) = U (L x e)

theorem via_map [Nonempty X] (p : X → P) (hp : ∀ i, ‖p i‖ = 1)
    (T : P →ₗᵢ[ℂ] H) (U : H →ₗᵢ[ℂ] H) (R : X → H →ₗᵢ[ℂ] H)
    (L : X → A →ₗ[ℂ] H)
    (agree : agrees U R L)
    (orth : orthTests p T R) :
    budget p T L := by
  unfold budget meanFidelity
  have loc : ∀ x, (LinearMap.range (L x)).HasOrthogonalProjection :=
    fun x => finite_projects _ (by infer_instance)
  refine program_cost p hp T U R (fun x => LinearMap.range (L x)) ?_ orth
  intro x u hu
  obtain ⟨e,rfl⟩ := LinearMap.mem_range.mp hu
  exact agree x e

end

def fibre (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (t : S ⊗[ℂ] W) : A →ₗ[ℂ] S ⊗[ℂ] (W ⊗[ℂ] A) :=
  (TensorProduct.assoc ℂ S W A).toLinearMap.comp (TensorProduct.mk ℂ _ _ t)

omit [FiniteDimensional ℂ A] in
theorem good (b : OrthonormalBasis (V → Bit) ℂ S) (w : OrthonormalBasis (V → Bit) ℂ W)
    (c : ℂ) (p : (V → Bit) → Bit) (e : A) :
    (ref b p).rTensor (W ⊗[ℂ] A) (fibre A (state b w c p) e) =
      ((signed w (flipAll V) (fun _ => 0)).rTensor A).lTensor S (fibre A (state b w c p) e) :=
  lift_target A (signed w (flipAll V) (fun _ => 0)) (ref b p) (state b w c p)
     (matched b w c p (flipAll V) twice) _ ⟨e, rfl⟩

-- Keep the large tensor maps folded during elaboration of the two specializations.
attribute [local irreducible] orthTests prepared budget fibre ref gate bell state agrees in
theorem cost [Nonempty X] (l r : E → V) (m : X → E → Bit)
    (uniq : Function.Injective (parity l r ∘ m))
    (b : OrthonormalBasis (V → Bit) ℂ S) (w : OrthonormalBasis (V → Bit) ℂ W)
    (g : (V → Bit) → Bit) (c : ℂ) (h : ‖bell b w c‖ = 1)
    (D : W ⊗[ℂ] P →ₗᵢ[ℂ] W ⊗[ℂ] A) (p : X → P) (hp : ∀ x, ‖p x‖ = 1) :
    budget (A := A) (H := S ⊗[ℂ] (W ⊗[ℂ] A)) p (prepared (S := S) (W := W) (E := A) (P := P) D (bell b w c) h)
      (fun x => fibre A (state b w c (gate l r (m x) g))) := by
  refine via_map (A := A) (H := S ⊗[ℂ] (W ⊗[ℂ] A)) p hp (prepared (S := S) (W := W) (E := A) (P := P) D (bell b w c) h)
    (((signed w (flipAll V) (fun _ => 0)).rTensor A).lTensor S)
    (fun x => (ref b (gate l r (m x) g)).rTensor (W ⊗[ℂ] A))
    (fun x => fibre A (state b w c (gate l r (m x) g)))
    ?_ ?_
  · unfold agrees
    exact fun x => good (A := A) b w c (gate l r (m x) g)
  · exact (codes (S := S) (W := W) (A := A) (P := P) (X := X) l r m uniq b w g c h D p hp)

theorem finite_hub (n : ℕ) :
    Function.Injective (parity (Fin.castSucc : Fin n → Fin (n + 1)) (fun _ => Fin.last n)) :=
  separate _ _ (Fin.castSucc_injective n) (fun i => Fin.castSucc_lt_last i)

attribute [local irreducible] orthTests prepared budget fibre ref gate bell state agrees meanFidelity in
/-- Ten independent decisions on eleven labelled sites, with a common hub. -/
theorem star_ten (n : ℕ) (hn : n = 10)
    (b : OrthonormalBasis (Fin (n + 1) → Bit) ℂ S) (w : OrthonormalBasis (Fin (n + 1) → Bit) ℂ W)
    (g : (Fin (n + 1) → Bit) → Bit) (c : ℂ) (h : ‖bell b w c‖ = 1)
    (D : W ⊗[ℂ] P →ₗᵢ[ℂ] W ⊗[ℂ] A) (p : (Fin n → Bit) → P) (hp : ∀ x, ‖p x‖ = 1)
    (d : Module.finrank ℂ P ≤ 2) :
    meanFidelity (A := A) (H := S ⊗[ℂ] (W ⊗[ℂ] A)) p
      (prepared (S := S) (W := W) (E := A) (P := P) D (bell b w c) h)
      (fun x => fibre A (state b w c (gate Fin.castSucc (fun _ => Fin.last n) x g))) <
      0.5221 := by
  have words_card : Fintype.card (Fin n → Bit) = 1024 := by simp [hn, Bit, ZMod.card]
  refine ten (A := A) (H := S ⊗[ℂ] (W ⊗[ℂ] A)) p _ _ words_card d ?_
  exact cost (S := S) (W := W) (P := P) (A := A) (X := Fin n → Bit)
    Fin.castSucc (fun _ => Fin.last n) (fun x => x) (finite_hub n) b w g c h D p hp

end ForestProbe
