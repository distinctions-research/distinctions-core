module

public import Distinctions.Observer.ServiceGateTrigger
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The contact that shares one arrival between two outputs

The indices of an output amplitude are the old memory, the two
recipient letters and a third letter retained with the private output.
We compute the public channel on every matrix element, including
off-diagonal elements of the old memory. Symmetry gives the same
channel for the other recipient.
-/

noncomputable section
namespace Distinctions.Observer.ServiceGate

open Finset
open scoped InnerProductSpace

variable {I K : Type*} [Fintype I] [DecidableEq I]

abbrev Input (K I : Type*) := EuclideanSpace ℂ (K × I)
abbrev Output (K I : Type*) := EuclideanSpace ℂ (K × I × I × I)

def raw (x : Input K I) (k : K) (b c d : I) : ℂ :=
  (if d = c then x (k,b) else 0) + (if d = b then x (k,c) else 0)

private theorem product (x y : Input K I) (k l : K) (b r c : I) :
    (∑ d, raw x k b c d * star (raw y l r c d)) =
    x (k,b) * star (y (l,r)) +
    (if c = r then x (k,b) * star (y (l,c)) else 0) +
    (if c = b then x (k,c) * star (y (l,r)) else 0) +
    (if b = r then x (k,c) * star (y (l,c)) else 0) := by
  simp only [raw, star_add, apply_ite star, star_zero, add_mul, mul_add,
    ite_mul, zero_mul, mul_ite, mul_zero, sum_add_distrib]
  simp [eq_comm]
  ring

theorem raw_partial (x y : Input K I) (k l : K) (b r : I) :
    (∑ c, ∑ d, raw x k b c d * star (raw y l r c d)) =
    (Fintype.card I + 2 : ℂ) * (x (k,b) * star (y (l,r))) +
      (if b = r then ∑ i, x (k,i) * star (y (l,i)) else 0) := by
  simp_rw [product, sum_add_distrib]
  by_cases h : b = r
  · subst r
    simp [nsmul_eq_mul]
    ring
  · simp [h,nsmul_eq_mul]
    ring

def weight (I : Type*) [Fintype I] : ℂ :=
  (Real.sqrt (2 * ((Fintype.card I:ℝ) + 1)) : ℂ)⁻¹

theorem weight_sq (I : Type*) [Fintype I] :
    weight I * star (weight I) = (2 * ((Fintype.card I:ℂ) + 1))⁻¹ := by
  have h : (Real.sqrt (2 * ((Fintype.card I:ℝ) + 1)) : ℂ)^2 = 2 * ((Fintype.card I:ℂ) + 1) := by
    exact_mod_cast (Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 * ((Fintype.card I:ℝ) + 1)))
  unfold weight
  rw [star_inv₀,Complex.star_def,Complex.conj_ofReal,← mul_inv,← sq,h]

def share : Input K I →ₗ[ℂ] Output K I where
  toFun x := (WithLp.equiv 2 (K × I × I × I → ℂ)).symm
    fun p => weight I * raw x p.1 p.2.1 p.2.2.1 p.2.2.2
  map_add' x y := by
    ext ⟨k,b,c,d⟩
    change weight I * raw (x+y) k b c d = weight I * raw x k b c d + weight I * raw y k b c d
    simp only [raw,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    split <;> split <;> ring
  map_smul' z x := by
    ext ⟨k,b,c,d⟩
    change weight I * raw (z • x) k b c d = z * (weight I * raw x k b c d)
    simp only [raw,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    split <;> split <;> ring

theorem share_apply (x : Input K I) (k : K) (b c d : I) :
    share x (k,b,c,d) = weight I * raw x k b c d := rfl

theorem symmetry (x : Input K I) (k : K) (b c d : I) :
    share x (k,b,c,d) = share x (k,c,b,d) := by
  rw [share_apply,share_apply,raw,raw,add_comm]

/-- The first recipient sees a depolarizing channel, on every
old-memory block. The multiplier of the unchanged input is
(d+2)/(2(d+1)), even with an entangled reference. -/
theorem public (x y : Input K I) (k l : K) (b r : I) :
    (∑ c, ∑ d, share x (k,b,c,d) * star (share y (l,r,c,d))) =
    (2 * ((Fintype.card I:ℂ) + 1))⁻¹ * ((Fintype.card I + 2 : ℂ) *
      (x (k,b) * star (y (l,r))) +
      (if b = r then ∑ i, x (k,i) * star (y (l,i)) else 0)) := by
  rw [← raw_partial,← weight_sq,mul_sum]
  apply sum_congr rfl
  intro c _
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  rw [share_apply,share_apply,star_mul]
  ring

variable [Fintype K]

theorem share_inner (x y : Input K I) :
    ⟪share x,share y⟫_ℂ = ⟪x,y⟫_ℂ := by
  simp only [PiLp.inner_apply,Fintype.sum_prod_type,RCLike.inner_apply,starRingEnd_apply]
  apply sum_congr rfl
  intro k _
  simp_rw [public]
  simp only [ite_true,eq_self_iff_true]
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  have hn : (2 * ((Fintype.card I:ℂ)+1)) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * ((Fintype.card I:ℕ)+1)) ≠ 0)
  field_simp
  ring

def contact (K I : Type*) [Fintype K] [Fintype I] [DecidableEq I] :
    Input K I →ₗᵢ[ℂ] Output K I where
  toLinearMap := share
  norm_map' := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (share (K := K) (I := I))).mpr share_inner

/-- Take the old memory and the two private coordinates at a fixed
public output letter. -/
def privateSlice (v : Output K I) (b : I) : EuclideanSpace ℂ (K × I × I) :=
  (WithLp.equiv 2 (K × I × I → ℂ)).symm fun p => v (p.1,b,p.2)

omit [DecidableEq I] in
theorem slice_inner (v w : Output K I) :
    (∑ b, ⟪privateSlice v b, privateSlice w b⟫_ℂ) = ⟪v,w⟫_ℂ := by
  simp only [PiLp.inner_apply,Fintype.sum_prod_type]
  rw [sum_comm]
  rfl

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

/-- A port and a separate quantum memory. -/
abbrev Wire (I M : Type*) [NormedAddCommGroup M] := PiLp 2 fun _ : I => M

variable (J : EuclideanSpace ℂ (K × I × I) →ₗᵢ[ℂ] M)

/-- The hardware embedding acts only on the private output. -/
def route : Output K I →ₗᵢ[ℂ] Wire I M where
  toFun v := (WithLp.equiv 2 (I → M)).symm fun b => J (privateSlice v b)
  map_add' v w := by
    apply PiLp.ext
    intro i
    change J (privateSlice (v+w) i) = J (privateSlice v i) + J (privateSlice w i)
    exact J.map_add _ _
  map_smul' a v := by
    apply PiLp.ext
    intro i
    change J (privateSlice (a • v) i) = a • J (privateSlice v i)
    exact J.map_smul _ _
  norm_map' v := by
    let z : Wire I M := (WithLp.equiv 2 (I → M)).symm fun b => J (privateSlice v b)
    have he : ⟪z,z⟫_ℂ = ⟪v,v⟫_ℂ := by
      rw [PiLp.inner_apply,← slice_inner]
      apply sum_congr rfl
      intro i _
      exact J.inner_map_map _ _
    change ‖z‖ = ‖v‖
    rw [@norm_eq_sqrt_re_inner ℂ, he, ← @norm_eq_sqrt_re_inner ℂ]

/-- One decoder, acting on the private wire alone. It is zero on the
unused space and isometric on every occupied output. -/
def reader : M →ₗ[ℂ] EuclideanSpace ℂ (K × I × I) :=
  J.equivRange.symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.range J.toLinearMap).orthogonalProjection.toLinearMap

omit [DecidableEq I] in
theorem decode (w : EuclideanSpace ℂ (K × I × I)) : reader J (J w) = w := by
  change J.equivRange.symm ((LinearMap.range J.toLinearMap).orthogonalProjection
    (J.equivRange w)) = w
  rw [Submodule.orthogonalProjection_mem_subspace_eq_self, J.equivRange.symm_apply_apply]

omit [DecidableEq I] in
theorem private_read (v : Output K I) (b : I) :
    reader J (route J v b) = privateSlice v b :=
  decode J _

variable {S O A D : Submodule ℂ (Wire I M)}
    (e : Input K I ≃ₗᵢ[ℂ] S)

/-- Input coordinates identify the port and all occupied parent columns. -/
def prescription : S →ₗᵢ[ℂ] Wire I M :=
  (route J).comp ((contact K I).comp e.symm.toLinearIsometry)

variable [FiniteDimensional ℂ M]
    {Θ : Wire I M ≃ₗᵢ⋆[ℂ] Wire I M} {F : Wire I M ≃ₗᵢ[ℂ] Wire I M}

/-- A single microscopically reversible unitary for every occupied
parent and arrival, including coherent mixtures of different parents.
The input coordinates and private storage are supplied by the packing. -/
theorem sharing_gate
    (ht : Function.Involutive Θ) (hf : ∀ x, Θ (F (Θ (F x))) = x)
    (ho : ∀ x ∈ O, Θ (F x) ∈ O) (ha : A ≤ Oᗮ)
    (hr : ∀ x ∈ A, Θ x ∈ (O ⊔ A)ᗮ)
    (hd : D ≤ O) (hi : D ≤ S) (hp : S ≤ D ⊔ A)
    (hj : ∀ v, route J v ∈ A) (hrev : ∀ y ∈ D, Θ (F y) ∈ Dᗮ) :
    ∃ U : Wire I M ≃ₗᵢ[ℂ] Wire I M,
      (∀ x b, U (e x) b = J (privateSlice (share x) b)) ∧
      (∀ x, Θ (U (Θ x)) = U.symm x) ∧
      (∀ x ∈ untouched Θ F O D, U x = F x) ∧
      ∀ (R : ℕ → Wire I M ≃ₗᵢ[ℂ] Wire I M) (x : Wire I M) (n : ℕ),
        (∀ i < n, path F R x i ∈ O ∧ path F R x i ∈ Dᗮ) →
        ∀ v : Input K I, ‖U (path U R x n) - route J (share v)‖ ≤
          2 * (∑ i ∈ range n, ‖D.orthogonalProjection (Θ (F (path F R x i)))‖) +
            ‖path F R x n - e v‖ := by
  have h : Tags Θ F S (prescription J e) O A D :=
    ⟨ht,hf,ho,ha,hr,hd,hi,hp,fun _ => hj _⟩
  obtain ⟨U,hu,hb,hw,he⟩ := tagged h hrev
  have eq (x : Input K I) : prescription J e (e x) = route J (share x) := by
    change route J (share (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  refine ⟨U,?_,hb,hw,?_⟩
  · intro x b
    rw [hu,eq]
    rfl
  · intro R x n hn v
    rw [← eq]
    exact he R x n hn _

end Distinctions.Observer.ServiceGate
