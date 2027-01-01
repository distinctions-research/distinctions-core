module

public import Distinctions.Blind.Projective

@[expose] public section

/-!
# Projective doublet selection by the order of two returns

The hypothesis compares actual joint outputs. Each move acts on the
first wing and preserves both individual records. The existence direction
uses specific unitaries and therefore concerns the unrestricted fiber.
-/
noncomputable section
namespace Distinctions.Blind
open Matrix FiniteMatrixQuantum

def Preserves (A U : Qubit) : Prop :=
  Uᴴ * U = 1 ∧ partialTrace (joint (U * A)) = partialTrace (joint A) ∧
    second (joint (U * A)) = second (joint A)

theorem preserves_iff (A U : Qubit) :
    Preserves A U ↔ Local (partialTrace (joint A)) U := by
  have e : partialTrace (joint (U*A)) = U * partialTrace (joint A) * Uᴴ := by
    rw [first_joint,first_joint,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  constructor
  · exact fun h => (local_iff h.1).mpr (e.symm.trans h.2.1)
  · intro h
    refine ⟨h.1,e.trans ((local_iff h.1).mp h),?_⟩
    rw [second_joint,second_joint,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Aᴴ,
      h.1,mul_one]

def OrderWitness (A : Qubit) : Prop :=
  ∃ U V : Qubit, Preserves A U ∧ Preserves A V ∧
    joint (U * (V * A)) ≠ joint (V * (U * A))

/-- An order signal is visible precisely in the maximally mixed fiber. -/
theorem order_iff {A : Qubit} (h : Density (joint A)) :
    OrderWitness A ↔ partialTrace (joint A) = mixed := by
  constructor
  · rintro ⟨U,V,hu,hv,hn⟩
    apply forces_mixed h.partialTrace.normalized ((preserves_iff A U).mp hu)
      ((preserves_iff A V).mp hv)
    intro hc
    exact hn (by rw [← Matrix.mul_assoc,hc,Matrix.mul_assoc])
  · intro ha
    obtain ⟨U,V,hu,hv,hn⟩ := (noncommuting_iff h.partialTrace.normalized).mpr ha
    refine ⟨U,V,(preserves_iff A U).mpr hu,(preserves_iff A V).mpr hv,?_⟩
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc]
    intro he
    have hne : U * V * A ≠ 0 := by
      intro hz
      apply one_ne_zero (α:=ℂ)
      have he' := h.normalized
      have h₀ : A = 0 := by
        have hw : (U * V)ᴴ * (U * V) = 1 := by
          rw [conjTranspose_mul,← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ,hu.1,mul_one,hv.1]
        rw [← Matrix.one_mul A, ← hw,Matrix.mul_assoc,hz,Matrix.mul_zero]
      rw [h₀] at he'
      simpa [joint,trace] using he'.symm
    obtain ⟨z,hz⟩ := scalar_of_joint he hne
    have hw := congrArg (fun B : Qubit => B * Aᴴ) hz
    rw [first_joint] at ha
    simp only [Matrix.smul_mul,Matrix.mul_assoc,ha,mixed,Matrix.mul_smul,mul_one] at hw
    rw [smul_comm z] at hw
    exact hn ⟨z, smul_right_injective Qubit (by norm_num : (1:ℂ)/2 ≠ 0) hw⟩

theorem order_iff_letter {A : Qubit} (h : Density (joint A)) :
    OrderWitness A ↔ ∃ r : Axis, UnitAxis r ∧ joint A = joint (letter r) := by
  rw [order_iff h]
  refine ⟨letter_cover, ?_⟩
  rintro ⟨r,hr,he⟩
  rw [he,first_joint,(letter_grams hr).1]

/-- The complete set of pure joint densities invisible to both readers
is exhausted by the chart, with only the antipodal identifications. -/
theorem fiber_iff {A : Qubit} (h : Density (joint A)) (hw : OrderWitness A) (B : Qubit) :
    partialTrace (joint B) = partialTrace (joint A) ∧ second (joint B) = second (joint A) ↔
    ∃ r : Axis, UnitAxis r ∧ joint B = joint (letter r) ∧
      ∀ s : Axis, UnitAxis s → (joint B = joint (letter s) ↔ r = s ∨ r = -s) := by
  have ha := (order_iff h).mp hw
  rw [ha,second_mixed ha]
  constructor
  · rintro ⟨hb,_⟩
    obtain ⟨r,hr,he⟩ := letter_cover hb
    exact ⟨r,hr,he,fun s hs => by rw [he,antipodal hr hs]⟩
  · rintro ⟨r,hr,he,_⟩
    have hb : partialTrace (joint B) = mixed := by rw [he,first_joint,(letter_grams hr).1]
    exact ⟨hb, second_mixed hb⟩

/-- The order condition has a concrete normalized witness. -/
theorem exists_order : ∃ A : Qubit, Density (joint A) ∧ OrderWitness A := by
  let r : Axis := ![1,0,0,0]
  have hr : UnitAxis r := by simp [UnitAxis,dot_four,r]
  have hd := joint_density (A:=letter r) (by rw [(letter_grams hr).1,mixed_normalized])
  exact ⟨_,hd,(order_iff_letter hd).mpr ⟨r,hr,rfl⟩⟩

end Distinctions.Blind
