module

public import Distinctions.Observer.EncounterFour

@[expose] public section

/-!
# Five exact visits

If the product acts as i on the entire space, each pair of distinct
ready projections has the same product, the projection on the common
intersection. No compatibility hypothesis on the ready spaces is used.
-/

noncomputable section
namespace Distinctions.Observer.Encounter
open Module Submodule Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]
variable {H A B C D F : Submodule ℂ E}

def Perfect (A B C D F : Submodule ℂ E) :=
  ∀ x, turn F (turn D (turn C (turn B (turn A x)))) = I • x

def Meet (H A B C D F : Submodule ℂ E) :=
  ∀ x, x ∈ H ↔ x ∈ A ∧ x ∈ B ∧ x ∈ C ∧ x ∈ D ∧ x ∈ F

omit [FiniteDimensional ℂ E] in
theorem Meet.rotate (m : Meet H A B C D F) : Meet H B C D F A := by
  intro x
  rw [m x]
  exact ⟨fun ⟨a,b,c,d,f⟩ => ⟨b,c,d,f,a⟩,fun ⟨b,c,d,f,a⟩ => ⟨a,b,c,d,f⟩⟩

theorem Perfect.rotate (p : Perfect A B C D F) : Perfect B C D F A := by
  let g : E →ₗᵢ[ℂ] E := ⟨turn A,phase_norm norm_I A⟩
  intro x
  obtain ⟨y,rfl⟩ := LinearMap.surjective_of_injective (f := turn A) g.injective x
  rw [p y,map_smul]

theorem nested (h : H ≤ A) (x : E) : proj H (proj A x) = proj H x :=
  congrArg H.subtype (orthogonalProjection_orthogonalProjection_of_le h x)

theorem first (p : Perfect A B C D F) (m : Meet H A B C D F) {x : E} (a : x ∈ A) :
    proj B x = proj H x ∧ proj C x = proj H x ∧
    proj D x = proj H x ∧ proj F x = proj H x := by
  have hx := p x
  rw [(ready_iff A x).mpr a,map_smul,map_smul,map_smul,map_smul] at hx
  obtain ⟨bc,bd,bf⟩ := four_return B C D F x (smul_right_injective E I_ne_zero hx)
  let y := proj B x
  have b : y ∈ B := in_space B x
  have c : y ∈ C := by change proj B x ∈ C; rw [bc]; exact in_space C x
  have d : y ∈ D := by change proj B x ∈ D; rw [bd]; exact in_space D x
  have f : y ∈ F := by change proj B x ∈ F; rw [bf]; exact in_space F x
  have gy : turn F (turn D (turn C (turn B y))) = y := by
    rw [(ready_iff B y).mpr b,map_smul,(ready_iff C y).mpr c,
        smul_smul,I_mul_I,neg_one_smul,map_neg,(ready_iff D y).mpr d,
        map_neg,map_smul,(ready_iff F y).mpr f,smul_smul,I_mul_I,neg_one_smul,neg_neg]
  have ay : y ∈ A := by
    have h := p.rotate y
    rw [gy] at h
    exact (ready_iff A y).mp h
  have eq : proj B x = proj H x := by
    have hb : H ≤ B := fun z hz => ((m z).mp hz).2.1
    exact (proj_of_mem ((m y).mpr ⟨ay,b,c,d,f⟩)).symm.trans (nested hb x)
  exact ⟨eq,bc.symm.trans eq,bd.symm.trans eq,bf.symm.trans eq⟩

theorem monitored (p : Perfect A B C D F) (m : Meet H A B C D F) (x : E) :
    proj F (proj D (proj C (proj B (proj A x)))) = proj H x := by
  have ha : H ≤ A := fun z hz => ((m z).mp hz).1
  obtain ⟨_,_,c,d,f⟩ := (m _).mp (in_space H x)
  rw [(first p m (in_space A x)).1,nested ha,proj_of_mem c,proj_of_mem d,proj_of_mem f]

end Distinctions.Observer.Encounter
