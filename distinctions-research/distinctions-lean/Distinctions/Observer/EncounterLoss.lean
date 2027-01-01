module

public import Distinctions.Observer.EncounterFour

@[expose] public section

/-!
# A monitored history at any number of visits

Compare a coherent vector with the unnormalized branch that has
passed every test. Twice their squared separation pays for the
change of frame between visits. The loss coefficient is independent
of the length of the experiment.
-/

noncomputable section
namespace Distinctions.Observer.Encounter
open Module Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

def passes : List (Submodule ℂ E) → E →ₗ[ℂ] E
  | [] => LinearMap.id
  | K :: t => passes t ∘ₗ proj K

def deficitSum (z : ℂ) : List (Submodule ℂ E) → E → ℝ
  | [], _ => 0
  | K :: t, x => ‖proj Kᗮ x‖^2 + deficitSum z t (phase z K x)

theorem potential (K : Submodule ℂ E) (x y : E) :
    ‖y‖^2 - ‖proj K y‖^2 + 2 * ‖x - proj K y‖^2 +
      ‖proj Kᗮ x + proj Kᗮ (x-y)‖^2 =
      4 * ‖proj Kᗮ x‖^2 + 2 * ‖x-y‖^2 := by
  have hp := parallelogram_law_with_norm ℂ (proj Kᗮ x) (proj Kᗮ (x-y))
  have a : proj Kᗮ x - proj Kᗮ (x-y) = proj Kᗮ y := by rw [← map_sub,sub_sub_cancel]
  rw [a] at hp
  have eq := pythagoras K (x-proj K y)
  have o : proj Kᗮ (proj K y) = 0 := by
    rw [show proj Kᗮ (proj K y) = proj K y - proj K (proj K y) from
      orthogonalProjection_orthogonal_val _, proj_of_mem (in_space K y),sub_self]
  rw [map_sub,map_sub,o,sub_zero,proj_of_mem (in_space K y),← map_sub] at eq
  linarith only [hp,eq,pythagoras K y,pythagoras K (x-y)]

theorem monitored_step {z : ℂ} (hz : ‖z‖ = 1) (K : Submodule ℂ E) (x y : E) :
    ‖y‖^2 - ‖z • proj K y‖^2 + 2 * ‖phase z K x - z • proj K y‖^2 ≤
      4 * ‖proj Kᗮ x‖^2 + 2 * ‖x-y‖^2 := by
  have e : phase z K (proj K y) = z • proj K y := by
    rw [eval,show proj Kᗮ (proj K y) = proj K y - proj K (proj K y) from
      orthogonalProjection_orthogonal_val _,proj_of_mem (in_space K y),sub_self,add_zero]
  rw [← e,← map_sub,phase_norm hz,phase_norm hz,← potential]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem add_step {a b c u v w d e : ℝ}
    (first : a - b + 2 * v ≤ 4 * d + 2 * u)
    (rest : b - c + 2 * w ≤ 4 * e + 2 * v) :
    a - c + 2 * w ≤ 4 * (d + e) + 2 * u := by linarith

theorem telescope {z : ℂ} (hz : ‖z‖ = 1) (l : List (Submodule ℂ E)) (x y : E) :
    ‖y‖^2 - ‖passes l y‖^2 + 2 * ‖run z l x - z^l.length • passes l y‖^2 ≤
      4 * deficitSum z l x + 2 * ‖x-y‖^2 := by
  induction l generalizing x y with
  | nil => simp [passes,run,deficitSum]
  | cons K t ih =>
    have h := ih (phase z K x) (z • proj K y)
    rw [map_smul,norm_smul z (passes t (proj K y)),hz,one_mul,smul_smul,← pow_succ] at h
    simp only [run,passes,LinearMap.comp_apply,List.length_cons,deficitSum]
    exact add_step (monitored_step hz K x y) h

theorem history {z : ℂ} (hz : ‖z‖ = 1) (l : List (Submodule ℂ E)) (x : E) :
    ‖x‖^2 - ‖passes l x‖^2 ≤ 4 * deficitSum z l x := by
  have h := telescope hz l x x
  rw [sub_self,norm_zero] at h
  linarith only [h,sq_nonneg ‖run z l x - z^l.length • passes l x‖]

end Distinctions.Observer.Encounter
