module

public import Distinctions.Observer.MotionRankSector

@[expose] public section

/-!
# Every requested exchange in a finite history

The two jobs swap on the singlet sector and go straight on its
complement. Demanding correct work on all inputs detects every
wrong sector even though the two routes agree on equal jobs.
Between compulsory turns, allow any reversible spin evolution
commuting with the individual singlet projections.
-/

noncomputable section
namespace Distinctions.Observer.MotionRank

open Module

variable {I : Type}

/-- The two payloads are represented in a product basis. Taking
coefficients as functions of the spin label allows arbitrary
correlations with the spins. -/
def acts (i : I) (work : Label I → Bool → Bool → ℂ) (w : Label I) (x y : Bool) :=
  if w i = 0 then work w y x else work w x y

def Ready (i : I) (ψ : Spin I) : Prop :=
  ∀ J : Bool → Bool → ℂ, ∀ w x y,
    acts i (fun v a b => ψ v * J a b) w x y = ψ w * J y x

def project (i : I) (ψ : Spin I) : Spin I :=
  fun w => if w i = 0 then ψ w else 0

theorem ready_iff (i : I) (ψ : Spin I) :
    Ready i ψ ↔ project i ψ = ψ := by
  constructor
  · intro h
    funext w
    by_cases hw : w i = 0
    · simp [project,hw]
    simpa [project,acts,hw] using
      h (fun a _ => if a then 1 else 0) w false true
  · intro h J w x y
    have hw := congrFun h w
    by_cases e : w i = 0
    · simp [acts,e]
    simp [project,e] at hw
    simp [acts,e,← hw]

/-- The spin evolution at a completed operation may mix triplet
coordinates. It must respect each singlet sector both ways. -/
structure Motion (I : Type) where
  map : Spin I ≃ₗ[ℂ] Spin I
  preserve : ∀ i ψ, project i (map ψ) = map (project i ψ)

theorem after (m : Motion I) (i : I) (ψ : Spin I) :
    Ready i (m.map ψ) ↔ Ready i ψ := by
  rw [ready_iff,ready_iff,m.preserve,m.map.injective.eq_iff]

/-- A step records a compulsory rank and the intervening spin
evolution through the next cut. -/
def Serves : List (I × Motion I) → Spin I → Prop
  | [], _ => True
  | (i,m)::tail, ψ => Ready i ψ ∧ Serves tail (m.map ψ)

theorem all_visits (steps : List (I × Motion I)) (ψ : Spin I) :
    Serves steps ψ ↔ ∀ i ∈ steps.map Prod.fst, Ready i ψ := by
  induction steps generalizing ψ with
  | nil => simp [Serves]
  | cons a steps ih =>
    obtain ⟨i,m⟩ := a
    simp [Serves,ih,after]

theorem passing (s : Finset I) (ψ : Spin I) :
    ψ ∈ sector s ↔ ∀ i ∈ s, Ready i ψ := by
  constructor
  · intro h i hi
    apply (ready_iff i ψ).mpr
    funext w
    by_cases hw : w i = 0
    · simp [project,hw]
    have e := h w (fun a => hw (a i hi))
    simp [project,hw,e]
  · intro h w hw
    unfold Pass at hw
    push_neg at hw
    obtain ⟨i,hi,ne⟩ := hw
    have := congrFun ((ready_iff i ψ).mp (h i hi)) w
    simpa [project,ne] using this.symm

variable [DecidableEq I]

def demand (steps : List (I × Motion I)) := (steps.map Prod.fst).toFinset

theorem history (steps : List (I × Motion I)) (ψ : Spin I) :
    Serves steps ψ ↔ ψ ∈ sector (demand steps) := by
  simp only [all_visits,passing,demand,List.mem_toFinset]

theorem exact_support [Fintype I] (steps : List (I × Motion I)) :
    ∃ V : Submodule ℂ (Spin I), (∀ ψ, Serves steps ψ ↔ ψ ∈ V) ∧
      finrank ℂ V = 4^(Fintype.card I - (demand steps).card) ∧
      (finrank ℂ V : ℚ) / (finrank ℂ (Spin I) : ℚ) = 1 / 4^(demand steps).card :=
  ⟨_,history steps,dimension _,weight _⟩

end Distinctions.Observer.MotionRank
