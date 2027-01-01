module

public import Distinctions.Observer.EncounterPhase
public import Distinctions.Observer.EncounterTrace
public import Distinctions.Observer.EncounterCycleSpin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# From the blind directions to observable order error

Each angular sector can use any ordered list of ready spaces of
the allowed ranks. Magnetic degeneracies are counted explicitly.
The multiplicity model supplies the sector decomposition.
-/

noncomputable section
namespace Distinctions.Observer.Encounter
open Module LinearMap Finset EncounterCycle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

theorem sector (l : List (Submodule ℂ E)) (a : ℕ) (ha : ∀ K ∈ l, finrank ℂ K ≤ a)
    {z : ℂ} (hz : ‖z‖ = 1) :
    let d := finrank ℂ E - l.length * a
    ‖trace ℂ E (run z l) - (d : ℂ)‖ ≤ (finrank ℂ E : ℝ) - d := by
  apply trace_disk _ (invisible l) (fun x => (run_norm hz l x).le) (fixed z l)
  have := dimension l a ha
  omega

/-- Unnormalized trace of the product after cancelling common motion. -/
def Sector (m a v : ℕ) (t : ℂ) : Prop :=
  ∃ l : List (Submodule ℂ (EuclideanSpace ℂ (Fin m))), l.length = v ∧
    (∀ K ∈ l, finrank ℂ K ≤ a) ∧ t = trace ℂ _ (run Complex.I l)

theorem sector_bound {m a v : ℕ} {t : ℂ} (h : Sector m a v t) :
    ‖t - ((m - v*a : ℕ) : ℂ)‖ ≤ (m : ℝ) - (m - v*a : ℕ) := by
  obtain ⟨l,hl,ha,rfl⟩ := h
  simpa [hl] using sector l a ha Complex.norm_I

def fraction (v n : ℕ) : ℝ := (deficit v n : ℝ) / 2^n

def Arm (v n : ℕ) (z : ℂ) : Prop :=
  ∃ t : ℕ → ℂ, (∀ r ∈ range (n/2+1), Sector (copies n r) (ready n r) v (t r)) ∧
    z = (∑ r ∈ range (n/2+1), ((n-2*r+1 : ℕ) : ℂ) * t r) / 2^n

theorem disk {v n : ℕ} {z : ℂ} (h : Arm v n z) :
    ‖z - (fraction v n : ℂ)‖ ≤ 1 - fraction v n := by
  obtain ⟨t,ht,rfl⟩ := h
  let w := fun r => n-2*r+1
  let b := fun r => copies n r - v*ready n r
  let I := range (n/2+1)
  have est : ‖∑ r ∈ I, (w r : ℂ) * (t r - (b r : ℂ))‖ ≤
      (2:ℝ)^n - deficit v n := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ r ∈ I, (w r : ℝ) * ((copies n r : ℝ) - b r) := by
        apply sum_le_sum
        intro r hr
        rw [norm_mul,Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (sector_bound (ht r hr)) (by positivity)
      _ = _ := by
        have hw : ∑ r ∈ I, (w r : ℝ) * copies n r = 2^n := by
          exact_mod_cast total n
        simp only [mul_sub,sum_sub_distrib,hw]
        congr 1
        simp [deficit,mass,I,w,b]
  simp only [mul_sub,sum_sub_distrib] at est
  have eb : (∑ r ∈ I, (w r : ℂ) * b r) = deficit v n := by simp [deficit,mass,I,w,b]
  rw [eb] at est
  unfold fraction
  rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_pow,Complex.ofReal_ofNat,
      ← sub_div,norm_div,norm_pow,Complex.norm_ofNat]
  have ht' : (1:ℝ) - (deficit v n : ℝ) / 2^n =
      (2^n - (deficit v n : ℝ)) / 2^n := by field_simp
  rw [ht']
  exact div_le_div_of_nonneg_right est (by positivity)

end Distinctions.Observer.Encounter
