module

public import Distinctions.Observer.PartnerChangeParity

@[expose] public section

/-!
# A sharp overlap for every fixed-slot cycle profile

The natural number k denotes a loop with k+1 old edges and k+1 new
edges. The profile records one such k per component, so its sum is
the number of old edges minus the number of components.
-/

noncomputable section
namespace Distinctions.Observer.PartnerChange

open Matrix Finset
open scoped Matrix

/-- Summing out one side of the controlled flip leaves two equal weights. -/
theorem flip_gram :
    (choi flip)ᴴ * choi flip =
      diagonal (fun i : Pair => if i.1 = i.2 then (1/2:ℂ) else 0) := by
  ext ⟨a,b⟩ ⟨x,y⟩
  cases a <;> cases b <;> cases x <;> cases y <;>
    norm_num [mul_apply,choi,flip,Fintype.sum_prod_type,Fintype.sum_bool,diagonal_apply]

theorem flip_triple :
    choi flip * ((choi flip)ᴴ * choi flip) = (1/2:ℂ) • choi flip := by
  rw [flip_gram]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases he : j.1 = j.2
  · rw [if_pos he,mul_comm]
  simp [choi,flip,he, Ne.symm he]

def same : Edge Pair := ⟨choi flip,choi flip⟩

def witness (k : ℕ) : Cycle Pair := ⟨same,List.replicate k same⟩

theorem witness_valid (k : ℕ) : (witness k).Valid := by
  have h : same.Valid := ⟨flip_balanced.admissible,flip_balanced.admissible⟩
  refine ⟨h,fun e he => ?_⟩
  exact (List.mem_replicate.mp he).2.symm ▸ h

theorem chain_flip (k : ℕ) :
    chain (List.replicate k same) (choi flip) = (1/2:ℂ)^k • choi flip := by
  induction k with
  | zero => simp [chain]
  | succ k ih =>
    rw [List.replicate_succ,chain,ih, Matrix.mul_smul, Matrix.mul_smul]
    change (1/2:ℂ)^k • (choi flip * ((choi flip)ᴴ * choi flip)) = _
    rw [flip_triple,smul_smul,pow_succ]

theorem witness_amplitude (k : ℕ) : amplitude (witness k) = (1/2:ℂ)^k := by
  change trace ((choi flip)ᴴ * chain (List.replicate k same) (choi flip)) = _
  rw [chain_flip,Matrix.mul_smul,trace_smul, ← mass_trace,flip_balanced.normalized]
  simp

def profile {I : Type*} (l : List (Cycle I)) : List ℕ := l.map (fun e => e.rest.length)

theorem witness_overlap (p : List ℕ) :
    overlap (p.map witness) = (1/2:ℂ)^p.sum := by
  induction p with
  | nil => simp [overlap]
  | cons k p ih =>
    rw [List.map_cons,List.sum_cons,pow_add,← ih]
    simp only [overlap,List.map_cons,List.prod_cons,witness_amplitude]

theorem loss_count {I : Type*} (l : List (Cycle I)) :
    pairs l = (profile l).sum + l.length := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    simp only [pairs,profile,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem sharp (p : List ℕ) :
    IsGreatest {x : ℝ | ∃ l : List (Cycle Pair),
      profile l = p ∧ (∀ c ∈ l, c.Valid) ∧ x = ‖overlap l‖} ((1/2:ℝ)^p.sum) := by
  constructor
  · refine ⟨p.map witness,?_,?_,?_⟩
    · simp [profile, Function.comp_def, witness]
    · rintro c hc
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hc
      exact witness_valid k
    · rw [witness_overlap,norm_pow]
      norm_num
  · rintro x ⟨l,rfl,h,rfl⟩
    have hw := fixed_slots l h
    rw [loss_count,pow_add,← mul_assoc] at hw
    rw [one_div,inv_pow,← one_div,le_div_iff₀ (by positivity)]
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using hw) (by positivity : (0:ℝ) < 2^l.length)

end Distinctions.Observer.PartnerChange
