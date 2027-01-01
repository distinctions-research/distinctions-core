module

public import Distinctions.Observer.PartnerChange

@[expose] public section

/-!
# A loop of alternating old and new assignments

The clients retain their cells. For a given orientation of each cycle,
group a reference and its cell into a row or column index at every edge.
Local bases need not agree between the old and new assignments.
-/

noncomputable section
namespace Distinctions.Observer.PartnerChange

open Matrix Finset
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem mass_trace (A : Tensor I) : (mass A : ℂ) = trace (Aᴴ * A) := by
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    mass, Complex.ofReal_sum, Complex.sq_norm, Complex.normSq_eq_conj_mul_self,
    Complex.star_def]
  rw [Finset.sum_comm]

structure BasisChange (U : Tensor I) : Prop where
  left : Uᴴ * U = 1
  right : U * Uᴴ = 1

variable {U V A : Tensor I}

theorem BasisChange.adjoint (h : BasisChange U) : BasisChange Uᴴ :=
  ⟨by simpa using h.right, by simpa using h.left⟩

theorem BasisChange.isometry (h : BasisChange U) (A : Tensor I) :
    mass (U * A) = mass A := by
  apply Complex.ofReal_injective
  rw [mass_trace,mass_trace,conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ, h.left, Matrix.one_mul]

theorem BasisChange.right_isometry (h : BasisChange U) (A : Tensor I) :
    mass (A * U) = mass A := by
  apply Complex.ofReal_injective
  rw [mass_trace,mass_trace,conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Aᴴ, trace_mul_comm, Matrix.mul_assoc, h.right, Matrix.mul_one]

/-- The parity sectors need to exist in some pair of local bases. -/
def Admissible (A : Tensor I) : Prop :=
  ∃ U B V : Tensor I, BasisChange U ∧ Balanced B ∧ BasisChange V ∧ A = U * B * V

theorem Balanced.admissible (h : Balanced A) : Admissible A := by
  have hu : BasisChange (1 : Tensor I) := ⟨by simp,by simp⟩
  exact ⟨1,A,1,hu,h,hu,by simp⟩

theorem Admissible.adjoint (h : Admissible A) : Admissible Aᴴ := by
  obtain ⟨U,B,V,hu,hb,hv,rfl⟩ := h
  exact ⟨Vᴴ,Bᴴ,Uᴴ,hv.adjoint,hb.adjoint,hu.adjoint,by
    rw [conjTranspose_mul,conjTranspose_mul,Matrix.mul_assoc]⟩

theorem Admissible.normalized (h : Admissible A) : mass A = 1 := by
  obtain ⟨U,B,V,hu,hb,hv,rfl⟩ := h
  rw [hv.right_isometry,hu.isometry,hb.normalized]

theorem Admissible.mul (h : Admissible A) (C : Tensor I) :
    mass (A*C) ≤ (1/2 : ℝ)*mass C := by
  obtain ⟨U,B,V,hu,hb,hv,rfl⟩ := h
  rw [Matrix.mul_assoc, Matrix.mul_assoc,hu.isometry]
  exact (hb.mul _).trans_eq (by rw [hv.isometry])

structure Edge (I : Type*) where
  old : Tensor I
  fresh : Tensor I

structure Edge.Valid (e : Edge I) : Prop where
  old : Admissible e.old
  fresh : Admissible e.fresh

/-- Contract new and old edges in alternating order, starting from an open chain. -/
def chain : List (Edge I) → Tensor I → Tensor I
  | [], B => B
  | e :: es, B => e.fresh * (e.oldᴴ * chain es B)

theorem chain_bound (l : List (Edge I)) (hl : ∀ e ∈ l, e.Valid)
    (B : Tensor I) (hb : Admissible B) :
    mass (chain l B) ≤ ((1/2 : ℝ)^l.length)^2 := by
  induction l with
  | nil => simp [chain,hb.normalized]
  | cons e es ih =>
    have he := hl e List.mem_cons_self
    have ht := ih (fun f hf => hl f (List.mem_cons_of_mem _ hf))
    rw [chain,List.length_cons,pow_succ (1/2:ℝ)]
    have ha := he.fresh.mul (e.oldᴴ * chain es B)
    have hz := he.old.adjoint.mul (chain es B)
    linarith

/-- A fixed point is a cycle with no additional pairs. -/
structure Cycle (I : Type*) where
  first : Edge I
  rest : List (Edge I)

def Cycle.Valid (c : Cycle I) : Prop := c.first.Valid ∧ ∀ e ∈ c.rest, e.Valid

def amplitude (c : Cycle I) : ℂ := trace (c.first.oldᴴ * chain c.rest c.first.fresh)

theorem loop_bound (c : Cycle I) (h : c.Valid) :
    ‖amplitude c‖ ≤ (1/2:ℝ)^c.rest.length := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply (close _ _).trans
  rw [h.1.old.normalized,one_mul]
  exact chain_bound _ h.2 _ h.1.fresh

def overlap (l : List (Cycle I)) : ℂ := (l.map amplitude).prod

def pairs (l : List (Cycle I)) : ℕ := (l.map (fun c => c.rest.length + 1)).sum

theorem fixed_slots (l : List (Cycle I)) (hl : ∀ c ∈ l, c.Valid) :
    ‖overlap l‖ * 2 ^ pairs l ≤ (2:ℝ)^l.length := by
  induction l with
  | nil => simp [overlap,pairs]
  | cons c cs ih =>
    have h := loop_bound c (hl c List.mem_cons_self)
    rw [one_div,inv_pow,← one_div] at h
    have hc := (le_div_iff₀ (by positivity)).mp h
    have ht := ih fun e he => hl e (List.mem_cons_of_mem _ he)
    simp only [overlap,List.map_cons,List.prod_cons,norm_mul,pairs,List.sum_cons,
      List.length_cons,pow_add,pow_one] at *
    calc
      _ = ‖amplitude c‖ * 2 ^ c.rest.length *
          (‖(cs.map amplitude).prod‖ * 2 ^ (cs.map fun e => e.rest.length + 1).sum) * 2 := by ring
      _ ≤ 1 * 2 ^ cs.length * 2 := by gcongr
      _ = _ := by rw [one_mul]

end Distinctions.Observer.PartnerChange
