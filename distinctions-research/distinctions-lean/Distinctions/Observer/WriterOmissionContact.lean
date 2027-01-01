module

public import Distinctions.Observer.WriterOmissionPhases

@[expose] public section

/-!
# Transporting the two contacts

A unitary Q identifies the allowed half with its complement.
At each visit the writer swaps halves using Q and its adjoint,
then applies the reflection on the receiving half. These are
coordinates after fixing the writer's common phase.
-/

noncomputable section
namespace Distinctions.Observer.WriterOmission

open Matrix Finset Module Transfer PartnerChange
open scoped Matrix

variable {E F Q : Op}

def pull (Q F : Op) : Op := Qᴴ * F * Q

theorem transport (hr : Q * Qᴴ = 1) (hf : Sharp F) :
    Sharp (pull Q F) ∧ (pull Q F).rank = F.rank := by
  have hd : Sharp (pull Q F) := by
    constructor
    · rw [pull,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
        hf.adjoint,Matrix.mul_assoc]
    · simp only [pull,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Qᴴ,hr,Matrix.one_mul,← Matrix.mul_assoc F F,hf.twice]
  refine ⟨hd,?_⟩
  have ht : ((pull Q F).rank : ℂ) = (F.rank : ℂ) := by
    rw [← projector_trace hd,← projector_trace hf,pull,trace_mul_comm,← Matrix.mul_assoc,
      hr,Matrix.one_mul]
  exact_mod_cast ht

def visits (K : Writer) (E F Q : Op) : Prop :=
  ∀ x y, K (x,y) = (reflect E *ᵥ (Qᴴ *ᵥ y), reflect F *ᵥ (Q *ᵥ x))

theorem square {K : Writer} (hk : visits K E F Q) (hq : Qᴴ * Q = 1) :
    ∀ x, K (K (x,0)) = ((reflect E * reflect (pull Q F)) *ᵥ x,0) := by
  have hh : Qᴴ * reflect F * Q = reflect (pull Q F) := by
    rw [reflect,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hq,
      Matrix.mul_add,Matrix.add_mul,reflect,pull]
  intro x
  rw [hk x 0,hk]
  simp only [mulVec_zero,mulVec_mulVec,← hh,Matrix.mul_assoc]

theorem trace_bound (he : Sharp E) (hf : Sharp F) (re : E.rank = 2) (rf : F.rank = 6) :
    ‖(reflect E * reflect F).trace‖ ≤ 8 := by
  have h := (protect he hf re rf).1
  rw [fidelity,norm_div] at h
  norm_num at h
  nlinarith

theorem repeated {K : Writer} (hk : visits K E F Q) (hq : Qᴴ * Q = 1)
    (hr : Q * Qᴴ = 1) (he : Sharp E) (hf : Sharp F) (re : E.rank = 2) (rf : F.rank = 6) :
    let U := reflect E * reflect (pull Q F)
    (∀ x, K (K (x,0)) = (U *ᵥ x,0)) ∧
    (hasPhase K 1 ∧ hasPhase K (-1) ∧ hasPhase K Complex.I ∧ hasPhase K (-Complex.I)) ∧
    ‖U.trace‖ ≤ 8 ∧ fidelity U ≤ 1/4 ∧ (fidelity U = 1/4 ↔ pull Q F * E = E) := by
  obtain ⟨hd,rd⟩ := transport hr hf
  have hs := square hk hq
  have haz : ∀ x, (K (x,0)).1 = 0 := by
    intro x
    simp [hk x 0]
  rw [rf] at rd
  exact ⟨hs,phases K haz hs hd re rd,trace_bound he hd re rd,protect he hd re rd⟩

theorem containment (hf : Sharp F) :
    F * E = E ↔ LinearMap.range E.mulVecLin ≤ LinearMap.range F.mulVecLin := by
  constructor
  · rintro h _ ⟨x,rfl⟩
    exact ⟨E *ᵥ x, by simp only [Matrix.mulVecLin_apply,mulVec_mulVec,h]⟩
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨y,hy⟩ := h (LinearMap.mem_range_self E.mulVecLin (Pi.single i 1))
    rw [Matrix.mulVecLin_apply,Matrix.mulVecLin_apply] at hy
    rw [← mulVec_mulVec,← hy,mulVec_mulVec,hf.twice]

theorem twice (he : Sharp E) : reflect E * reflect E = 1 := by
  simp only [reflect,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    Matrix.mul_add,Matrix.add_mul,he.twice]
  abel

/-- Saturation forces two repeated returns to restore every legal vector. -/
theorem restoration (he : Sharp E) (hf : Sharp F) (re : E.rank = 2) (rf : F.rank = 6)
    (h : fidelity (reflect E * reflect F) = 1/4) :
    (reflect E * reflect F)^2 = 1 := by
  have hc := commute he hf ((protect he hf re rf).2.mp h)
  rw [sq,Matrix.mul_assoc,← Matrix.mul_assoc (reflect F),← hc.eq,
    Matrix.mul_assoc (reflect E) (reflect F),twice hf,Matrix.mul_one,twice he]

/-- A writer attaining the bound restores both halves in four visits.
The phase i rules out restoration in two visits. -/
theorem four_visits {K : Writer} (hk : visits K E F Q) (hq : Qᴴ * Q = 1)
    (hr : Q * Qᴴ = 1) (he : Sharp E) (hf : Sharp F) (re : E.rank = 2) (rf : F.rank = 6)
    (h : fidelity (reflect E * reflect (pull Q F)) = 1/4) :
    (∀ w, K (K (K (K w))) = w) ∧ ¬ (∀ w, K (K w) = w) := by
  obtain ⟨hd,rd⟩ := transport hr hf
  rw [rf] at rd
  have hs := square hk hq
  have h4 := restoration he hd re rd h
  rw [sq] at h4
  have legal (x : State) : K (K (K (K (x,0)))) = (x,0) := by
    rw [hs,hs,mulVec_mulVec,h4,one_mulVec]
  constructor
  · rintro ⟨x,y⟩
    have reach : K (Qᴴ *ᵥ (reflect F *ᵥ y),0) = (0,y) := by
      rw [hk,mulVec_zero,mulVec_zero,mulVec_mulVec _ Q Qᴴ,hr,one_mulVec,
        mulVec_mulVec,twice hf,one_mulVec]
    have other : K (K (K (K (0,y)))) = (0,y) := by
      rw [← reach,legal]
    have split : (x,y) = (x,0) + (0,y) := by simp
    rw [split,map_add,map_add,map_add,map_add,legal,other]
  · intro h2
    obtain ⟨w,hn,hw⟩ := (repeated hk hq hr he hf re rf).2.1.2.2.1
    have h0 := h2 w
    rw [hw,map_smul,hw,smul_smul,← sq,Complex.I_sq] at h0
    exact (show (-1 : ℂ) ≠ 1 by norm_num)
      (smul_left_injective ℂ hn (h0.trans (one_smul ℂ w).symm))

end Distinctions.Observer.WriterOmission
