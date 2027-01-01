module

public import Distinctions.Observer.FirstExperiment

@[expose] public section

/-!
# Coherent memory waiting for one fault

At each date take one history for each count of negative pulses,
finishing with a positive pulse. Each history can carry a different
finite mixture in the returning space. The two writes, private system
and binary answer must be common at that date. There is no requirement
on service after the first hit.
-/

noncomputable section
namespace Distinctions.Observer.FirstRows
open Matrix FirstCorner FirstDecision FirstPacking FiniteMatrixQuantum Real

variable {I : Type} [Fintype I] {N T : ℕ} {ε : ℝ}

/-- The pulse inventory at date N is 0 through N-1 negative pulses.
All are tested with the same interface. The phase convention is in
FirstPacking.phase and the change of basis is in FirstAxes. -/
def Served (I : Type) [Fintype I] (N : ℕ) (ε : ℝ) : Prop :=
  ∃ (K L : Type) (_ : Fintype K) (_ : DecidableEq K) (_ : Fintype L)
    (A B : FirstSlice.Write I K) (E : Op (Word × K)) (q : ℕ → L → ℝ) (p : ℕ → L → I → ℂ),
    Date N ε A B E q p

theorem Served.reduce (h : Served I N ε) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K)
      (p : ℕ → I → ℂ) (X : ℕ → Coeff K) (U V : ℕ → Write) (F : ℕ → Op (Word × K)),
      (∀ i < N, star (p i) ⬝ᵥ p i = 1) ∧
      (∀ i j, star (p i) ⬝ᵥ p j = (X j * (X i)ᴴ).trace) ∧
      Service N (4*ε) X U V F := by
  obtain ⟨K,L,_,_,_,A,B,E,q,p,ha⟩ := h
  obtain ⟨f,hu,he⟩ := ha.select
  obtain ⟨U,V,W,hU,hV,ho,hA,hB,hp⟩ := ha.privacy.plane
  let X := fun i => send W (f i)
  let D := axes N
  let F := fun i => readIn (D i) E
  have hz (i : ℕ) (hi : i < N) (s : Bool) :
      loss (F i) (D i * V * X i) s ≤ 4*ε := by
    rw [Matrix.mul_assoc,← hA]
    exact he i hi (false,s)
  have hw (i : ℕ) (hi : i < N) (s : Bool) :
      loss (1-F i) (D i * U * X i) s ≤ 4*ε := by
    rw [Matrix.mul_assoc,← hB]
    exact he i hi (true,s)
  have same (i : ℕ) (Z : Matrix Word K ℂ) :
      loss (F i) (D i * Z) false = loss E Z false :=
    read_fixed (axes_unit N i) (axes_fixed N i) E Z
  have other (i : ℕ) (Z : Matrix Word K ℂ) :
      loss (1 - F i) (D i * Z) false = loss (1-E) Z false := by
    rw [← read_fixed (axes_unit N i) (axes_fixed N i) (1-E) Z,read_sub (axes_unit N i)]
  have eff (i : ℕ) := read_valid (axes_unit N i) ha.positive ha.negative
  refine ⟨K,inferInstance,inferInstance,f,X,fun i => D i * U,fun i => D i * V,F,hu,
    fun i j => (hp (f i) (f j)).symm,?_⟩
  refine ⟨fun i _ => (change_basis U U (axes_unit N i)).trans hU,
    fun i _ => (change_basis V V (axes_unit N i)).trans hV,
    fun i _ => (change_basis V U (axes_unit N i)).trans ho,
    fun i j _ _ => axes_change N i j U,fun i j _ _ => axes_change N i j V,
    fun i hi => (hp _ _).trans (hu i hi.1),
    fun i _ => (eff i).1,fun i _ => (eff i).2,fun i hi => hz i hi.1,
    fun i hi => hw i hi.1,?_,?_⟩
  · intro i j _ hj
    have hc := hz j hj.1 false
    rw [Matrix.mul_assoc,same] at hc
    rwa [Matrix.mul_assoc,same]
  · intro i j _ hj
    have hc := hw j hj.1 false
    rw [Matrix.mul_assoc,other] at hc
    rwa [Matrix.mul_assoc,other]

variable {D : ℕ}

/-- Only the span in use on a given date is subject to privacy. -/
def Supports (D T : ℕ) (ε : ℝ) : Prop :=
  ∀ N, 5 ≤ N → N ≤ T →
    ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ D ∧ Served I N ε

/-- Embed selected vectors, without having to extend the physical write. -/
theorem extend_inner (f : I ↪ Fin D) (x y : I → ℂ) :
    star (Function.extend f x 0) ⬝ᵥ Function.extend f y 0 = star x ⬝ᵥ y := by
  classical
  unfold dotProduct
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f)) (by
    intro a _ ha
    have hm : ¬ ∃ i, f i = a := by simpa using ha
    simp [Function.extend_apply' (f := ⇑f) x (0 : Fin D → ℂ) a hm])]
  rw [Finset.sum_map]
  simp [f.injective.extend_apply]

theorem Supports.frames (h : Supports D T ε) (he : 0 ≤ ε) (hu : ε ≤ 1/896000000) :
    Framed (Fin D) T ε := by
  have hd : 4*√(56*ε) ≤ 1/1000 := by
    nlinarith [sq_sqrt (by positivity : 0 ≤ 56*ε)]
  have heq : (4*√(56*ε))^2 = 224*(4*ε) := by
    rw [mul_pow,sq_sqrt (by positivity)]
    ring
  intro N hn ht
  obtain ⟨J,_,hc,hsrv⟩ := h N hn ht
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card J ≤ Fintype.card (Fin D) by simpa using hc)
  obtain ⟨K,_,_,p,X,U,V,F,hh,ho,hs⟩ := hsrv.reduce
  refine ⟨fun i => Function.extend f (p i) 0,fun i hi => (extend_inner f _ _).trans (hh i hi),?_⟩
  intro i hi j hj ai aj _
  rw [extend_inner,ho]
  exact hs.pair hn (by positivity) hd heq ⟨hi,ai⟩ ⟨hj,aj⟩

theorem Supports.dimension (h : Supports D T ε) (hd : 0 < D) (he : 0 < ε) :
    min (T:ℝ) (1 / √ε) / 756000 ≤ D := by
  by_cases hu : ε ≤ 1/896000000
  · letI : Nonempty (Fin D) := ⟨⟨0,hd⟩⟩
    simpa using converse (h.frames he.le hu) he hu
  have hb : 1/756000 ≤ √ε := Real.le_sqrt_of_sq_le (by linarith)
  have hi : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D from hd)
  apply le_trans _ hi
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 756000)]
  apply (min_le_right _ _).trans
  rw [div_le_iff₀ (by positivity : 0 < √ε)]
  linarith

theorem Supports.perfect (h : Supports D T 0) : T / 5 ≤ D := by
  simpa using exact_service (h.frames le_rfl (by norm_num))

/-- Specialization to one register throughout. -/
def Waits (I : Type) [Fintype I] (T : ℕ) (ε : ℝ) : Prop :=
  ∀ N, 5 ≤ N → N ≤ T → Served I N ε

theorem Waits.supports (h : Waits I T ε) : Supports (Fintype.card I) T ε :=
  fun N hn ht => ⟨I,inferInstance,le_rfl,h N hn ht⟩

theorem Waits.fixed_dimension [Nonempty I] (h : Waits I T ε) (he : 0 < ε) :
    min (T:ℝ) (1 / √ε) / 756000 ≤ Fintype.card I :=
  h.supports.dimension Fintype.card_pos he

theorem Waits.fixed_perfect (h : Waits I T 0) : T / 5 ≤ Fintype.card I :=
  h.supports.perfect

end Distinctions.Observer.FirstRows
