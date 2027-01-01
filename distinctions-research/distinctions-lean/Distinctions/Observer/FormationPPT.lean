module

public import Distinctions.Observer.FormationMix
public import Distinctions.Observer.FormationLift
public import Distinctions.Observer.FormationBell

@[expose] public section

/-!
# From a matter effect to a measurement with a shared pair

Use E on the entangled line and a fair coin on its orthogonal
complement. Transposing one laboratory splits the result into
symmetric and antisymmetric ancillary sectors. Each coefficient
is positive precisely within the corresponding matter budget.
-/

noncomputable section
namespace Distinctions.Observer.FormationExchange.ResourcePair

open Matrix SeparatedRead
open scoped ComplexOrder

variable {K : Type}

theorem tens_add (E F : Op) (G : Joint K K) :
    tens (E+F) G = tens E G + tens F G := by ext; simp [tens,add_mul]

theorem tens_sub (E F : Op) (G : Joint K K) :
    tens (E-F) G = tens E G - tens F G := by ext; simp [tens,sub_mul]

theorem tens_scale (r : ℝ) (E : Op) (G : Joint K K) :
    tens (r • E) G = r • tens E G := by ext; simp [tens]; ring

theorem add_tens (E : Op) (G H : Joint K K) :
    tens E (G+H) = tens E G + tens E H := by ext; simp [tens,mul_add]

theorem sub_tens (E : Op) (G H : Joint K K) :
    tens E (G-H) = tens E G - tens E H := by ext; simp [tens,mul_sub]

theorem scale_tens (r : ℝ) (E : Op) (G : Joint K K) :
    tens E (r • G) = r • tens E G := by ext; simp [tens]; ring

theorem turn_tens (E : Op) (G : Joint K K) :
    pt (tens E G) = tens (pt E) (pt G) := rfl

variable [DecidableEq K]

theorem tens_one : tens 1 (1 : Joint K K) = 1 := by
  ext ⟨⟨i,a⟩,j,b⟩ ⟨⟨k,c⟩,l,d⟩
  simp [tens,Matrix.one_apply,ite_mul,mul_ite]
  split_ifs <;> simp_all

variable [Fintype K]

def raw (E : Op) (K : Type) [DecidableEq K] [Fintype K] : Test K :=
  (2:ℝ) • tens E (bell K) +
    tens 1 ((Fintype.card K : ℝ) • (1 : Joint K K) - bell K)

theorem raw_sum (E : Op) :
    raw E K + raw (1-E) K = (2*(Fintype.card K : ℝ)) • (1 : Test K) := by
  simp only [raw,tens_sub,sub_tens,scale_tens,tens_one]
  module

theorem raw_turn (E : Op) :
    pt (raw E K) =
      tens ((((Fintype.card K : ℝ)-1)/2) • (1 : Op) + pt E) (1 + pt (bell K)) +
      tens ((((Fintype.card K : ℝ)-1)/2) • (1 : Op) + (1-pt E)) (1 - pt (bell K)) := by
  simp only [raw,turn_scale,turn_add,turn_tens,turn_sub,turn_one,tens_add,tens_sub,
    tens_scale,add_tens,sub_tens,scale_tens,tens_one]
  module

theorem raw_valid [Nonempty K] {E : Op} (h : Ready (((Fintype.card K : ℝ)-1)/2) E) :
    (raw E K).PosSemidef ∧ (pt (raw E K)).PosSemidef := by
  have hb : ∀ i j : K × K, bell K i j =
      (if i.1=i.2 then 1 else 0 : ℂ) * (if j.1=j.2 then 1 else 0 : ℂ) := by
    intro i j
    simp [bell,ite_mul,mul_ite]
    split_ifs <;> simp_all
  obtain ⟨h1,h2,h3,h4⟩ := pair_psd hb
  constructor
  · unfold raw
    refine (scale (by norm_num : (0:ℝ) ≤ 2) (tens_pos h.1 h1)).add
      (tens_pos PosSemidef.one ?_)
    simpa only [Nat.cast_smul_eq_nsmul] using h2
  · rw [raw_turn]
    exact (tens_pos h.2.2.1 h3).add (tens_pos h.2.2.2 h4)

theorem Ready.other {b : ℝ} {E : Op} (h : Ready b E) : Ready b (1-E) := by
  unfold Ready
  rw [turn_sub,turn_one,sub_sub_cancel,sub_sub_cancel]
  exact ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

def supply (E : Op) (K : Type) [DecidableEq K] [Fintype K] :=
  (2*(Fintype.card K : ℝ))⁻¹ • raw E K

variable [Nonempty K]

theorem supply_other (E : Op) :
    1 - supply E K = supply (1-E) K := by
  rw [sub_eq_iff_eq_add',supply,supply,← smul_add,raw_sum,inv_smul_smul₀ (by positivity)]

def PPT (T : Test K) : Prop :=
  T.PosSemidef ∧ (1-T).PosSemidef ∧ (pt T).PosSemidef ∧ (1-pt T).PosSemidef

theorem supply_valid {E : Op} (h : Ready (((Fintype.card K : ℝ)-1)/2) E) :
    PPT (supply E K) := by
  have r : 0 ≤ (2*(Fintype.card K : ℝ))⁻¹ := by positivity
  have this (G : Op) (hg : Ready (((Fintype.card K : ℝ)-1)/2) G) :
      (supply G K).PosSemidef ∧ (pt (supply G K)).PosSemidef := by
    rw [supply,turn_scale]
    exact ⟨scale r (raw_valid hg).1,scale r (raw_valid hg).2⟩
  obtain ⟨a,b⟩ := this E h
  obtain ⟨c,d⟩ := this (1-E) h.other
  rw [← supply_other] at c d
  rw [turn_sub,turn_one] at d
  exact ⟨a,c,b,d⟩

omit [Nonempty K] in
theorem block_linear (T U : Test K) (r : ℝ) :
    block (T+U) = block T + block U ∧ block (T-U) = block T - block U ∧
    block (r • T) = r • block T := by
  simp only [block,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,and_self]

theorem effective (E : Op) : block (supply E K) = (Fintype.card K : ℝ) • E := by
  have hs (T : Test K) (r : ℝ) := (block_linear T T r).2.2
  have ha (T U : Test K) := (block_linear T U 1).1
  have hb (T U : Test K) := (block_linear T U 1).2.1
  rw [supply,raw,sub_tens,scale_tens,hs,ha,hs,block_bell,hb,hs,block_one,block_bell]
  ext i j
  simp only [smul_apply,Complex.real_smul,smul_eq_mul,add_apply,sub_apply]
  push_cast
  have hk : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  ring

end Distinctions.Observer.FormationExchange.ResourcePair
