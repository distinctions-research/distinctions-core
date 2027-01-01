module

public import Distinctions.Observer.FormationResource
public import Distinctions.Observer.FormationTriplet
public import Distinctions.Observer.FormationYield
public import Distinctions.Observer.FormationSpectral
public import Distinctions.Observer.ResourceBound
public import Distinctions.Observer.FormationCurve
public import Distinctions.Core.FiniteMatrixQuantum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The price of a reliable report

Two labs share one maximally entangled pair. Both answers of their
enlarged test must stay positive under partial transpose. Contracting
the pair costs one factor of its dimension, and the incident ensemble
another factor of sixteen. The bound is on joint success, so a reader
that never reports is included.
-/

noncomputable section
namespace Distinctions.Observer.FormationExchange.ResourcePair

open Matrix SeparatedRead
open scoped ComplexOrder

theorem ray_trace (E : Op) (v : Index → ℂ) :
    (E * ray v).trace = star v ⬝ᵥ (E *ᵥ v) := by
  simp only [trace,diag_apply,mul_apply,ray,of_apply,dotProduct,Pi.star_apply,mulVec,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by ring

theorem pos {E G : Op} (h : E.PosSemidef) (hg : G.PosSemidef) : 0 ≤ (E*G).trace.re := by
  obtain ⟨C,rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp h
  rw [Matrix.mul_assoc,trace_mul_comm]
  exact FiniteMatrixQuantum.trace_re_nonneg (hg.mul_mul_conjTranspose_same C)

variable {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]

theorem lower {T : Test K} (ht : (pt T).PosSemidef) (hc : (1-pt T).PosSemidef) :
    -(3 * ((Fintype.card K : ℝ)-1)/2) ≤
      (block T * pt (ray triplet)).trace.re / Fintype.card K := by
  rw [← pairing,involution,crossing]
  simp only [Matrix.sum_mul,trace_sum,Complex.re_sum,ray_trace,← lift_form]
  apply Resource.bound ht hc (fun a b : K => copy a b *ᵥ triplet)
  · intro a b
    simp [copies,triplet_norm]
  · intro a b h
    simp [copies,h]

theorem budget {T : Test K} (hT : T.PosSemidef) (ht : (pt T).PosSemidef)
    (hc : (1-pt T).PosSemidef) :
    4 * singleMass (block T) ≤ 2 * mass (block T) +
      3 * ((Fintype.card K : ℝ)-1) * Fintype.card K := by
  have hk : 0 < (Fintype.card K : ℝ) := by positivity
  have he : (block T).PosSemidef := hT.conjTranspose_mul_mul_same _
  obtain ⟨u,h⟩ := split_swap
  have hw := congrArg (fun Z : Op => (block T * Z).trace.re) h
  norm_num [Matrix.mul_add, Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul,Complex.mul_re] at hw
  have hpos : 0 ≤ (block T * ray u).trace.re := by
    rw [ray_trace]
    exact he.re_dotProduct_nonneg _
  linarith only [accounting (block T),hw,hpos,(le_div_iff₀ hk).mp (lower ht hc)]

def reports (T : Test K) : ℝ := mass (block T) / (16 * Fintype.card K)
def hits (T : Test K) : ℝ := singleMass (block T) / (16 * Fintype.card K)

omit [Nonempty K] in
theorem complement (T : Test K) :
    block (1-T) = (Fintype.card K : ℂ) • (1 : Op) - block T := by
  rw [← unit]
  simp only [block,Matrix.mul_sub,Matrix.sub_mul]

theorem caps {T : Test K} (hT : T.PosSemidef) (hN : (1-T).PosSemidef) :
    hits T ≤ reports T ∧ hits T ≤ 3/8 := by
  have hk : 0 < (Fintype.card K : ℝ) := by positivity
  have he : (block T).PosSemidef := hT.conjTranspose_mul_mul_same _
  have hn : (block (1-T)).PosSemidef := hN.conjTranspose_mul_mul_same _
  constructor
  · unfold hits reports
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := pos he ((posSemidef_self_mul_conjTranspose mean).add
      (posSemidef_self_mul_conjTranspose mixed))
    have sub : effect mean + effect mixed = 1 - F := by rw [← total,add_sub_cancel_left]
    change 0 ≤ (block T * (effect mean + effect mixed)).trace.re at h
    rw [sub,Matrix.mul_sub,Matrix.mul_one,trace_sub,Complex.sub_re] at h
    exact sub_nonneg.mp h
  · have h := pos hn ((posSemidef_self_mul_conjTranspose X).add
      (posSemidef_self_mul_conjTranspose Y))
    change 0 ≤ (block (1-T) * F).trace.re at h
    rw [complement,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,trace_sub,trace_smul,tr_F] at h
    norm_num [smul_eq_mul,Complex.mul_re] at h
    unfold hits singleMass
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 16 * Fintype.card K)).mpr
    linarith

theorem frontier {T : Test K} (hT : T.PosSemidef) (hN : (1-T).PosSemidef)
    (ht : (pt T).PosSemidef) (hc : (1-pt T).PosSemidef) :
    hits T ≤ FormationCurve.V (min (Fintype.card K) 3) (reports T) := by
  have hk : 0 < (Fintype.card K : ℝ) := by positivity
  have he : (block T).PosSemidef := hT.conjTranspose_mul_mul_same _
  have hn : (block (1-T)).PosSemidef := hN.conjTranspose_mul_mul_same _
  rw [complement] at hn
  have hs := spectral_bound (t := (Fintype.card K : ℝ)) he (by simpa using hn)
  obtain ⟨hy,hz⟩ := caps hT hN
  refine le_min hy (le_min ?_ hz)
  unfold hits reports
  rw [show mass (block T) / (16 * Fintype.card K) / 2 =
      mass (block T) * 2⁻¹ / (16 * Fintype.card K) by ring, div_le_iff₀ (by positivity : (0:ℝ) < 16 * Fintype.card K),
    add_mul]
  have eq : mass (block T) * 2⁻¹ / (16 * Fintype.card K) * (16 * Fintype.card K) =
      mass (block T) * 2⁻¹ := div_mul_cancel₀ _ (by positivity)
  rw [eq]
  rcases le_total (Fintype.card K) 3 with h|h
  · rw [min_eq_left h]
    linarith only [budget hT ht hc]
  · rw [min_eq_right h]
    push_cast
    linarith only [hs]

open FormationCurve

/-- The same middle segment limits certainty at low yield and full
coverage at high yield. The dimension saturates at three. -/
theorem endpoints {T : Test K} (hT : T.PosSemidef) (hN : (1-T).PosSemidef)
    (ht : (pt T).PosSemidef) (hc : (1-pt T).PosSemidef) :
    (hits T = reports T → reports T ≤ certainYield (min (Fintype.card K) 3)) ∧
    (hits T = 3/8 → fullYield (min (Fintype.card K) 3) ≤ reports T) := by
  have h := (le_min_iff.mp (le_min_iff.mp (frontier hT hN ht hc)).2).1
  unfold fullYield certainYield
  constructor <;> intro he <;> linarith

/-- Perturbations are in the two joint frequencies. A bound on
conditional confidence would also need a positive reporting rate. -/
theorem approximate {T : Test K} (hT : T.PosSemidef) (hN : (1-T).PosSemidef)
    (ht : (pt T).PosSemidef) (hc : (1-pt T).PosSemidef)
    {y z δ ε : ℝ} (hy : |y - reports T| ≤ δ) (hz : |z - hits T| ≤ ε)
    (hzy : z ≤ y) :
    z ≤ V (min (Fintype.card K) 3) y + δ/2 + ε := by
  have hd := (abs_le.mp hy).1
  have hd0 : 0 ≤ δ := le_trans (abs_nonneg _) hy
  have he := (abs_le.mp hz).2
  have he0 : 0 ≤ ε := le_trans (abs_nonneg _) hz
  have h := le_min_iff.mp (le_min_iff.mp (frontier hT hN ht hc)).2
  rw [← sub_le_iff_le_add,← sub_le_iff_le_add]
  exact le_min (by linarith) (le_min (by linarith [h.1]) (by linarith [h.2]))

end Distinctions.Observer.FormationExchange.ResourcePair
