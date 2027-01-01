module

public import Distinctions.Observer.RawPairs
public import Distinctions.Observer.RawScore

@[expose] public section

/-!
# From crossed connections to sharp score bounds

We use finite launch averages and allow their boundary losses to
tend to zero. Existence of those averages remains a separate input.
-/

noncomputable section
namespace Distinctions.Observer.RawService

open RawPairs RawScore
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι τ : Type*}

theorem three_terms {a b c : E} (hab : ⟪a, b⟫ = 0) (hac : ⟪a, c⟫ = 0)
    (hbc : ⟪b, c⟫ = 0) (u v : ℝ) :
    ‖u • a + v • b - (u+v) • c‖ ^ 2 =
      u^2 * ‖a‖^2 + v^2 * ‖b‖^2 + (u+v)^2 * ‖c‖^2 := by
  simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_left, real_inner_smul_left,
    real_inner_smul_right, hab, hac, hbc, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

variable [Fintype ι] {l : ι → Leads E} {K : E →ₗ[ℝ] F} {z : ι → E}
    {i j k : ι} {δ : ℝ}

/-- Three different routes at one launch, before any averaging. -/
theorem plane (hp : 3 ≤ Fintype.card ι) (h : Reader l K z)
    (ho : ∀ r s, r ≠ s → ⟪short (l r), short (l s)⟫ = 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (u v : ℝ) :
    u^2 * ‖K (z i)‖^2 + v^2 * ‖K (z j)‖^2 + (u+v)^2 * ‖K (z k)‖^2 ≤
      3/2 * (‖(l i).hit‖^2 * u^2 + ‖(l j).hit‖^2 * v^2 + ‖(l k).hit‖^2 * (u+v)^2) := by
  obtain ⟨b, hb⟩ := compressed hp h
  obtain ⟨slot, sep, hn, _⟩ := h.safe
  have hm (r s : ι) (hrs : r ≠ s) := sep r s hrs _ (hn r) _ (hn s)
  have he : K (u • short (l i) + v • short (l j) - (u+v) • short (l k)) =
      u • K (z i) + v • K (z j) - (u+v) • K (z k) := by
    rw [hb i, hb j, hb k, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_sub]
    congr 1
    simp only [smul_add, add_smul]
    abel
  have hx := pow_le_pow_left₀ (norm_nonneg _)
    (h.contract (u • short (l i) + v • short (l j) - (u+v) • short (l k))) 2
  rw [he, three_terms (hm i j hij) (hm i k hik) (hm j k hjk),
    three_terms (ho i j hij) (ho i k hik) (ho j k hjk), short_sq, short_sq, short_sq] at hx
  linarith

/-- Finite weighted launches. Only the mean movement per normal job
is constrained. The contraction and the common background may vary. -/
structure Service (l : ι → Leads E) (K : τ → E →ₗ[ℝ] F) (z : τ → ι → E)
    (s : Finset τ) (p : τ → ℝ) (δ : ℝ) : Prop where
  many : 3 ≤ Fintype.card ι
  total : ∑ i, ‖(l i).hit‖^2 ≤ 1
  disjoint : ∀ i j, i ≠ j → ⟪short (l i), short (l j)⟫ = 0
  reader : ∀ t ∈ s, Reader l (K t) (z t)
  positive : ∀ t ∈ s, 0 ≤ p t
  mass : ∑ t ∈ s, p t = 1
  average : ∀ i, (1-δ)/2 ≤ ∑ t ∈ s, p t * ‖K t (z t i)‖^2

variable {A : τ → E →ₗ[ℝ] F} {job : τ → ι → E} {s : Finset τ} {p : τ → ℝ}

open Finset

theorem pairs (h : Service l A job s p δ) (i j : ι) (hij : i ≠ j) :
    1-δ ≤ 3/2 * (‖(l i).hit‖^2 + ‖(l j).hit‖^2) := by
  have hx := sum_le_sum (s := s) fun t ht => mul_le_mul_of_nonneg_left
    (movement h.many (h.reader t ht) hij (h.disjoint i j hij)) (h.positive t ht)
  simp only [mul_add (p _), sum_add_distrib, ← sum_mul, h.mass, one_mul] at hx
  linarith only [h.average i, h.average j, hx]

theorem selection (h : Service l A job s p 0) :
    Fintype.card ι = 3 ∧ (∑ i, ‖(l i).hit‖^2) = 1 ∧
    (∀ i, ‖(l i).hit‖^2 = 1/3) ∧
    ∀ i j, score (‖(l i).hit‖^2) (‖(l j).hit‖^2) = 2/27 := by
  obtain ⟨hc, hs, he⟩ := equal_thirds h.many h.total (pairs h)
  refine ⟨hc, hs, he, fun i j => ?_⟩
  rw [he, he, score]
  norm_num

/-- Averaging the complete contrast keeps all directions in the plane. -/
theorem contrast (h : Service l A job s p δ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Contrast (‖(l i).hit‖^2) (‖(l j).hit‖^2) (‖(l k).hit‖^2) δ := by
  intro u v
  have hx := sum_le_sum (s := s) fun t ht => mul_le_mul_of_nonneg_left
    (plane h.many (h.reader t ht) h.disjoint hij hik hjk u v) (h.positive t ht)
  simp only [mul_add (p _), sum_add_distrib, mul_left_comm (p _) (u^2),
    mul_left_comm (p _) (v^2), mul_left_comm (p _) ((u+v)^2), ← mul_sum, ← sum_mul,
    h.mass, one_mul] at hx
  linarith only [hx, mul_le_mul_of_nonneg_left (h.average i) (sq_nonneg u),
    mul_le_mul_of_nonneg_left (h.average j) (sq_nonneg v),
    mul_le_mul_of_nonneg_left (h.average k) (sq_nonneg (u+v))]

/-- Boundary losses of finite launch samples may approach zero without
any one sample attaining zero. The weights and payload stay fixed. -/
def Approaches (l : ι → Leads E) (A : τ → E →ₗ[ℝ] F) (job : τ → ι → E) (δ : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ s p, Service l A job s p (δ+t)

theorem limit_pairs (h : Approaches l A job δ) (i j : ι) (hij : i ≠ j) :
    1-δ ≤ 3/2 * (‖(l i).hit‖^2 + ‖(l j).hit‖^2) := by
  apply le_of_forall_pos_le_add
  intro t ht
  obtain ⟨_, _, hs⟩ := h t ht
  linarith only [pairs hs i j hij]

theorem exact_limit (h : Approaches l A job 0) :
    Fintype.card ι = 3 ∧ (∑ i, ‖(l i).hit‖^2) = 1 ∧
    (∀ i, ‖(l i).hit‖^2 = 1/3) ∧
    ∀ i j, score (‖(l i).hit‖^2) (‖(l j).hit‖^2) = 2/27 := by
  obtain ⟨_, _, hs⟩ := h 1 one_pos
  obtain ⟨hc, ht, he⟩ := equal_thirds hs.many hs.total (limit_pairs h)
  refine ⟨hc, ht, he, fun i j => ?_⟩
  rw [he, he, score]
  norm_num

/-- Every moving pair has the sharp scalar lower bound. The score
itself is evaluated on a fixed payload or scalar sector. -/
theorem lower (h : Approaches l A job δ) (hd : δ < 1/4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Fintype.card ι = 3 ∧ margin δ ≤ score (‖(l i).hit‖^2) (‖(l j).hit‖^2) := by
  classical
  obtain ⟨_, _, hs⟩ := h 1 one_pos
  refine ⟨three hs.many hs.total (limit_pairs h) hd, score_lower (z := ‖(l k).hit‖^2) ?_ ?_⟩
  · have hu := sum_le_sum_of_subset_of_nonneg (f := fun r => ‖(l r).hit‖^2)
      (subset_univ {i,j,k}) (fun r _ _ => sq_nonneg _)
    simp [hij, hik, hjk] at hu
    linarith only [hu, hs.total]
  · apply le_of_forall_pos_le_add
    intro t ht
    obtain ⟨_, _, ha⟩ := h t ht
    exact contrast_iff.mp (contrast ha hij hik hjk)

end Distinctions.Observer.RawService
