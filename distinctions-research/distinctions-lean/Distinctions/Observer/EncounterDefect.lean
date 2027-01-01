module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# The loss kernel of a repeated contraction

Both ends of a comparison use the same matrix. Unfold them
together until the shorter record reaches its initial state.
A loss at distance r from the end carries all r subsequent
signals, so every correction is itself a Gram matrix.
-/

noncomputable section
namespace Distinctions.Observer.EncounterDefect
open Matrix Finset
open scoped ComplexOrder

variable {M Q I : Type} [Fintype M] [Fintype Q]

def pair {E : Type} [Fintype E] (x y : E → ℂ) := star x ⬝ᵥ y

def tensor {E : Type} (x : E → ℂ) (u : Q → ℂ) : E × Q → ℂ :=
  fun i => x i.1 * u i.2

theorem tensor_pair {E : Type} [Fintype E] (x y : E → ℂ) (u v : Q → ℂ) :
    pair (tensor x u) (tensor y v) = pair x y * pair u v := by
  simp only [pair, dotProduct, Fintype.sum_prod_type, sum_mul, mul_sum, Pi.star_apply,
    tensor, star_mul']
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

variable (A : Matrix M (M × Q) ℂ) (c : M → ℂ)
  (u v : ℕ → Q → ℂ) (D : Matrix (M × Q) (M × Q) ℂ)

theorem split [DecidableEq M] [DecidableEq Q] (h : 1 - Aᴴ * A = Dᴴ * D) (x y : M × Q → ℂ) :
    pair x y = pair (A *ᵥ x) (A *ᵥ y) + pair (D *ᵥ x) (D *ᵥ y) := by
  simp only [pair, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  rw [← dotProduct_add, ← add_mulVec, ← h, add_sub_cancel, one_mulVec]

def memory : ℕ → M → ℂ
  | 0 => c
  | t+1 => A *ᵥ tensor (memory t) (u t)

def boundary : ℕ → ℕ → ℂ
  | 0, s => pair c (memory A c v s)
  | t+1, 0 => pair (memory A c u (t+1)) c
  | t+1, s+1 => boundary t s * pair (u t) (v s)

/-- Coordinates for the loss space tensored with r further signals. -/
def space (M Q : Type) [Fintype M] [Fintype Q] : ℕ → Σ T : Type, Fintype T
  | 0 => ⟨M × Q, inferInstance⟩
  | r+1 =>
    letI := (space M Q r).2
    ⟨(space M Q r).1 × Q, inferInstance⟩

instance indices (r : ℕ) : Fintype (space M Q r).1 := (space M Q r).2

def loss : (r : ℕ) → ℕ → (space M Q r).1 → ℂ
  | _, 0 => 0
  | 0, t+1 => D *ᵥ tensor (memory A c u t) (u t)
  | r+1, t+1 => tensor (loss r t) (u t)

def correction (r t s : ℕ) :=
  pair (loss A c u D r t) (loss A c v D r s)

theorem next (r t s : ℕ) :
    correction A c u v D (r+1) (t+1) (s+1) =
      correction A c u v D r t s * pair (u t) (v s) := by
  exact tensor_pair (loss A c u D r t) (loss A c v D r s) _ _

theorem telescope [DecidableEq M] [DecidableEq Q] (h : 1 - Aᴴ * A = Dᴴ * D)
    (N t s : ℕ) (ht : t ≤ N) (hs : s ≤ N) :
    boundary A c u v t s - pair (memory A c u t) (memory A c v s) =
      ∑ r ∈ range N, correction A c u v D r t s := by
  induction N generalizing t s with
  | zero =>
    have h₁ : t = 0 := Nat.eq_zero_of_le_zero ht
    have h₂ : s = 0 := Nat.eq_zero_of_le_zero hs
    simp [h₁,h₂,boundary,memory]
  | succ N ih =>
    cases t with
    | zero => simp [boundary,memory,correction,loss,pair]
    | succ t =>
      cases s with
      | zero => simp [boundary,memory,correction,loss,pair]
      | succ s =>
        rw [sum_range_succ']
        simp only [next, ← sum_mul, ← ih t s (Nat.le_of_succ_le_succ ht)
          (Nat.le_of_succ_le_succ hs), boundary]
        have e := split A D h (tensor (memory A c u t) (u t)) (tensor (memory A c v s) (v s))
        rw [tensor_pair] at e
        simp only [correction,loss,memory]
        linear_combination e

def gram {E : Type} [Fintype E] (x : I → E → ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => pair (x i) (x j)

theorem gram_positive [Fintype I] {E : Type} [Fintype E] (x : I → E → ℂ) :
    (gram x).PosSemidef := by
  exact posSemidef_conjTranspose_mul_self (Matrix.of fun i j => x j i)

variable (w : I → ℕ → Q → ℂ) (time : I → ℕ)

def B : Matrix I I ℂ :=
  Matrix.of fun i j => boundary A c (w i) (w j) (time i) (time j)

def G := gram fun i => memory A c (w i) (time i)

def term (r : ℕ) := gram fun i => loss A c (w i) D r (time i)

theorem defect_gram [DecidableEq M] [DecidableEq Q]
    (h : (1 - Aᴴ * A).PosSemidef) (N : ℕ) (ht : ∀ i, time i ≤ N) :
    B A c w time - G A c w time = ∑ r ∈ range N, term A c h.sqrt w time r := by
  ext i j
  rw [Matrix.sub_apply,Matrix.sum_apply]
  apply telescope A c (w i) (w j) h.sqrt _ N _ _ (ht i) (ht j)
  rw [h.posSemidef_sqrt.1, h.sqrt_mul_self]

theorem domination [Fintype I] [DecidableEq M] [DecidableEq Q]
    (h : (1 - Aᴴ * A).PosSemidef) (N : ℕ) (ht : ∀ i, time i ≤ N) :
    (G A c w time).PosSemidef ∧ (B A c w time - G A c w time).PosSemidef := by
  refine ⟨gram_positive _, ?_⟩
  rw [defect_gram A c w time h N ht]
  clear ht
  induction N with
  | zero => simpa using (PosSemidef.zero : (0 : Matrix I I ℂ).PosSemidef)
  | succ N ih =>
    rw [sum_range_succ]
    exact ih.add (gram_positive _)

/-- For times t and d+t the residual signal overlap starts at d. -/
theorem boundary_product (d t : ℕ) :
    boundary A c u v t (d+t) =
      pair c (memory A c v d) * ∏ j ∈ range t, pair (u j) (v (d+j)) := by
  induction t with
  | zero => simp [boundary]
  | succ t ih =>
    change boundary A c u v (t+1) (d+t+1) = _
    simp only [boundary,ih,prod_range_succ,mul_assoc]

theorem trace_nonnegative [Fintype I] {X : Matrix I I ℂ} (h : X.PosSemidef) :
    0 ≤ X.trace := by
  obtain ⟨Y,rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp h
  apply sum_nonneg
  intro i _
  exact dotProduct_star_self_nonneg (fun j => Y j i)

theorem product_nonnegative [Fintype I] {X Y : Matrix I I ℂ}
    (hx : X.PosSemidef) (hy : Y.PosSemidef) : 0 ≤ (X * Y).trace := by
  obtain ⟨Z,rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp hy
  rw [← Matrix.mul_assoc, trace_mul_cycle]
  exact trace_nonnegative (hx.mul_mul_conjTranspose_same Z)

theorem trace_square [Fintype I] [DecidableEq I] [DecidableEq M] [DecidableEq Q]
    (h : (1 - Aᴴ * A).PosSemidef) (N : ℕ) (ht : ∀ i, time i ≤ N) :
    ((G A c w time)^2).trace ≤ ((B A c w time)^2).trace := by
  obtain ⟨hg,hd⟩ := domination A c w time h N ht
  have hb := hd.add hg
  rw [sub_add_cancel] at hb
  have e := add_nonneg (product_nonnegative hd hb) (product_nonnegative hg hd)
  rw [Matrix.sub_mul,Matrix.mul_sub,trace_sub,trace_sub,sub_add_sub_cancel] at e
  rw [pow_two,pow_two]
  exact sub_nonneg.mp e

end Distinctions.Observer.EncounterDefect
