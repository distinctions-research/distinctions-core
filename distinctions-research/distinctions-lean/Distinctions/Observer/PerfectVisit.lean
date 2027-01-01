module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# One perfect visit fixes the two public words

The vector attached to each pair of exposed bits is the remaining private
amplitude. Its space may include a reference. Erasure is the equality of
the private diagonal blocks and the vanishing of a private off-diagonal
block. No product code or separate readability of either site is assumed.
-/

noncomputable section
namespace Distinctions.Observer.PerfectVisit

open Finset
open scoped InnerProductSpace

abbrev Word := Bool × Bool

inductive Hit
  | clean
  | left (i : Bool)
  | right (i : Bool)
  deriving DecidableEq

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Kraus components of the clean operation and the two local resets.
The reset index i records the value removed from the overwritten site. -/
def hit (b : Bool) (h : Hit) (u : Word → K) (p : Word) : K :=
  match h with
  | .clean => u p
  | .left i => if p.1 = b then u (i,p.2) else 0
  | .right i => if p.2 = b then u (p.1,i) else 0

def mix (u v : Word → K) (x : K) : K := ∑ p, ⟪u p, x⟫_ℂ • v p

structure Private (u v : Word → K) : Prop where
  equal : ∀ x, mix u u x = mix v v x
  cross : ∀ x, mix u v x = 0

def Perfect (b : Bool) (u v : Word → K) : Prop :=
  ∀ h k, ∑ p, ⟪hit b h u p, hit b k v p⟫_ℂ = 0

def On (a : Bool) (u : Word → K) : Prop := ∀ p, p ≠ (a,a) → u p = 0

variable {u v : Word → K} {b : Bool}

/-- Every row in a nonzero private amplitude has some overlap with
the other input's amplitudes, since their private marginal is the same. -/
theorem row_zero (he : ∀ x, mix u u x = mix v v x) (p : Word)
    (hz : ∀ q, ⟪u p, v q⟫_ℂ = 0) : u p = 0 := by
  have hv : mix u u (u p) = 0 := by
    rw [he, mix]
    exact sum_eq_zero fun q _ => by rw [inner_eq_zero_symm.mp (hz q), zero_smul]
  have hr : ∑ i, Complex.normSq ⟪u i, u p⟫_ℂ = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero]
    calc
      _ = ⟪u p, mix u u (u p)⟫_ℂ := by
        rw [mix, inner_sum]
        exact sum_congr rfl fun i _ => by
          rw [inner_smul_right, ← Complex.mul_conj, inner_conj_symm]
      _ = 0 := by rw [hv, inner_zero_right]
  exact inner_self_eq_zero.mp (Complex.normSq_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)).mp hr p (mem_univ p)))

theorem col_zero (he : ∀ x, mix u u x = mix v v x) (p : Word)
    (hz : ∀ q, ⟪u q, v p⟫_ℂ = 0) : v p = 0 :=
  row_zero (fun x => (he x).symm) p (fun q => inner_eq_zero_symm.mp (hz q))

/-- Two different sites are reset on the two sides of the inner product. -/
theorem Perfect.lr (ho : Perfect b u v) (i j : Bool) :
    ⟪u (i,b), v (b,j)⟫_ℂ = 0 := by
  have h := ho (.left i) (.right j)
  cases b <;> simpa [Fintype.sum_prod_type, Fintype.sum_bool, hit] using h

theorem Perfect.rl (ho : Perfect b u v) (i j : Bool) :
    ⟪u (b,i), v (j,b)⟫_ℂ = 0 := by
  have h := ho (.right i) (.left j)
  cases b <;> simpa [Fintype.sum_prod_type, Fintype.sum_bool, hit] using h

/-- When the same site is reset twice, the remaining index is summed. -/
theorem Perfect.ll (ho : Perfect b u v) (i j k : Bool) :
    ⟪u (i,k), v (j,k)⟫_ℂ + ⟪u (i,!k), v (j,!k)⟫_ℂ = 0 := by
  have h := ho (.left i) (.left j)
  cases b <;> cases k <;>
    simpa [Fintype.sum_prod_type, Fintype.sum_bool, hit, add_comm] using h

theorem Perfect.rr (ho : Perfect b u v) (i j k : Bool) :
    ⟪u (k,i), v (k,j)⟫_ℂ + ⟪u (!k,i), v (!k,j)⟫_ℂ = 0 := by
  have h := ho (.right i) (.right j)
  cases b <;> cases k <;>
    simpa [Fintype.sum_prod_type, Fintype.sum_bool, hit, add_comm] using h

theorem Perfect.sameB (ho : Perfect b u v) (i j k : Bool) :
    ⟪u (i,k), v (j,k)⟫_ℂ = 0 := by
  have base : ⟪u (i,b), v (j,b)⟫_ℂ = 0 := by
    by_cases hi : i = b
    · subst i
      exact ho.rl _ _
    by_cases hj : j = b
    · subst j
      exact ho.lr _ _
    rw [Bool.eq_not_of_ne hi, Bool.eq_not_of_ne hj]
    simpa [ho.lr] using ho.rr b b (!b)
  by_cases hk : k = b
  · subst k
    exact base
  rw [Bool.eq_not_of_ne hk]
  simpa [base] using ho.ll i j b

theorem Perfect.sameA (ho : Perfect b u v) (i j k : Bool) :
    ⟪u (k,i), v (k,j)⟫_ℂ = 0 := by
  have base : ⟪u (b,i), v (b,j)⟫_ℂ = 0 := by
    by_cases hi : i = b
    · subst i
      exact ho.lr _ _
    by_cases hj : j = b
    · subst j
      exact ho.rl _ _
    rw [Bool.eq_not_of_ne hi, Bool.eq_not_of_ne hj]
    exact ho.sameB _ _ _
  by_cases hk : k = b
  · subst k
    exact base
  rw [Bool.eq_not_of_ne hk]
  simpa [base] using ho.rr i j b

/-- The exposed cross matrix can have entries only at the two
opposite corners joining 00 and 11. -/
theorem support (ho : Perfect b u v) {p q : Word} (hn : ⟪u p, v q⟫_ℂ ≠ 0) :
    ∃ a : Bool, p = (a,a) ∧ q = (!a,!a) := by
  obtain ⟨i,j⟩ := p
  obtain ⟨k,l⟩ := q
  have hki : k ≠ i := by
    rintro rfl
    exact hn (ho.sameA _ _ _)
  have hlj : l ≠ j := by
    rintro rfl
    exact hn (ho.sameB _ _ _)
  rw [Bool.eq_not_of_ne hki, Bool.eq_not_of_ne hlj] at hn ⊢
  suffices j = i by subst j; exact ⟨i,rfl,rfl⟩
  by_contra h
  rw [Bool.eq_not_of_ne h, Bool.not_not] at hn
  by_cases hi : i = b
  · subst i
    exact hn (ho.rl _ _)
  rw [Bool.eq_not_of_ne hi, Bool.not_not] at hn
  exact hn (ho.lr _ _)

/-- Once a corner survives, the private cross term makes its reverse
corner vanish. -/
theorem opposite_zero (hp : Private u v) (ho : Perfect b u v) (a : Bool)
    (hn : ⟪u (a,a), v (!a,!a)⟫_ℂ ≠ 0) : v (a,a) = 0 := by
  have h := hp.cross (v (!a,!a))
  rw [mix, sum_eq_single_of_mem (a,a) (mem_univ _) (fun i _ hi => ?_)] at h
  · exact (smul_eq_zero.mp h).resolve_left hn
  have hz : ⟪u i, v (!a,!a)⟫_ℂ = 0 := by
    by_contra hc
    obtain ⟨d,hd,he⟩ := support ho hc
    have : a = d := by simpa using congrArg Prod.fst he
    exact hi (this.symm ▸ hd)
  rw [hz, zero_smul]

/-- A perfect visit forces repetition in some order. The statement
also covers zero or subnormalized histories. -/
theorem matched (hp : Private u v) (ho : Perfect b u v) :
    ∃ a : Bool, On a u ∧ On (!a) v := by
  by_cases h : ∃ p q, ⟪u p, v q⟫_ℂ ≠ 0
  · obtain ⟨p,q,hpq⟩ := h
    obtain ⟨a,rfl,rfl⟩ := support ho hpq
    have hv := opposite_zero hp ho a hpq
    have unique (s t : Word) (hn : ⟪u s, v t⟫_ℂ ≠ 0) :
        s = (a,a) ∧ t = (!a,!a) := by
      obtain ⟨d,rfl,rfl⟩ := support ho hn
      by_cases ha : a = d
      · subst d
        exact ⟨rfl,rfl⟩
      rw [Bool.eq_not_of_ne ha] at hv
      exact (hn (by rw [hv, inner_zero_right])).elim
    refine ⟨a, ?_, ?_⟩
    · intro s hs
      exact row_zero hp.equal s fun t => by
        by_contra hn
        exact hs (unique s t hn).1
    · intro t ht
      exact col_zero hp.equal t fun s => by
        by_contra hn
        exact ht (unique s t hn).2
  push_neg at h
  exact ⟨false, fun p _ => row_zero hp.equal p (h p),
    fun q _ => col_zero hp.equal q (fun p => h p q)⟩

end Distinctions.Observer.PerfectVisit
