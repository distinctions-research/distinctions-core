module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Covering by translates, Composition and the entropy cone §2
Finite counting proof of the logarithmic overhead. -/
namespace Distinctions.Translates
open Finset

theorem bernoulli (n c k : ℕ) (hc : c ≤ n) :
    (n+k*c)*(n-c)^k ≤ n*n^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (n+(k+1)*c)*(n-c) ≤ n*(n+k*c) := by
      have he : n-c+c=n := Nat.sub_add_cancel hc
      have e : (n+(k+1)*c)*(n-c) + (k+1)*c*c = n*(n+k*c) := by
        nlinarith only [congrArg (fun r => (n+(k+1)*c)*r) he]
      omega
    rw [pow_succ,pow_succ]
    calc
      _ = ((n+(k+1)*c)*(n-c))*(n-c)^k := by ring
      _ ≤ (n*(n+k*c))*(n-c)^k := Nat.mul_le_mul_right _ h
      _ = n*((n+k*c)*(n-c)^k) := by ring
      _ ≤ n*(n*n^k) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem enough (s n c k : ℕ) (hs : n = 2^s) (hc : c ≤ n) (hk : n ≤ k*c) :
    n*(n-c)^(k*(s+1)) < n^(k*(s+1)) := by
  have hn : 0 < n := by rw [hs]; exact Nat.pow_pos (by decide)
  have half : 2*(n-c)^k ≤ n^k := by
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      _ = (n+n)*(n-c)^k := by ring
      _ ≤ (n+k*c)*(n-c)^k := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := bernoulli n c k hc
  rw [pow_mul,pow_mul]
  have h := Nat.pow_le_pow_left half (s+1)
  rw [mul_pow,pow_succ (2:ℕ),← hs] at h
  have pos : 0 < (n^k)^(s+1) := Nat.pow_pos (Nat.pow_pos hn)
  rw [mul_comm n 2, mul_assoc] at h
  omega

/-- T x sends a shift to the image of point x. On a binary cube use XOR by x. -/
theorem cover {X : Type} [Fintype X] [DecidableEq X] (S : Finset X)
    (T : X → X ≃ X) (m : ℕ)
    (small : Fintype.card X * (Fintype.card X - S.card)^m < Fintype.card X ^ m) :
    ∃ f : Fin m → X, ∀ x, ∃ i, T x (f i) ∈ S := by
  classical
  let miss (x : X) := univ.filter (fun f : Fin m → X => ∀ i, T x (f i) ∉ S)
  have bound (x : X) : (miss x).card ≤ (Fintype.card X - S.card)^m := by
    let g : ↥(miss x) → (Fin m → ↥(Sᶜ : Finset X)) :=
      fun f i => ⟨T x (f.val i),mem_compl.mpr ((mem_filter.mp f.property).2 i)⟩
    have inj : Function.Injective g := by
      intro a b e
      apply Subtype.ext
      funext i
      exact (T x).injective (congrArg Subtype.val (congrFun e i))
    simpa [Fintype.card_fun,card_compl] using Fintype.card_le_of_injective g inj
  by_contra! no
  have h : (univ : Finset (Fin m → X)) ⊆ univ.biUnion miss := by
    intro f _
    obtain ⟨x,hx⟩ := no f
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  apply (not_le.mpr small)
  calc
    _ = (univ : Finset (Fin m → X)).card := by simp
    _ ≤ _ := card_le_card h
    _ ≤ ∑ x, (miss x).card := card_biUnion_le
    _ ≤ ∑ _x : X, (Fintype.card X - S.card)^m := sum_le_sum (fun x _ => bound x)
    _ = _ := by simp

theorem short_cover {X : Type} [Fintype X] [DecidableEq X] (S : Finset X)
    (T : X → X ≃ X) (s k : ℕ) (hs : Fintype.card X = 2^s)
    (hk : Fintype.card X ≤ k*S.card) :
    ∃ f : Fin (k*(s+1)) → X, ∀ x, ∃ i, T x (f i) ∈ S :=
  cover S T _ (enough _ _ _ _ hs (card_le_univ _) hk)
end Distinctions.Translates
