module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Service memory at a common age

A discarded register is an orthonormal coordinate index. Keeping all
coordinate images in their joint span includes arbitrary coherent inputs.
Old slots are restored as a full Hilbert direct sum of copies of this
span. The route can vary with entry date and need only be isometric
on that enlarged space.
-/

noncomputable section
namespace Distinctions.Observer.ServiceGate.Rank

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

theorem joint {ι : Type*} [Fintype ι] (S : ι → Submodule ℂ E)
    {r : ℕ} (h : ∀ i, finrank ℂ (S i) ≤ r) :
    finrank ℂ ↥(⨆ i, S i) ≤ Fintype.card ι * r := by
  classical
  suffices ∀ u : Finset ι, finrank ℂ ↥(u.sup S) ≤ u.card * r by
    have hu := this Finset.univ
    rw [Finset.sup_univ_eq_iSup] at hu
    exact hu
  intro u
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_not_mem hi, Nat.succ_mul]
    have ht := Submodule.finrank_sup_add_finrank_inf_eq (S i) (u.sup S)
    have := h i
    omega

abbrev Slots (r : ℕ) (A : Type*) := PiLp 2 (fun _ : Fin r => A)

variable {r : ℕ}

/-- Trace away the register of size r by retaining all coordinate images. -/
def discard (Z : Submodule ℂ (Slots r E)) : Submodule ℂ E :=
  ⨆ i : Fin r, Z.map (PiLp.projₗ 2 (fun _ : Fin r => E) i)

theorem discard_bound (Z : Submodule ℂ (Slots r E)) :
    finrank ℂ (discard Z) ≤ r * finrank ℂ Z := by
  simpa only [Fintype.card_fin] using joint
    (fun i : Fin r => Z.map (PiLp.projₗ 2 (fun _ : Fin r => E) i))
    (fun _ => Submodule.finrank_map_le _ _)

theorem full (r : ℕ) : finrank ℂ (Slots r E) = r * finrank ℂ E := by
  rw [(WithLp.linearEquiv 2 ℂ (Fin r → E)).finrank_eq, Module.finrank_pi_fintype]
  simp

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [FiniteDimensional ℂ A] {n d m L K t j : ℕ}

/-- The discarded output index jointly labels the public and future registers. -/
def parents {o w : ℕ} (Z : Submodule ℂ (Slots r A))
    (U : Slots o (discard Z) →ₗᵢ[ℂ] Slots w E) : Submodule ℂ E :=
  discard (LinearMap.range U.toLinearMap)

theorem parent_bound {o w : ℕ} (Z : Submodule ℂ (Slots r A))
    (U : Slots o (discard Z) →ₗᵢ[ℂ] Slots w E) :
    finrank ℂ (parents Z U) ≤ w * (o * (r * finrank ℂ Z)) := by
  apply (discard_bound _).trans
  apply Nat.mul_le_mul_left
  apply U.toLinearMap.finrank_range_le.trans
  rw [full]
  exact Nat.mul_le_mul_left _ (discard_bound Z)

theorem fixed_date (hm : m ≤ t) (hn : t + j ≤ n) (hL : m ≤ L)
    (Z : Submodule ℂ (Slots (d^(t-m)) A)) (hZ : finrank ℂ Z ≤ K)
    (U : Slots (n*d^(L-m)) (discard Z) →ₗᵢ[ℂ] Slots (d^j*d^(n-t-j)) E) :
    finrank ℂ (parents Z U) ≤ n*K*d^(n+L-2*m) := by
  apply (parent_bound Z U).trans
  calc
    _ ≤ d^j*d^(n-t-j) * (n*d^(L-m) * (d^(t-m)*K)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hZ))
    _ = n*K*d^(n+L-2*m) := by
      rw [show n+L-2*m = j+(n-t-j)+(L-m)+(t-m) by omega, pow_add, pow_add, pow_add]
      ac_rfl

theorem counting {ι : Type*} [Fintype ι] {b : ℕ} (hb : Fintype.card ι ≤ b)
    {B : ι → Type*} [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℂ (B i)]
    [∀ i, FiniteDimensional ℂ (B i)]
    (t : ι → ℕ) (hm : ∀ i, m ≤ t i) (hn : ∀ i, t i + j ≤ n) (hL : m ≤ L)
    (Z : ∀ i, Submodule ℂ (Slots (d^(t i-m)) (B i))) (hZ : ∀ i, finrank ℂ (Z i) ≤ K)
    (U : ∀ i, Slots (n*d^(L-m)) (discard (Z i)) →ₗᵢ[ℂ] Slots (d^j*d^(n-t i-j)) E) :
    finrank ℂ ↥(⨆ i, parents (Z i) (U i)) ≤ n*b*K*d^(n+L-2*m) := by
  apply (joint _ (fun i => fixed_date (hm i) (hn i) hL (Z i) (hZ i) (U i))).trans
  exact (Nat.mul_le_mul_right _ hb).trans_eq (by ac_rfl)

end Distinctions.Observer.ServiceGate.Rank

