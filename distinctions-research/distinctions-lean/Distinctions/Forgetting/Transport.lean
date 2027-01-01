module

public import Distinctions.Forgetting.Conditional

@[expose] public section

/-!
# Information balance along reversible dynamics

Transport reindexes a law. Commutation with a report gives an exact
decomposition for any pair of laws related by that transport, including
time reversal. Conservation at two times needs an invariant reference.
-/
noncomputable section
open Finset
namespace Distinctions.FiniteProbInfo.Law
variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] (P Q : Law Ω) (U : Equiv.Perm Ω)

def transport : Law Ω where
  mass i := P.mass (U.symm i)
  nonneg _ := P.nonneg _
  total := (U.symm.sum_comp P.mass).trans P.total

@[simp] theorem transport_apply (i : Ω) : (P.transport U).mass (U i) = P.mass i :=
  congrArg P.mass (U.symm_apply_apply i)

@[simp] theorem transport_id : P.transport 1 = P := rfl

theorem transport_mul (V : Equiv.Perm Ω) :
    P.transport (U * V) = (P.transport V).transport U := rfl

theorem transport_supported (h : P.Supported Q) :
    (P.transport U).Supported (Q.transport U) := fun _ => h _

theorem kl_transport (h : P.Supported Q) :
    (P.transport U).kl (Q.transport U) (P.transport_supported Q U h) = P.kl Q h :=
  U.symm.sum_comp (fun i => P.mass i * Real.log (P.mass i / Q.mass i))

theorem invariant_iff : P.transport U = P ↔ ∀ i, P.mass (U i) = P.mass i := by
  constructor
  · intro h i
    simpa using congrArg (fun R => R.mass (U i)) h.symm
  intro h
  ext i
  exact ((congrArg P.mass (U.apply_symm_apply i)).symm.trans (h (U.symm i))).symm

theorem stationary_pow (hs : P.transport U = P) (n : ℕ) :
    P.transport (U ^ n) = P := by
  induction n with
  | zero => rw [pow_zero,transport_id]
  | succ n ih => rw [pow_succ,transport_mul,hs,ih]

theorem kl_congr {A B : Law Ω} (h : P.Supported Q) (k : A.Supported B)
    (ha : P = A) (hb : Q = B) : P.kl Q h = A.kl B k := by
  subst A B
  rfl

theorem invariant_support (h : P.Supported Q) (hs : Q.transport U = Q) :
    (P.transport U).Supported Q := by
  simpa only [hs] using P.transport_supported Q U h

theorem invariant_kl (h : P.Supported Q) (hs : Q.transport U = Q) :
    (P.transport U).kl Q (P.invariant_support Q U h hs) = P.kl Q h :=
  (kl_congr _ _ _ (P.transport_supported Q U h) rfl hs.symm).trans (P.kl_transport Q U h)

variable [DecidableEq Γ] (f : Ω → Γ)

theorem transport_report (V : Equiv.Perm Γ) (hf : ∀ i, f (U i) = V (f i)) :
    (P.transport U).map f = (P.map f).transport V := by
  ext j
  simp only [map,transport,sum_filter]
  refine Fintype.sum_equiv U.symm _ _ fun i => ?_
  have he : f i = V (f (U.symm i)) := by rw [← hf,U.apply_symm_apply]
  simp only [he,V.apply_eq_iff_eq_symm_apply]

theorem transport_support_report (V : Equiv.Perm Γ) (hf : ∀ i, f (U i) = V (f i))
    (h : P.Supported (P.transport U)) :
    (P.map f).Supported ((P.map f).transport V) := by
  rw [← P.transport_report U f V hf]
  exact P.map_supported _ _ h

/-- With an equivariant report, directional information splits exactly.
The hidden term is a mean conditional divergence by hidden_mean. -/
theorem direction_chain (V : Equiv.Perm Γ) (hf : ∀ i, f (U i) = V (f i))
    (h : P.Supported (P.transport U)) :
    P.kl (P.transport U) h =
      (P.map f).kl ((P.map f).transport V) (P.transport_support_report U f V hf h) +
      P.hidden (P.transport U) f h := by
  rw [P.kl_chain (P.transport U) f h]
  exact congrArg (· + P.hidden (P.transport U) f h)
    (kl_congr _ _ _ _ rfl (P.transport_report U f V hf))

/-- Equation (3). A loss in visible relative entropy becomes hidden. -/
theorem balance (h : P.Supported Q) (hs : Q.transport U = Q) :
    P.visible Q f h - (P.transport U).visible Q f (P.invariant_support Q U h hs) =
    (P.transport U).hidden Q f (P.invariant_support Q U h hs) - P.hidden Q f h := by
  have he := P.invariant_kl Q U h hs
  rw [kl_chain _ Q f,kl_chain P Q f] at he
  linarith

/-- The first comparison from equilibrium holds in either time direction. -/
theorem from_equilibrium (h : P.Supported Q) (hs : Q.transport U = Q)
    (he : P = P.refresh Q f h) :
    (P.transport U).visible Q f (P.invariant_support Q U h hs) ≤ P.visible Q f h := by
  have hh := P.balance Q U f h hs
  rw [(P.hidden_zero Q f h).mpr he,sub_zero] at hh
  exact sub_nonneg.mp (hh.symm ▸ (P.transport U).hidden_nonneg Q f _)

end Distinctions.FiniteProbInfo.Law
