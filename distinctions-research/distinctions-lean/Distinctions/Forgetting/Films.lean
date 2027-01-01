module

public import Distinctions.Forgetting.Fluctuation

@[expose] public section

/-!
# Reversing finite films

A relation on microscopic permutations and an even report imply a path
identity before any law is chosen. The reversed movie uses the reversed
final ensemble. Stationarity is needed only to identify this ensemble
with the reversed preparation. This separates the two comparisons in §5.
-/
noncomputable section
namespace Distinctions.Forgetting
open FiniteProbInfo

structure Dynamics (Ω Γ : Type*) where
  U : Equiv.Perm Ω
  J : Equiv.Perm Ω
  o : Ω → Γ
  invol : Function.Involutive J
  reversal : J * U * J = U⁻¹
  even : ∀ x, o (J x) = o x

abbrev Film (Γ : Type*) (n : ℕ) := Fin (n+1) → Γ

namespace Film
variable {Γ : Type*} {n : ℕ}

def reverse : Equiv.Perm (Film Γ n) where
  toFun w i := w i.rev
  invFun w i := w i.rev
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

theorem involutive : Function.Involutive (reverse (Γ:=Γ) (n:=n)) := by
  intro w
  funext i
  change w i.rev.rev = w i
  rw [Fin.rev_rev]

end Film

namespace Dynamics
variable {Ω Γ : Type*} (D : Dynamics Ω Γ) (n : ℕ)

def path (x : Ω) : Film Γ n := fun i => D.o ((D.U ^ i.val) x)

theorem push_through : D.U ^ n * D.J * D.U ^ n = D.J := by
  have h₁ : D.J * D.J = 1 := Equiv.ext D.invol
  have h₂ : D.U * D.J * D.U = D.J := by
    have h := congrArg (fun g => D.J * (g * D.U)) D.reversal
    dsimp at h
    rwa [← mul_assoc,← mul_assoc,← mul_assoc,h₁,one_mul,inv_mul_cancel,mul_one] at h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_assoc _ D.U D.J,mul_assoc,← pow_succ D.U n,pow_succ' D.U n,
      ← mul_assoc (D.U * D.J),h₂,← mul_assoc,ih]

theorem reflection : Function.Involutive ⇑(D.J * D.U ^ n) := by
  intro x
  change (D.J * (D.U ^ n * D.J * D.U ^ n)) x = x
  rw [D.push_through]
  exact D.invol x

theorem reverse_path (x : Ω) :
    D.path n ((D.J * D.U ^ n) x) = Film.reverse (D.path n x) := by
  funext i
  have hi : i.val + i.rev.val = n := by rw [Fin.val_rev]; omega
  change D.o ((D.U ^ i.val * D.J * D.U ^ n) x) = D.o ((D.U ^ i.rev.val) x)
  rw [show D.U ^ n = D.U ^ i.val * D.U ^ i.rev.val by rw [← pow_add,hi],← mul_assoc,
    D.push_through,Equiv.Perm.mul_apply,D.even]

variable [Fintype Ω] [Fintype Γ] [DecidableEq Γ] (P : Law Ω)

def observe : Law (Film Γ n) := P.map (D.path n)

theorem reverse_observe :
    (D.observe n P).transport Film.reverse = D.observe n ((P.transport (D.U ^ n)).transport D.J) :=
  (P.transport_report _ _ _ (D.reverse_path n)).symm

theorem stationary_reverse (hs : P.transport D.U = P) :
    (D.observe n P).transport Film.reverse = D.observe n (P.transport D.J) := by
  rw [D.reverse_observe,P.stationary_pow D.U hs]

theorem reversible (hs : P.transport D.U = P) (hj : P.transport D.J = P) :
    (D.observe n P).transport Film.reverse = D.observe n P := by
  rw [D.stationary_reverse n P hs,hj]

theorem reciprocal (hs : P.transport D.U = P) (h : P.Supported (P.transport D.J)) :
    (D.observe n P).Supported ((D.observe n P).transport Film.reverse) := by
  rw [D.stationary_reverse n P hs]
  exact P.map_supported _ _ h

/-- The inequality in equation (5), with equality characterized by sufficiency. -/
theorem film_cost (hs : P.transport D.U = P) (h : P.Supported (P.transport D.J)) :
    let c := (D.observe n P).kl ((D.observe n P).transport Film.reverse) (D.reciprocal n P hs h)
    c ≤ P.kl (P.transport D.J) h ∧
    P.kl (P.transport D.J) h = c + P.hidden (P.transport D.J) (D.path n) h ∧
    (c = P.kl (P.transport D.J) h ↔ P = P.refresh (P.transport D.J) (D.path n) h) := by
  dsimp only
  have he := Law.kl_congr (D.observe n P) _ (D.reciprocal n P hs h)
    (P.map_supported _ (D.path n) h) rfl (D.stationary_reverse n P hs)
  rw [he]
  exact ⟨P.kl_map_le _ _ h,P.kl_chain _ _ h,P.kl_map_eq_iff _ _ h⟩

end Dynamics
end Distinctions.Forgetting
