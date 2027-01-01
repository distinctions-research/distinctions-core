module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Inferring the number of parents from four logical spins

Each of two bodies has two equally likely arms. In the ideal contact,
the selected spins exchange places. The incoming bound mode on each
label is uniform and its orthogonal complement is the difference mode.
We retain the outgoing uniform modes and compare the four incoming
possibilities, at equal flux per mode. The calculation starts after the
reduction of scattering to controlled exchange.
-/

noncomputable section
namespace Distinctions.Observer.FormationExchange

open Matrix

abbrev Arm := Bool × Bool
abbrev Index := Arm × Arm
abbrev Op := Matrix Index Index ℂ

def pull (f : Index → Index) : Op := of fun i j => if j = f i then 1 else 0

theorem left (f : Index → Index) (V : Op) (i j : Index) :
    (pull f * V) i j = V (f i) j := by
  simp [mul_apply, pull, ite_mul]

theorem square (f : Index → Index) (hf : Function.Involutive f) :
    pull f * pull f = 1 := by
  ext i j
  rw [left]
  simp [pull, hf i, Matrix.one_apply, eq_comm]

theorem hermitian (f : Index → Index) (hf : Function.Involutive f) :
    (pull f)ᴴ = pull f := by
  ext i j
  have h : i = f j ↔ j = f i := by
    constructor <;> rintro rfl <;> exact (hf _).symm
  simp [pull, h]

def A := pull fun i => (i.1.swap,i.2)
def B := pull fun i => (i.1,i.2.swap)
def W := pull Prod.swap

theorem W_entry (i j k l : Arm) :
    W (i,j) (k,l) = if i = l ∧ j = k then 1 else 0 := by
  simp [W,pull,and_comm,eq_comm]

theorem cross_entry (i j k l : Arm) :
    (A*B*W) (i,j) (k,l) = if i = l.swap ∧ j = k.swap then 1 else 0 := by
  rw [A,B,mul_assoc,left,left]
  change W (i.swap,j.swap) (k,l) = _
  simp only [W_entry,Prod.swap_eq_iff_eq_swap]

/-- Selecting one arm on each body gives these four transpositions. -/
def S₀₀ := pull fun i => ((i.2.1,i.1.2),(i.1.1,i.2.2))
def S₀₁ := pull fun i => ((i.2.2,i.1.2),(i.2.1,i.1.1))
def S₁₀ := pull fun i => ((i.1.1,i.2.1),(i.1.2,i.2.2))
def S₁₁ := pull fun i => ((i.1.1,i.2.2),(i.2.1,i.1.2))

theorem straight : S₀₀ * S₁₁ = W := by
  ext i j
  rw [S₀₀,left]
  rfl

theorem crossed : S₀₁ * S₁₀ = A * B * W := by
  ext i j
  rw [S₀₁,left,A,B,mul_assoc,left,left]
  rfl

/-- Incoming uniform on both, first difference only, second difference
only, or both differences. Each uniform input and output contributes
the same product of normalization factors. -/
def mean : Op := (4:ℂ)⁻¹ • (S₀₀ + S₀₁ + S₁₀ + S₁₁)
def X : Op := (4:ℂ)⁻¹ • (S₀₀ + S₀₁ - S₁₀ - S₁₁)
def Y : Op := (4:ℂ)⁻¹ • (S₀₀ - S₀₁ + S₁₀ - S₁₁)
def mixed : Op := (4:ℂ)⁻¹ • (S₀₀ - S₀₁ - S₁₀ + S₁₁)

def effect (V : Op) : Op := V * Vᴴ

def F := effect X + effect Y

theorem transpositions :
    S₀₀ᴴ = S₀₀ ∧ S₀₁ᴴ = S₀₁ ∧ S₁₀ᴴ = S₁₀ ∧ S₁₁ᴴ = S₁₁ :=
  ⟨hermitian _ (fun _ => rfl), hermitian _ (fun _ => rfl),
    hermitian _ (fun _ => rfl), hermitian _ (fun _ => rfl)⟩

theorem self_cross : (A*B*W)ᴴ = A*B*W := by
  have h : A*B*W = pull (fun i => (i.2.swap,i.1.swap)) := by
    ext i j
    rw [A,B,mul_assoc,left,left]
    rfl
  rw [h]
  exact hermitian _ (fun _ => rfl)

private theorem squares :
    S₀₀*S₀₀ = 1 ∧ S₀₁*S₀₁ = 1 ∧ S₁₀*S₁₀ = 1 ∧ S₁₁*S₁₁ = 1 :=
  ⟨square _ (fun _ => rfl),square _ (fun _ => rfl),
   square _ (fun _ => rfl),square _ (fun _ => rfl)⟩

theorem paired : F = (2:ℂ)⁻¹ • (1 : Op) - (4:ℂ)⁻¹ • (W + (A*B)*W) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := transpositions
  obtain ⟨e₀,e₁,e₂,e₃⟩ := squares
  have ha : S₁₁*S₀₀ = W := by
    rw [← h₃,← h₀,← conjTranspose_mul,straight]
    exact hermitian _ (fun _ => rfl)
  have hb : S₁₀*S₀₁ = A*B*W := by
    rw [← h₂,← h₁,← conjTranspose_mul,crossed,self_cross]
  simp only [F,effect,X,Y,conjTranspose_smul,star_inv₀,star_ofNat,
    conjTranspose_sub,conjTranspose_add,h₀,h₁,h₂,h₃,smul_mul_assoc,mul_smul_comm,
    sub_mul,mul_sub,add_mul,mul_add,e₀,e₁,e₂,e₃,ha,hb,straight,crossed]
  ext i j
  simp only [smul_apply,smul_eq_mul,add_apply,sub_apply]
  ring

end Distinctions.Observer.FormationExchange
