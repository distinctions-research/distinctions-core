module

public import Distinctions.Probe.Weak

@[expose] public section

/-!
# Cancelling a cubic response with two signs and two orders

One Local Probe §§6–7. We can use a fixed word and its reverse in
place of all permutations. Each pair then occurs equally often in both
orders. The two coordinates track a common orientation and its opposite.
-/

noncomputable section
namespace Distinctions.Probe.Counts
variable {G X : Type*} [Group G]

def D (a : G) (P : G → ℝ) (w : G) := P (a*w) - P w

def Allowed (r : X → G) (u : G) := ∃ i, u = r i ∨ u = (r i)⁻¹

variable {r : X → G} {F : G → ℝ} {η : ℝ} {a b c d : G}

theorem Allowed.inv (ha : Allowed r a) : Allowed r a⁻¹ := by
  obtain ⟨i, h|h⟩ := ha
  · exact ⟨i, Or.inr (congrArg Inv.inv h)⟩
  · exact ⟨i, Or.inl (by rw [h, inv_inv])⟩

def Fourth (r : X → G) (F : G → ℝ) (η : ℝ) :=
  ∀ ⦃a b c d⦄, Allowed r a → Allowed r b → Allowed r c → Allowed r d →
    ∀ w, |D d (D c (D b (D a F))) w| ≤ η

/-- The suffix is an actual word of at most m pulses from the menu. -/
inductive Short (r : X → G) : ℕ → G → Prop
  | nil {m} : Short r m 1
  | cons {m a w} : Allowed r a → Short r m w → Short r (m+1) (a*w)

def FourthThrough (r : X → G) (F : G → ℝ) (η : ℝ) (m : ℕ) :=
  ∀ ⦃a b c d⦄, Allowed r a → Allowed r b → Allowed r c → Allowed r d →
    ∀ w, Short r m w → |D d (D c (D b (D a F))) w| ≤ η

variable {m : ℕ}

def orient (a : G) : G × G := (a,a⁻¹)

def avg (F : G → ℝ) (w : G × G) := (F w.1 + F w.2)/2

theorem FourthThrough.paired (h : FourthThrough r F η m) (ha : Allowed r a) (hb : Allowed r b)
    (hc : Allowed r c) (hd : Allowed r d) (w : G × G)
    (hu : Short r m w.1) (hv : Short r m w.2) :
    |D (orient d) (D (orient c) (D (orient b) (D (orient a) (avg F)))) w| ≤ η := by
  have h₁ := abs_le.mp (h ha hb hc hd w.1 hu)
  have h₂ := abs_le.mp (h ha.inv hb.inv hc.inv hd.inv w.2 hv)
  simp only [D, orient, avg, Prod.fst_mul, Prod.snd_mul] at h₁ h₂ ⊢
  rw [abs_le]
  constructor <;> linarith

/-- Flip each factor separately. The three errors are fourth differences,
even when none of the pulses commute. -/
theorem FourthThrough.triple (h : FourthThrough r F η m) (ha : Allowed r a) (hb : Allowed r b)
    (hc : Allowed r c) :
    |D (orient c) (D (orient b) (D (orient a) (avg F))) 1| ≤ 3/2*η := by
  have h₁ := abs_le.mp (h ha ha.inv hb hc 1 .nil)
  have h₂ := abs_le.mp (h ha.inv hb hb.inv hc 1 .nil)
  have h₃ := abs_le.mp (h ha.inv hb.inv hc hc.inv 1 .nil)
  simp only [D, orient, avg, Prod.fst_mul, Prod.snd_mul, Prod.fst_one, Prod.snd_one,
    mul_one, mul_inv_cancel_left, mul_inv_cancel] at h₁ h₂ h₃ ⊢
  rw [abs_le]
  constructor <;> linarith

theorem FourthThrough.pair (h : FourthThrough r F η m) (ha : Allowed r a) (hb : Allowed r b) :
    |D (orient b) (D (orient a) (avg F)) 1 +
      D (orient b⁻¹) (D (orient a) (avg F)) 1| ≤ η/2 := by
  have h₁ := abs_le.mp (h ha ha.inv hb hb.inv 1 .nil)
  simp only [D, orient, avg, Prod.fst_mul, Prod.snd_mul, Prod.fst_one, Prod.snd_one,
    inv_inv, mul_one, mul_inv_cancel_left, mul_inv_cancel] at h₁ ⊢
  rw [abs_le]
  constructor <;> linarith

/-- The readout averaged with the readout on the inverse word. -/
def sym (P : G → ℝ) (w : G) := (P w + P w⁻¹)/2

/-- This is qK for raw counts or K if the probabilities have already
been divided by a common positive rate. -/
def kernel (F : G → ℝ) (r : X → G) (p : ℝ) (i j : X) :=
  p - (F (r i * (r j)⁻¹) + F ((r i)⁻¹ * r j))/4

structure Experiment (r : X → G) (F : G → ℝ) (p η : ℝ) (m : ℕ) : Prop where
  dark : F 1 = 0
  reverse : ∀ a, F a⁻¹ = F a
  flat : ∀ i, F (r i) = p
  bound : FourthThrough r F η m

variable {p : ℝ} (E : Experiment r F p η m)
include E

theorem Experiment.diag (i : X) : kernel F r p i i = p := by
  simp [kernel, E.dark]

theorem Experiment.symmetric (i j : X) : kernel F r p i j = kernel F r p j i := by
  have h₁ := E.reverse (r i * (r j)⁻¹)
  have h₂ := E.reverse ((r i)⁻¹ * r j)
  simp only [mul_inv_rev, inv_inv] at h₁ h₂
  rw [kernel,kernel,h₁,h₂]

end Distinctions.Probe.Counts
