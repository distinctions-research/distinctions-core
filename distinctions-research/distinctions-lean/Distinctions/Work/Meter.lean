module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A three-record meter

A two-input tariff acts on a queue with a signed, unwrapped reserve.
We require arbitrarily long returns to a working band on each tested
triple. This is a coverage premise. No probability or analyticity enters
the deterministic implication. A finite-horizon variant handles both
finite band width and independent bounds on contact errors.
-/

noncomputable section
namespace Distinctions.Work
variable {X : Type*}

structure Queue (X : Type*) where
  x : X
  y : X
  z : X
  reserve : ℝ

variable (c : X → X → ℝ)

def step (q : Queue X) : Queue X :=
  ⟨q.y, q.z, q.x, q.reserve - c q.x q.y⟩

def before (q : Queue X) : Queue X :=
  ⟨q.z, q.x, q.y, q.reserve + c q.z q.x⟩

theorem reversible : Function.LeftInverse (before c) (step c) ∧
    Function.RightInverse (before c) (step c) := by
  constructor <;> rintro ⟨x,y,z,r⟩ <;> simp [step,before]

def cycle (x y z : X) : ℝ := c x y + c y z + c z x

theorem turns (x y z : X) (r : ℝ) (n : ℕ) :
    (step c)^[3*n] ⟨x,y,z,r⟩ = ⟨x,y,z,r - n * cycle c x y z⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih]
    simp [Function.iterate_succ_apply, step, cycle]
    ring

/-- The starting reserve and the width may depend on the triple.
We permit gaps of arbitrary length between successful checks. -/
def Returns : Prop :=
  ∀ x y z, ∃ r W : ℝ, ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧
    |((step c)^[3*n] ⟨x,y,z,r⟩).reserve - r| ≤ W

theorem Returns.closed {c : X → X → ℝ} (h : Returns c) (x y z : X) :
    cycle c x y z = 0 := by
  obtain ⟨r,W,h⟩ := h x y z
  by_contra he
  have hp := abs_pos.mpr he
  obtain ⟨k,hk⟩ := exists_nat_gt (W / |cycle c x y z|)
  obtain ⟨n,hn,hw⟩ := h k
  rw [turns] at hw
  simp only [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,Nat.abs_cast] at hw
  exact (not_lt.mpr hw) ((div_lt_iff₀ hp).mp (hk.trans_le (by exact_mod_cast hn)))

theorem closed_iff (a : X) :
    Returns c ↔ ∀ x y, c x y = c a y - c a x := by
  constructor
  · intro h x y
    have h₀ := h.closed a a a
    have h₁ := h.closed a x y
    have h₂ := h.closed a y a
    unfold cycle at *
    linarith
  · intro h x y z
    refine ⟨0,0,fun k => ⟨k,le_rfl,?_⟩⟩
    have hz : cycle c x y z = 0 := by
      unfold cycle
      linarith [h x y,h y z,h z x]
    simp [turns,hz]

theorem Returns.conserved {c : X → X → ℝ} (h : Returns c) (a : X) (q : Queue X) :
    (step c q).reserve + c a (step c q).x = q.reserve + c a q.x := by
  simp only [step]
  linarith [(closed_iff c a).mp h q.x q.y]

/-- All triples have an uncorrected charge at most ε in magnitude.
The antisymmetrized anchor gives uniform error at most 5ε/3. -/
theorem approximate {ε : ℝ} (h : ∀ x y z, |cycle c x y z| ≤ ε) (a : X) :
    ∀ x y, |c x y - ((c a y - c y a) / 2 - (c a x - c x a) / 2)| ≤ 5 * ε / 3 := by
  intro x y
  have h₁ := abs_le.mp (h a x y)
  have h₂ := abs_le.mp (h a y x)
  have h₃ := abs_le.mp (h x y x)
  have h₄ := abs_le.mp (h x x x)
  unfold cycle at *
  apply abs_le.mpr
  constructor <;> linarith

theorem measured {W η : ℝ} {n : ℕ} (hn : 0 < n) (d : X → X → ℝ)
    (he : ∀ x y, |c x y - d x y| ≤ η)
    (hw : ∀ x y z, ∃ r : ℝ, |((step d)^[3*n] ⟨x,y,z,r⟩).reserve - r| ≤ W)
    (a x y : X) :
    |c x y - ((c a y - c y a) / 2 - (c a x - c x a) / 2)| ≤ 5 * (W / n + 3*η) / 3 := by
  apply approximate
  intro u v w
  obtain ⟨r,hr⟩ := hw u v w
  rw [turns] at hr
  simp only [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,Nat.abs_cast] at hr
  have h := abs_le.mp ((le_div_iff₀' (by exact_mod_cast hn : (0:ℝ) < n)).mpr hr)
  have h₁ := abs_le.mp (he u v)
  have h₂ := abs_le.mp (he v w)
  have h₃ := abs_le.mp (he w u)
  unfold cycle at *
  apply abs_le.mpr
  constructor <;> linarith

end Distinctions.Work
