module

public import Std

@[expose] public section

/-!
# Exact arithmetic behind bounded-round identification

Sources: How many experiments are enough?, §§2 and 3.2–3.6.
A parameter n counts the preliminary rounds, so r = n + 1. All
quantitative inequalities are integer statements, no asymptotic or
floating-point representation. The trajectory lemmas take the combinatorial
estimates for each round as hypotheses. They do not themselves formalize
the extraction of an independent set or the Gram-matrix algorithms.
-/

namespace Distinctions.Rounds

/-- Exponent of the denominator after n squarings. -/
def loss : Nat → Nat
  | 0 => 0
  | n+1 => loss n * 2 + 1

theorem loss_eq (n : Nat) : loss n + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loss, Nat.pow_succ]; omega

def numerator (n h : Nat) := (loss n + 1) * h
def denominator (n h : Nat) := loss n * h + 1

theorem exponent (n h : Nat) :
    numerator n h = 2^n*h ∧ denominator n h = (2^n-1)*h+1 := by
  simp only [numerator, denominator, ← loss_eq, Nat.add_sub_cancel, and_self]

theorem exponent_excess (n h : Nat) :
    numerator n h + 1 = denominator n h + h := by
  simp only [numerator, denominator, Nat.succ_mul]
  omega

theorem strictlySuperlinear (n : Nat) {h : Nat} (hh : 2 ≤ h) :
    denominator n h < numerator n h := by
  have e := exponent_excess n h
  omega

/-- h is the largest usable parity length. The first inequality furnishes
the adversary, and the second rules out the next column split. -/
def Sharp (K r h : Nat) : Prop :=
  2 ≤ h ∧ (r+1) * 2^(h-2) ≤ K ∧ K < (r+1)*2^(h-1)

theorem sharp_unique {K r h t : Nat} (a : Sharp K r h) (b : Sharp K r t) :
    h = t := by
  obtain ⟨h₂,hl,hh⟩ := a
  obtain ⟨t₂,tl,th⟩ := b
  by_cases lt : h < t
  · have pow : 2^(h-1) ≤ 2^(t-2) := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_le_mul_left (r+1) pow
    omega
  by_cases gt : t < h
  · have pow : 2^(t-1) ≤ 2^(h-2) := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_le_mul_left (r+1) pow
    omega
  omega

/-- Bare existence of the lower-bound parameter is equivalent to r < K. -/
theorem viable (K r : Nat) :
    (∃ h, 2 ≤ h ∧ (r+1) * 2^(h-2) ≤ K) ↔ r < K := by
  constructor
  · rintro ⟨h, _, e⟩
    have p : 0 < 2^(h-2) := Nat.pow_pos (by decide)
    have := Nat.le_mul_of_pos_right (r+1) p
    omega
  · intro lt
    exact ⟨2, by decide, by simpa using Nat.succ_le_of_lt lt⟩

theorem pivot_charge {K m rank : Nat}
    (h₁ : rank ≤ K) (h₂ : rank ≤ m) (nz : 1 ≤ rank) :
    rank*(m-1) + (rank-1)*(K-rank) ≤ K*(m-1) := by
  have eq : K = rank + (K-rank) := by omega
  calc
    _ ≤ rank*(m-1) + (m-1)*(K-rank) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : rank-1 ≤ m-1)) _
    _ = (rank+(K-rank))*(m-1) := by rw [Nat.add_mul, Nat.mul_comm (m-1) _]
    _ = _ := by rw [← eq]

/-- For every preliminary round let G be a common upper bound on
s+2T binom(b,2), enlarged to absorb losses from freezing an anchor. -/
inductive Free (G : Nat) : Nat → Nat → Nat → Prop
  | start (m : Nat) : Free G 0 m m
  | step {n m a b : Nat} (prev : Free G n m a) (bound : a^2 ≤ b*G) :
      Free G (n+1) m b

theorem freeBound {n G m s : Nat} (p : Free G n m s) :
    m^(loss n + 1) ≤ s * G^(loss n) := by
  induction p with
  | start m => simp [loss]
  | @step n m a b prev hb ih =>
    calc
      m^(loss (n+1)+1) = (m^(loss n + 1))^2 := by
        rw [← Nat.pow_mul, loss]; congr 1; omega
      _ ≤ (a*G^loss n)^2 := Nat.pow_le_pow_left ih 2
      _ = a^2 * G^(loss n *2) := by rw [Nat.mul_pow, Nat.pow_mul]
      _ ≤ b*G * G^(loss n *2) := Nat.mul_le_mul_right _ hb
      _ = b * G^loss (n+1) := by
        rw [loss, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm G (G^(loss n * 2))]

/-- If the final panel needs at least s^h/C probes and G ≤ L*T,
the exponent lower bound follows with a fully explicit constant. -/
theorem lowerPower {n G m s C h L T : Nat} (p : Free G n m s)
    (final : s^h ≤ C*T) (scale : G ≤ L*T) :
    m^(numerator n h) ≤ (C * L^(loss n * h)) * T^(denominator n h) := by
  have u := freeBound p
  calc
    _ = (m^(loss n + 1))^h := Nat.pow_mul _ _ _
    _ ≤ (s*G^loss n)^h := Nat.pow_le_pow_left u h
    _ = s^h * G^(loss n*h) := by rw [Nat.mul_pow,Nat.pow_mul]
    _ ≤ (C*T)*(L*T)^(loss n*h) := Nat.mul_le_mul final (Nat.pow_le_pow_left scale _)
    _ = _ := by
      rw [Nat.mul_pow, denominator, Nat.pow_succ]
      ac_rfl

/-- Per-round upper bound allowing a constant number of new pivots.
Each round either reaches constant size or gives b*T ≤ A*a². -/
inductive Compress (A T : Nat) : Nat → Nat → Nat → Prop
  | start (m : Nat) : Compress A T 0 m m
  | step {n m a b : Nat} (prev : Compress A T n m a) (bound : b ≤ A ∨ b*T ≤ A*a^2) :
      Compress A T (n+1) m b

theorem compressionBound {n A T m s : Nat} (p : Compress A T n m s)
    (ap : 0 < A) (tp : 0 < T) :
    s ≤ A^(loss n) ∨ s * T^(loss n) ≤ A^(loss n) * m^(loss n+1) := by
  induction p with
  | start m => right; simp [loss]
  | @step n m a b prev hb ih =>
    cases hb with
    | inl h =>
      left
      rw [loss,Nat.pow_succ]
      exact Nat.le_trans h (Nat.le_mul_of_pos_left _ (Nat.pow_pos ap))
    | inr h =>
      cases ih with
      | inl small =>
        left
        calc
          b ≤ b*T := Nat.le_mul_of_pos_right _ tp
          _ ≤ A*a^2 := h
          _ ≤ A*(A^loss n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)
          _ = _ := by rw [loss, Nat.pow_succ A (loss n*2), Nat.pow_mul, Nat.mul_comm]
      | inr scaled =>
        right
        calc
          _ = (b*T) * (T^loss n)^2 := by rw [loss, Nat.pow_succ, Nat.pow_mul]; ac_rfl
          _ ≤ (A * a^2) * (T^loss n)^2 := Nat.mul_le_mul_right _ h
          _ = A * (a * T^loss n)^2 := by rw [Nat.mul_pow a, Nat.mul_assoc]
          _ ≤ A * (A^loss n * m^(loss n + 1))^2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scaled _)
          _ = _ := by
            rw [Nat.mul_pow, show loss (n+1) + 1 = (loss n+1)*2 by rw [loss]; omega,
              loss, Nat.pow_succ A, Nat.pow_mul A, Nat.pow_mul m]
            ac_rfl

/-- The balancing condition m^N ≤ T^D bounds the final h-fold panel
by a constant times T. This uses the same N/D as lowerPower. -/
theorem upperPower {n A T m s h : Nat} (p : Compress A T n m s)
    (ap : 0 < A) (tp : 0 < T)
    (budget : m^(numerator n h) ≤ T^(denominator n h)) :
    s^h ≤ A^(loss n*h) * T := by
  cases compressionBound p ap tp with
  | inl small =>
    rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left small _) (Nat.le_mul_of_pos_right _ tp)
  | inr scaled =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := loss n*h) tp)
    calc
      s^h * T^(loss n*h) = (s*T^loss n)^h := by rw [Nat.mul_pow, Nat.pow_mul]
      _ ≤ (A^loss n * m^(loss n+1))^h := Nat.pow_le_pow_left scaled h
      _ = A^(loss n*h) * m^(numerator n h) := by
        rw [Nat.mul_pow,numerator,Nat.pow_mul A,Nat.pow_mul m]
      _ ≤ A^(loss n*h)*T^(denominator n h) := Nat.mul_le_mul_left _ budget
      _ = A^(loss n*h)*T * T^(loss n*h) := by rw [denominator,Nat.pow_succ]; ac_rfl


/-- Tabulated exponents of §3.4. A rational exponent u/v is certified
by cross multiplication against the unnormalized numerator and denominator. -/
def Entry (K r h u v : Nat) : Prop :=
  Sharp K r h ∧ numerator (r-1) h * v = denominator (r-1) h * u

instance (K r h u v : Nat) : Decidable (Entry K r h u v) := by
  unfold Entry Sharp
  infer_instance

theorem width_table :
    Entry 4 1 3 3 1 ∧ Entry 4 2 2 4 3 ∧ Entry 4 3 2 8 7 ∧
    Entry 6 1 3 3 1 ∧ Entry 6 2 3 3 2 ∧ Entry 6 3 2 8 7 ∧ Entry 6 4 2 16 15 ∧
    Entry 8 1 4 4 1 ∧ Entry 8 2 3 3 2 ∧ Entry 8 3 3 6 5 ∧ Entry 8 4 2 16 15 := by
  decide

end Distinctions.Rounds

