module

public import Flux

@[expose] public section

/-!
# Two finite bounds on the lifetime of a directional record

At any date the receiver may use a new bounded test on the complete
state. An exact date requires a holding probability H/D > 0 to obtain
the first universal estimate. The second only needs uncertainty between
two neighboring dates, with the same test used for both. The remaining
budget is nonnegative even for a periodic chain.
-/

namespace Seed
variable {V : Type}

/-- A finite sum, with the horizon excluded. -/
def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n + f n

theorem total_le {f g : Nat → Int} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) :
    total f n ≤ total g n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [total,total]
    exact Int.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem total_mul (a : Int) (f : Nat → Int) (n : Nat) :
    total (fun t => a * f t) n = a * total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,total,ih,Int.mul_add]

theorem total_const (k : Int) (n : Nat) :
    total (fun _ => k) n = (n : Int) * k := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]

theorem telescope (f : Nat → Int) (n : Nat) :
    total (fun t => f t - f (t+1)) n = f 0 - f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih]; omega

theorem test_norm (xs : List V) {f : V → Int} {R : Int}
    (h : ∀ x, -R ≤ f x ∧ f x ≤ R) :
    Q xs f ≤ (xs.length : Int) * sq R := by
  rw [← sum_const]
  apply sum_le
  intro x _
  obtain ⟨a,b⟩ := h x
  by_cases k : 0 ≤ f x
  · exact Int.mul_self_le_mul_self k b
  · unfold sq
    rw [← Int.neg_mul_neg (f x)]
    exact Int.mul_self_le_mul_self (by omega) (by omega)

theorem test_bound (xs : List V) (u : V → Int) {f : V → Int} {B : Int}
    (h : Q xs f ≤ B) : sq (pair xs u f) ≤ B * Q xs u := by
  rw [Int.mul_comm B]
  exact Int.le_trans (cs xs u f) (Int.mul_le_mul_of_nonneg_left h (Q_nn _ _))

namespace Network

variable (G : Network V)
abbrev Flow (V : Type) := Edge V → Int
abbrev Trace (V : Type) := Nat → V → Int

def Runs (u : Trace V) (n : Nat) := ∀ t, t < n → G.Tick (u t) (u (t+1))

def carry (J : Flow V) (u : Trace V) : Nat → Flow V
  | 0 => J
  | t+1 => update (carry J u t) (u t)

def adjacent (u : Trace V) (t : Nat) (x : V) := u t x + u (t+1) x

variable {G} {J : Flow V} {u : Trace V} {n : Nat}

theorem propagated (c : G.Carries J (u 0)) (h : G.Runs u n) {t : Nat} (ht : t ≤ n) :
    G.Carries (carry J u t) (u t) := by
  induction t with
  | zero => exact c
  | succ t ih => exact carry_next (ih (by omega)) (h t (by omega))

theorem full_identity (c : G.Carries J (u 0)) (h : G.Runs u n) :
    G.D * total (fun t => Q G.sites (adjacent u t)) n +
      G.reserve (carry J u n) (u n) = G.reserve J (u 0) := by
  induction n with
  | zero => simp [total,carry]
  | succ n ih =>
    have a := reserve_step (propagated c h (show n ≤ n+1 by omega)) (h n (by omega))
    have b := ih (fun t ht => h t (by omega))
    rw [total,Int.mul_add,carry]
    unfold adjacent at *
    omega

theorem hold_budget (c : G.Carries J (u 0)) (h : G.Runs u n) :
    2*G.H * total (fun t => Q G.sites (u t)) n + Q G.bonds (carry J u n) ≤
      Q G.bonds J := by
  induction n with
  | zero => simp [total,carry]
  | succ n ih =>
    have a := loss (propagated c h (show n ≤ n+1 by omega))
    have b := ih (fun t ht => h t (by omega))
    have r := Q_nn G.rest (u n)
    have q := Q_nn G.bonds (plus (u n))
    rw [total,Int.mul_add,carry,Int.mul_assoc 2 G.H (Q _ _)]
    omega

/-- A separate test is allowed at every age. -/
def score (G : Network V) (u f : Trace V) (n : Nat) :=
  total (fun t => sq (pair G.sites (u t) (f t))) n

theorem score_le (u f : Trace V) {B : Int}
    (b : ∀ t, t < n → Q G.sites (f t) ≤ B) :
    G.score u f n ≤ B * total (fun t => Q G.sites (u t)) n := by
  rw [← total_mul]
  exact total_le (fun t ht => test_bound _ _ (b t ht))

theorem exact_budget (c : G.Carries J (u 0)) (h : G.Runs u n)
    (f : Trace V) {B : Int} (pos : 0 ≤ B) (b : ∀ t, t < n → Q G.sites (f t) ≤ B) :
    2*G.H * G.score u f n ≤ B * Q G.bonds J := by
  have h₁ := Int.mul_le_mul_of_nonneg_left (score_le u f b)
    (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) G.holding)
  have e := hold_budget c h
  have nn := Q_nn G.bonds (carry J u n)
  have h₂ := Int.mul_le_mul_of_nonneg_left (show
    2*G.H * total (fun t => Q G.sites (u t)) n ≤ Q G.bonds J by omega) pos
  apply Int.le_trans h₁
  rw [Int.mul_left_comm]
  exact h₂

/-- The test compares the sum of the two neighboring signed densities.
Divide by two when forming the randomized reader's mean. -/
theorem adjacent_budget (c : G.Carries J (u 0)) (h : G.Runs u n)
    (f : Trace V) {B : Int} (pos : 0 ≤ B) (b : ∀ t, t < n → Q G.sites (f t) ≤ B) :
    G.D * G.score (adjacent u) f n ≤ B * G.reserve J (u 0) := by
  have nn := reserve_nn (propagated c h (Nat.le_refl n))
  have s := full_identity c h
  have g := Int.mul_le_mul_of_nonneg_left (score_le (adjacent u) f b)
    (Int.le_of_lt G.positive)
  apply Int.le_trans g
  rw [Int.mul_left_comm]
  exact Int.mul_le_mul_of_nonneg_left (by omega) pos

/-- Budget for a proposed source of renewed direction. Replacement
of the edge flow must pay the net change in the residual reserve.
Every measurement here uses the pre-renewal pair of densities. -/
theorem renewal (cost : Nat → Int) (v : Trace V) (flows : Nat → Flow V)
    (c : ∀ t, t ≤ n → G.Carries (flows t) (u t))
    (move : ∀ t, t < n → G.Tick (u t) (v t))
    (paid : ∀ t, t < n → G.reserve (flows (t+1)) (u (t+1)) ≤
        G.reserve (update (flows t) (u t)) (v t) + cost t) :
    G.D * total (fun t => Q G.sites (fun x => u t x + v t x)) n ≤
      G.reserve (flows 0) (u 0) + total cost n := by
  let r := fun i => G.reserve (flows i) (u i)
  have step : ∀ t, t < n → G.D * Q G.sites (fun x => u t x + v t x) - cost t ≤
      r t - r (t+1) := by
    intro t ht
    have e := reserve_step (c t (by omega)) (move t ht)
    have p := paid t ht
    unfold r
    omega
  have s := total_le step
  rw [telescope] at s
  have group (k : Nat) : total (fun t =>
      G.D * Q G.sites (fun x => u t x + v t x) - cost t) k =
      G.D * total (fun t => Q G.sites (fun x => u t x + v t x)) k - total cost k := by
    induction k with
    | zero => simp [total]
    | succ k ih => rw [total,ih,total,total,Int.mul_add]; omega
  rw [group] at s
  have nn := reserve_nn (c n (Nat.le_refl _))
  unfold r at s
  omega

end Network
end Seed
