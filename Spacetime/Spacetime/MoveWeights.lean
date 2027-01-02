module

public import Std

@[expose] public section

/-!
# Local cross equations determine every joint count
Paths have inclusive indices 0..n and 0..m, allowing singletons.
Functions outside this rectangle are unconstrained. All values are natural
counts. A single rational scale is expressed using a positive denominator.
-/

namespace MoveWeights

abbrev Path := Nat → Nat
abbrev Table := Nat → Nat → Nat

def Positive (n : Nat) (g : Path) : Prop := ∀ i, i ≤ n → 0 < g i

def Cross (n m : Nat) (g h : Path) (w : Table) : Prop :=
  (∀ i j, i < n → j ≤ m → w i j * g (i+1) = w (i+1) j * g i) ∧
  (∀ i j, i ≤ n → j < m → w i j * h (j+1) = w i (j+1) * h j)

/-- w(i,j) = (A/B) g(i) h(j). The numerator may vanish. -/
def Factor (n m : Nat) (g h : Path) (w : Table) (A B : Nat) : Prop :=
  0 < B ∧ ∀ i j, i ≤ n → j ≤ m → w i j * B = A * (g i * h j)

private theorem chain (n : Nat) (g u : Path) (pg : Positive n g)
    (step : ∀ i, i < n → u i * g (i+1) = u (i+1) * g i)
    (i : Nat) (hi : i ≤ n) : u i * g 0 = u 0 * g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have le := Nat.le_of_succ_le hi
    apply Nat.mul_right_cancel (pg i le)
    calc
      _ = u (i+1) * g i * g 0 := by ac_rfl
      _ = u i * g (i+1) * g 0 := by rw [step i hi]
      _ = u i * g 0 * g (i+1) := by ac_rfl
      _ = _ := by rw [ih le]; ac_rfl

variable {n m : Nat} {g h : Path} {w : Table} {A B : Nat}

theorem anchored (pg : Positive n g) (ph : Positive m h) (r : Cross n m g h w) :
    Factor n m g h w (w 0 0) (g 0 * h 0) := by
  refine ⟨Nat.mul_pos (pg 0 (Nat.zero_le n)) (ph 0 (Nat.zero_le m)), ?_⟩
  intro i j hi hj
  have hor : w i j * g 0 = w 0 j * g i :=
    chain n g (fun u => w u j) pg (fun u hu => r.1 u j hu hj) i hi
  have ver : w 0 j * h 0 = w 0 0 * h j :=
    chain m h (w 0) ph (fun v hv => r.2 0 v (Nat.zero_le n) hv) j hj
  calc
    _ = w i j * g 0 * h 0 := by ac_rfl
    _ = w 0 j * h 0 * g i := by rw [hor]; ac_rfl
    _ = _ := by rw [ver]; ac_rfl

theorem allPairs (f : Factor n m g h w A B)
    (i j u v : Nat) (hi : i ≤ n) (hj : j ≤ m) (hu : u ≤ n) (hv : v ≤ m) :
    w i j * (g u * h v) = w u v * (g i * h j) := by
  apply Nat.mul_right_cancel f.1
  calc
    _ = w i j * B * (g u * h v) := by ac_rfl
    _ = w u v * B * (g i * h j) := by rw [f.2 i j hi hj, f.2 u v hu hv]; ac_rfl
    _ = _ := by ac_rfl

theorem localOfFactor (pg : Positive n g) (ph : Positive m h)
    (f : Factor n m g h w A B) : Cross n m g h w := by
  constructor
  · intro i j hi hj
    apply Nat.mul_right_cancel (ph j hj)
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact allPairs f i j (i+1) j (Nat.le_of_lt hi) hj hi hj
  · intro i j hi hj
    apply Nat.mul_right_cancel (pg i hi)
    rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm (h (j+1)), Nat.mul_comm (h j)]
    exact allPairs f i j i (j+1) hi (Nat.le_of_lt hj) hi hj

theorem factor_iff (pg : Positive n g) (ph : Positive m h) :
    Cross n m g h w ↔ ∃ A B, Factor n m g h w A B :=
  ⟨fun r => ⟨_,_,anchored pg ph r⟩,
   fun ⟨_,_,f⟩ => localOfFactor pg ph f⟩

/-- With every native edge present, omitting even one joint move forces
the entire table to vanish. -/
theorem missing (pg : Positive n g) (ph : Positive m h) (r : Cross n m g h w)
    (i j : Nat) (hi : i ≤ n) (hj : j ≤ m) (hole : w i j = 0)
    (u v : Nat) (hu : u ≤ n) (hv : v ≤ m) : w u v = 0 := by
  have eq := allPairs (anchored pg ph r) u v i j hu hv hi hj
  rw [hole, Nat.zero_mul] at eq
  exact (Nat.mul_eq_zero.mp eq).resolve_right
    (Nat.ne_of_gt (Nat.mul_pos (pg i hi) (ph j hj)))

/-- Sum over the inclusive path. -/
def total : Nat → Path → Nat
  | 0, f => f 0
  | t+1, f => total t f + f (t+1)

def mass (n m : Nat) (w : Table) := total n (fun i => total m (w i))

theorem totalBound (pg : Positive n g) : n+1 ≤ total n g := by
  induction n with
  | zero => exact pg 0 (Nat.zero_le _)
  | succ n ih =>
    rw [total]
    exact Nat.add_le_add (ih (fun i hi => pg i (Nat.le_succ_of_le hi)))
      (pg (n+1) (Nat.le_refl _))

private theorem totalPositive (pg : Positive n g) : 0 < total n g :=
  Nat.lt_of_lt_of_le (Nat.succ_pos n) (totalBound pg)

/-- Any one live joint move costs at least one event per cell of the
entire rectangle. Constant unit counts meet this lower bound. -/
theorem massBound (pg : Positive n g) (ph : Positive m h) (r : Cross n m g h w)
    (i j : Nat) (hi : i ≤ n) (hj : j ≤ m) (live : 0 < w i j) :
    (n+1)*(m+1) ≤ mass n m w := by
  have row : ∀ u, u ≤ n → m+1 ≤ total m (w u) := by
    intro u hu
    apply totalBound
    intro v hv
    exact Nat.pos_of_ne_zero (fun hole =>
      Nat.ne_of_gt live (missing pg ph r u v hu hv hole i j hi hj))
  suffices bound : ∀ k, k ≤ n → (k+1)*(m+1) ≤ total k (fun u => total m (w u)) from
    bound n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero => rw [Nat.one_mul, total]; exact row 0 hk
  | succ k ih =>
    rw [Nat.succ_mul, total]
    exact Nat.add_le_add (ih (Nat.le_of_succ_le hk)) (row (k+1) hk)

private theorem sumRule (s : Nat) (p q : Path) (x y : Nat)
    (eq : ∀ i, i ≤ s → x*p i = q i*y) : x*total s p = total s q*y := by
  induction s with
  | zero => exact eq 0 (Nat.zero_le _)
  | succ s ih =>
    rw [total, total, Nat.mul_add, Nat.add_mul, eq _ (Nat.le_refl _)]
    rw [ih (fun i hi => eq i (Nat.le_succ_of_le hi))]

theorem normalized (pg : Positive n g) (ph : Positive m h) :
    Cross n m g h w ↔ Factor n m g h w (mass n m w) (total n g * total m h) := by
  refine ⟨fun r => ⟨Nat.mul_pos (totalPositive pg) (totalPositive ph), ?_⟩,
    localOfFactor pg ph⟩
  intro i j hi hj
  calc
    _ = (w i j * total m h) * total n g := by ac_rfl
    _ = _ := by
      unfold mass
      apply sumRule
      intro u hu
      calc
        _ = (w i j * g u) * total m h := by ac_rfl
        _ = _ := by
          apply sumRule
          intro v hv
          rw [Nat.mul_assoc]
          exact allPairs (anchored pg ph r) i j u v hi hj hu hv

#print axioms anchored
#print axioms factor_iff
#print axioms missing
#print axioms massBound
#print axioms normalized

end MoveWeights
