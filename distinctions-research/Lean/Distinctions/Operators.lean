module

public import Std

@[expose] public section
/-!
# The last bit, §§13.2 and 16. Exact operator obstruction.

All maps act on the word alphabet. The obstruction itself needs neither matrices
nor a linearity assumption on A, B or T. The twist equation is only used on
the image of T. We prove finiteness of the common period by finite descent.
-/
namespace Distinctions.Operators
variable {X : Type}

def it (f : X → X) : Nat → X → X
  | 0 => id
  | n+1 => fun x => f (it f n x)

theorem iter_add (f : X → X) (m n : Nat) (x : X) :
    it f (m+n) x = it f n (it f m x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem multiple (f : X → X) (k n : Nat) (x : X) (h : it f k x = x) :
    it f (k*n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, iter_add, ih, h]

theorem iter_injective {f : X → X} (hf : Function.Injective f) (n : Nat) :
    Function.Injective (it f n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact fun _ _ h => ih (hf h)

/-- A list covering a stream forces a repetition, without decidability hypotheses. -/
theorem repeat_in_list (u : Nat → X) (L : List X) (hu : ∀ n, u n ∈ L) :
    ∃ m n, m < n ∧ u m = u n := by
  induction L generalizing u with
  | nil => have h := hu 0; simp at h
  | cons a t ih =>
    by_cases hit : ∃ n, u n = a
    · obtain ⟨i, hi⟩ := hit
      by_cases more : ∃ j, i < j ∧ u j = a
      · obtain ⟨j, hj, eq⟩ := more
        exact ⟨i, j, hj, hi.trans eq.symm⟩
      · have tail : ∀ j, u (i+1+j) ∈ t := by
          intro j
          rcases List.mem_cons.mp (hu (i+1+j)) with eq|ht
          · exact (more ⟨_, by omega, eq⟩).elim
          · exact ht
        obtain ⟨m,n,lt,eq⟩ := ih (fun j => u (i+1+j)) tail
        exact ⟨i+1+m,i+1+n, by omega,eq⟩
    · apply ih u
      intro n
      exact (List.mem_cons.mp (hu n)).resolve_left (fun he => hit ⟨n,he⟩)

def Period (f : X → X) (n : Nat) := ∀ x, it f n x = x

theorem finite_period (L : List X) (covers : ∀ x, x ∈ L) {f : X → X}
    (hf : Function.Injective f) : ∃ s, 0 < s ∧ Period f s := by
  have point (x : X) : ∃ k, 0 < k ∧ it f k x = x := by
    obtain ⟨m,n,h,e⟩ := repeat_in_list (fun i => it f i x) L (fun _ => covers _)
    refine ⟨n-m, by omega, iter_injective hf m ?_⟩
    rw [← iter_add, Nat.sub_add_cancel (by omega : m ≤ n)]
    exact e.symm
  have aux (l : List X) : ∃ s, 0 < s ∧ ∀ x ∈ l, it f s x = x := by
    induction l with
    | nil => exact ⟨1, by decide, by simp⟩
    | cons a t ih =>
      obtain ⟨m,hm,hmt⟩ := ih
      obtain ⟨k,hk,he⟩ := point a
      refine ⟨k*m, Nat.mul_pos hk hm, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|mem
      · exact multiple f k m x he
      · rw [Nat.mul_comm]
        exact multiple f m k x (hmt x mem)
  obtain ⟨s,hs,h⟩ := aux L
  exact ⟨s,hs,fun x => h x (covers x)⟩

theorem intertwine {A B T : X → X} (rel : ∀ x, T (A x) = B (T x))
    (n : Nat) (x : X) : T (it A n x) = it B n (T x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [it, rel, ih]

theorem power_identity {A B : X → X} (pow : ∀ x, A (A x) = B (B (B x)))
    (k : Nat) (x : X) : it A (2*k) x = it B (3*k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ, iter_add, iter_add, ih]
    exact pow _

/-- Halve any positive even period. Injectivity suffices for the intertwiner. -/
theorem halve {A B T : X → X} (ht : Function.Injective T)
    (rel : ∀ x, T (A x) = B (T x)) (pow : ∀ x, A (A x) = B (B (B x)))
    (k : Nat) (h : Period A (2*k)) : Period A k := by
  intro x
  have e : it A (3*k) x = x := by
    apply ht
    rw [intertwine rel, ← power_identity pow, h]
  rw [show 3*k = 2*k+k by omega, iter_add, h] at e
  exact e

theorem commute_of_period {A B T : X → X} (ht : Function.Injective T)
    (rel : ∀ x, T (A x) = B (T x)) (pow : ∀ x, A (A x) = B (B (B x)))
    (n : Nat) (pos : 0 < n) (h : Period A n) : ∀ x, A (B x) = B (A x) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases even : n % 2 = 0
    · have e : n = 2 * (n/2) := by omega
      exact ih (n/2) (by omega) (by omega) (halve ht rel pow _ (e ▸ h))
    · have eq (x : X) : A x = it B (3*(n/2+1)) x := by
        rw [← power_identity pow, show 2*(n/2+1) = n+1 by omega]
        exact congrArg A (h x).symm
      intro x
      rw [eq (B x), eq x, ← show it B 1 x = B x from rfl, ← iter_add,
          Nat.add_comm 1, it]


/-- §16. The three equations and the two left inverses are inconsistent on
any nontrivial finite binary word space. No assumption on C is needed. -/
theorem obstruction (L : List X) (covers : ∀ x, x ∈ L) (zero witness : X)
    (nz : witness ≠ zero) (add : X → X → X) (cancel : ∀ x, add x x = zero)
    (A B T C D U : X → X)
    (da : ∀ x, D (A x) = x) (ut : ∀ x, U (T x) = x)
    (pow : ∀ x, A (A x) = B (B (B x)))
    (rel : ∀ x, T (A x) = B (T x))
    (inv : ∀ x, C (add (A (B x)) (B (A x))) = x) : False := by
  have ha : Function.Injective A := fun x y e =>
    (da x).symm.trans ((congrArg D e).trans (da y))
  have ht : Function.Injective T := fun x y e =>
    (ut x).symm.trans ((congrArg U e).trans (ut y))
  obtain ⟨n, hp, per⟩ := finite_period L covers ha
  have commute := commute_of_period ht rel pow n hp per
  have same (x : X) : C zero = x := by
    have e := inv x
    rw [commute, cancel] at e
    exact e
  exact nz ((same witness).symm.trans (same zero))

/-- A total free second argument forces additivity after translation to zero. -/
theorem free_gate (zero : X) (add : X → X → X)
    (lz : ∀ x, add zero x = x) (rz : ∀ x, add x zero = x)
    (K V Z : X → X) (v : V zero = zero) (z : Z zero = zero)
    (gate : ∀ a b, K (add a b) = add (Z a) (V b)) :
    K = V ∧ Z = V ∧ ∀ a b, V (add a b) = add (V a) (V b) := by
  have kv : K = V := by
    funext x
    simpa only [lz, z] using gate zero x
  have zv : Z = V := by
    funext x
    simpa only [rz, v, kv] using (gate x zero).symm
  exact ⟨kv, zv, by simpa only [kv, zv] using gate⟩

/-- The same decoder must evaluate the symbol on all later restricted inputs. -/
theorem subsequent_gate (zero : X) (add : X → X → X)
    (lz : ∀ x, add zero x = x) (rz : ∀ x, add x zero = x)
    (K V Z t : X → X) (v : V zero = zero) (z : Z zero = zero)
    (t0 : t zero = zero)
    (gate : ∀ a b, K (add (t a) b) = add (Z a) (V b)) :
    K = V ∧ ∀ a, Z a = V (t a) := by
  have kv : K = V := by
    funext x
    simpa only [t0, lz, z] using gate zero x
  exact ⟨kv, fun x => by simpa only [rz, v, kv] using (gate x zero).symm⟩

/-- Zero tests after a surjective precomposition test the original residual. -/
theorem precomposition (E R : X → X) (sur : Function.Surjective R) (zero : X) :
    (∀ x, E (R x) = zero) ↔ ∀ x, E x = zero := by
  constructor
  · intro h y
    obtain ⟨x,rfl⟩ := sur y
    exact h x
  · exact fun h x => h (R x)

end Distinctions.Operators
