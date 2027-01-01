module

public import Distinctions.Observer.ReturnHome
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# A disagreement moves without healing

Depth zero pairs the positive at origin i with the negative at i+1.
The two initial diagonals determine every later discrepancy. A ray can
lose a discrepancy through its boundary. A periodic array cannot.
-/

namespace Distinctions.Observer.ReturnHome
namespace Defect
local infixl:65 " ⊞ " => add

def twist : ℕ → Word → Word
  | 0, x => x
  | k+1, x => S (twist k x)

theorem vanishes (x y : Word) : x ⊞ y = zero ↔ x = y := by
  constructor
  · intro h
    have e := congrArg (add x) h
    exact (by simpa using e.symm)
  · rintro rfl
    exact add_self x

theorem untwist (k : ℕ) (w : Word) : twist k w = zero ↔ w = zero := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [twist, ← ih]
    exact ⟨fun h => congrArg S h, fun h => congrArg S h⟩

variable (B : ℕ → State)

theorem jump (i n k : ℕ) :
    defect (propagate B i (n + 2*k)) = twist k (defect (propagate B (i+k) n)) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, defect_travels, ih, twist,
      show i+1+k = i+(k+1) by omega]

/-- Site conditions on the ray. At its open end the negative
second word of origin zero never participates. -/
theorem ray :
    (∀ i n, defect (propagate B i n) = zero) ↔
      ∀ i, (B i).1.1 = (B i).2.1 ∧ (B i).2.2 = (B (i+1)).1.2 := by
  constructor
  · exact fun h i => ⟨(vanishes ..).mp (h i 0), (vanishes ..).mp (h i 1)⟩
  · intro h i n
    have split : n = n%2 + 2*(n/2) := by omega
    rw [split, jump, untwist]
    rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with e|e
    · rw [e]; exact (vanishes ..).mpr (h _).1
    · rw [e]; exact (vanishes ..).mpr (h _).2

/-- The four words are indexed by origin. Periodicity of x and y
brings their zeroth letters into the second layer. -/
theorem ring {N : ℕ} (pos : 0 < N) (a x b y : ℕ → Word)
    (periodX : ∀ i, x (i+N) = x i) (periodY : ∀ i, y (i+N) = y i) :
    (∀ i n, defect (propagate (fun j => ((a j,x j),(b (j+1),y (j+1)))) i n) = zero) ↔
      ∀ i, a i = b (i+1) ∧ x i = y i := by
  rw [ray]
  constructor
  · intro h i
    refine ⟨(h i).1, ?_⟩
    have r : y (i+N-1+1) = x (i+N-1+1) := (h (i+N-1)).2
    rw [show i+N-1+1 = i+N by omega, periodX, periodY] at r
    exact r.symm
  · exact fun h i => ⟨(h i).1, (h (i+1)).2.symm⟩

/-- Eventual alignment on the ring already implies perfect alignment
at launch. No assumption of even circumference is needed. -/
theorem cannot_heal {N : ℕ} (pos : 0 < N) (period : ∀ i, B (i+N) = B i)
    (start : ℕ) (late : ∀ n, start ≤ n → ∀ i, defect (propagate B i n) = zero) :
    ∀ i n, defect (propagate B i n) = zero := by
  have repeatB (i k : ℕ) : B (i+k*N) = B i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, period, ih]
  have early (i n : ℕ) :
      defect (propagate B (i+start*N) n) = zero := by
    have le : start ≤ start*N := Nat.le_mul_of_pos_right _ pos
    have h := late (n+2*start) (by omega) (i+start*N-start)
    rw [jump, untwist, show i+start*N-start+start = i+start*N by omega] at h
    exact h
  apply (ray B).mpr
  intro i
  have u : (B (i+start*N)).1.1 = (B (i+start*N)).2.1 :=
    (vanishes ..).mp (early i 0)
  have v : (B (i+start*N)).2.2 = (B (i+start*N+1)).1.2 :=
    (vanishes ..).mp (early i 1)
  rw [repeatB] at u
  rw [show i+start*N+1 = i+1+start*N by omega, repeatB, repeatB] at v
  exact ⟨u,v⟩

section Counting
variable {ι : Type} (next : Equiv.Perm ι)

/-- The state here groups siblings at one origin, before they separate. -/
def Prepared (u : ι → State) : Prop :=
  ∀ i, (u i).1.1 = (u (next i)).2.1 ∧ (u i).1.2 = (u i).2.2

/-- Enumerate the sites by any surjective traversal following `next`.
Its first incident pair contains rays from neighboring origins. -/
theorem prepared_iff (site : ℕ → ι) (covers : Function.Surjective site)
    (walk : ∀ i, site (i+1) = next (site i)) (u : ι → State) :
    (∀ i n, defect (propagate (fun j =>
      ((u (site j)).1, (u (site (j+1))).2)) i n) = zero) ↔ Prepared next u := by
  rw [ray]
  constructor
  · intro h j
    obtain ⟨i, hi⟩ := covers j
    obtain ⟨k, hk⟩ := covers (next.symm j)
    have p : site (k+1) = j := by rw [walk, hk, next.apply_symm_apply]
    have a : (u (site i)).1.1 = (u (site (i+1))).2.1 := (h i).1
    have b : (u (site (k+1))).2.2 = (u (site (k+1))).1.2 := (h k).2
    rw [walk, hi] at a
    rw [p] at b
    exact ⟨a,b.symm⟩
  · intro h i
    have a := (h (site i)).1
    rw [← walk] at a
    exact ⟨a, (h (site (i+1))).2.symm⟩

/-- A free ray per origin parametrizes all aligned launches. -/
def preparedEquiv : (ι → Ray) ≃ {u : ι → State // Prepared next u} where
  toFun f := ⟨fun i => (f i, ((f (next.symm i)).1, (f i).2)), by
    intro i; simp⟩
  invFun u i := (u.val i).1
  left_inv _ := rfl
  right_inv u := by
    apply Subtype.ext
    funext i
    exact Prod.ext rfl (Prod.ext (by
      have h := (u.property (next.symm i)).1
      rw [next.apply_symm_apply] at h
      exact h) (u.property i).2)

open scoped Classical in
theorem prepared_count [Fintype ι] :
    Fintype.card {u : ι → State // Prepared next u} = 16 ^ Fintype.card ι := by
  rw [← Fintype.card_congr (preparedEquiv next), Fintype.card_fun]
  simp [Ray, Word, Fintype.card_prod]

/-- If the admissible local supports combine freely across distinct
neighboring origins, both first words at each site are constant.
Only the two-bit shared second word can vary. -/
theorem independent (C : ι → Set State) (occupied : ∀ i, (C i).Nonempty)
    (neighbors : ∀ i, ∀ u ∈ C i, ∀ v ∈ C (next i), u.1.1 = v.2.1)
    (siblings : ∀ i, ∀ u ∈ C i, u.1.2 = u.2.2)
    (i : ι) [Fintype (C i)] : Fintype.card (C i) ≤ 4 := by
  obtain ⟨r, hr⟩ := occupied (next i)
  obtain ⟨l, hl⟩ := occupied (next.symm i)
  have left := neighbors (next.symm i) l hl
  rw [next.apply_symm_apply] at left
  have inj : Function.Injective (fun u : C i => u.val.1.2) := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ e
    have a := (neighbors i u hu r hr).trans (neighbors i v hv r hr).symm
    have b := (left u hu).symm.trans (left v hv)
    have c := (siblings i u hu).symm.trans (e.trans (siblings i v hv))
    exact Subtype.ext (Prod.ext (Prod.ext a e) (Prod.ext b c))
  have bound := Fintype.card_le_of_injective _ inj
  simpa [Word, Fintype.card_prod] using bound

theorem independent_count [Fintype ι] [DecidableEq ι]
    (C : ι → Set State) [∀ i, Fintype (C i)] (occupied : ∀ i, (C i).Nonempty)
    (neighbors : ∀ i, ∀ u ∈ C i, ∀ v ∈ C (next i), u.1.1 = v.2.1)
    (siblings : ∀ i, ∀ u ∈ C i, u.1.2 = u.2.2) :
    Fintype.card (∀ i, C i) ≤ 4 ^ Fintype.card ι := by
  rw [Fintype.card_pi]
  have le (s : Finset ι) : (∏ i ∈ s, Fintype.card (C i)) ≤ 4 ^ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_not_mem hi, pow_succ']
      exact Nat.mul_le_mul (independent next C occupied neighbors siblings i) ih
  exact le Finset.univ

end Counting

/-- Pick any family of distinct launches whose first L good returns
all share one visible value. Even allowing arbitrary hidden encodings,
the bank must name every launch and every positive age simultaneously. -/
theorem hidden_bank {V H A : Type} [Fintype H] [Fintype A]
    (T : V × H → V × H) (inj : Function.Injective T)
    (v : V) (start : A → V × H) (distinct : Function.Injective start)
    (outside : ∀ a, (start a).1 ≠ v) (L : ℕ)
    (inside : ∀ a, stays T (fun s => s.1 = v) (start a) L) :
    L * Fintype.card A ≤ Fintype.card H := by
  let name (p : Fin L × A) := (run T (p.1.val+1) (start p.2)).2
  have within (i : Fin L) (a : A) : stays T (fun s => s.1 = v) (start a) (i.val+1) :=
    fun n pos le => inside a n pos (le.trans i.isLt)
  have one : Function.Injective name := by
    rintro ⟨i,a⟩ ⟨j,b⟩ e
    have visible := (inside a _ (Nat.succ_pos i.val) i.isLt).trans
      (inside b _ (Nat.succ_pos j.val) j.isLt).symm
    have both := age_distinguishes T (fun s => s.1 = v) (fun _ _ h => inj h)
      _ _ _ _ (outside a) (outside b) (within i a) (within j b) (Prod.ext visible e)
    exact Prod.ext (Fin.ext (Nat.succ.inj both.1)) (distinct both.2)
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective name one

end Defect
end Distinctions.Observer.ReturnHome





