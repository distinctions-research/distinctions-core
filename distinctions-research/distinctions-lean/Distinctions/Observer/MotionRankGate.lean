module

public import Mathlib.Algebra.Ring.Periodic

@[expose] public section

/-!
# A moving comparison made from two following marks

Every pair of indices meets. At each meeting, a trade is allowed only
between equal colors. Each shell must trade at least once in every
five consecutive meetings. On a single stream a one-flag means that
both following colors differ from the incident color.

The shell deadlines alone force the opposed spacing languages for
this gate. Conversely, these languages force the decision even for
a scheduler with the full future available.
-/

namespace Distinctions.Observer.MotionRank

abbrev Stream := ℤ → Bool

def flag (x : Stream) (i : ℤ) : Bool :=
  (x (i+1) ^^ x i) && (x (i+2) ^^ x i)

def gate (x y : Stream) (i j : ℤ) : Prop := flag x i ≠ flag y j

structure Service (x y : Stream) (trade : ℤ → ℤ → Prop) : Prop where
  compatible : ∀ i j, trade i j → x i = y j
  upper : ∀ i j, ∃ k, j ≤ k ∧ k < j+5 ∧ trade i k
  lower : ∀ i j, ∃ k, i ≤ k ∧ k < i+5 ∧ trade k j

/-- The rare color appears at least once every five positions.
The two positions after any occurrence have the other color. -/
structure Stock (x : Stream) (r : Bool) : Prop where
  apart : ∀ i, x i = r → x (i+1) ≠ r ∧ x (i+2) ≠ r
  frequent : ∀ i, ∃ k, i ≤ k ∧ k < i+5 ∧ x k = r

variable {x y : Stream} {r : Bool} {trade : ℤ → ℤ → Prop}

theorem flag_iff (x : Stream) (i : ℤ) :
    flag x i = true ↔ x (i+1) ≠ x i ∧ x (i+2) ≠ x i := by
  unfold flag
  cases x i <;> cases x (i+1) <;> cases x (i+2) <;> decide

private theorem same {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  revert ha hb
  cases a <;> cases b <;> cases c <;> decide

theorem quiet (x : Stream) : ∃ i, flag x i = false := by
  cases h : flag x 0
  · exact ⟨0,h⟩
  · obtain ⟨ha,hb⟩ := (flag_iff x 0).mp h
    refine ⟨0+1,?_⟩
    cases ht : flag x (0+1)
    · rfl
    exact False.elim (((flag_iff x _).mp ht).1 (same hb ha))

theorem Service.flip (h : Service x y trade) :
    Service y x (fun j i => trade i j) :=
  ⟨fun j i hij => (h.compatible i j hij).symm,fun j i => h.lower i j,fun j i => h.upper i j⟩

theorem reverse (h : Service x y (gate x y)) : Service y x (gate y x) := by
  have eq : gate y x = fun j i => gate x y i j := by
    funext j i
    exact propext ne_comm
  rw [eq]
  exact h.flip

theorem lit (h : Service x y (gate x y)) : ∃ i, flag x i = true := by
  obtain ⟨j,hj⟩ := quiet y
  obtain ⟨i,_,_,hi⟩ := h.lower 0 j
  unfold gate at hi
  rw [hj] at hi
  exact ⟨i,by cases hx : flag x i <;> simp [hx] at hi ⊢⟩

/-- The meet-all-pairs condition lets a single opposite flag serve
as a reference for an entire class. -/
theorem identify (h : Service x y (gate x y)) (i j : ℤ)
    (hij : flag x i = flag x j) : x i = x j := by
  obtain ⟨k,_,_,hk⟩ := h.upper i 0
  have hj : gate x y j k := by unfold gate at *; rwa [← hij]
  exact (h.compatible i k hk).trans (h.compatible j k hj).symm

theorem classify (h : Service x y (gate x y)) {i : ℤ} (hi : flag x i = true) (j : ℤ) :
    flag x j = true ↔ x j = x i := by
  constructor
  · intro hj
    exact identify h _ _ (hj.trans hi.symm)
  intro hji
  by_contra hn
  have ha := ((flag_iff x i).mp hi).1
  have hb : flag x (i+1) = flag x j := by
    by_contra hh
    have sameFlag := same hh (show true ≠ flag x j from Ne.symm hn)
    exact ha (identify h _ _ (sameFlag.trans hi.symm))
  exact ha ((identify h _ _ hb).trans hji)

theorem inferred (h : Service x y (gate x y)) {i : ℤ} (hi : flag x i = true) :
    Stock x (x i) := by
  constructor
  · intro j hj
    have ht := (flag_iff x j).mp ((classify h hi j).mpr hj)
    rwa [hj] at ht
  intro j
  obtain ⟨k,hk⟩ := quiet y
  obtain ⟨l,hl,hu,hh⟩ := h.lower j k
  unfold gate at hh
  rw [hk] at hh
  exact ⟨l,hl,hu,(classify h hi l).mp (by cases ht : flag x l <;> simp [ht] at hh ⊢)⟩

theorem opposed (h : Service x y (gate x y)) : ∃ r, Stock x r ∧ Stock y (!r) := by
  obtain ⟨i,hi⟩ := lit h
  obtain ⟨j,hj⟩ := lit (reverse h)
  obtain ⟨k,hk⟩ := quiet y
  have diff : y j ≠ y k := by
    intro he
    have := (classify (reverse h) hj k).mpr he.symm
    rw [hk] at this
    contradiction
  have eq := h.compatible i k (by simp [gate,hi,hk])
  have flip : (!x i) = y j := same (by rw [← eq]; simp) diff
  exact ⟨x i,inferred h hi,by rw [flip]; exact inferred (reverse h) hj⟩

theorem Stock.mark (h : Stock x r) (i : ℤ) :
    flag x i = true ↔ x i = r := by
  rw [flag_iff]
  constructor
  · rintro ⟨ha,hb⟩
    by_contra hn
    have h₁ := same ha (Ne.symm hn)
    have h₂ := same hb (Ne.symm hn)
    exact (h.apart _ h₁).1 (by rw [show i+1+1 = i+2 by omega,h₂])
  · intro he
    rw [he]
    exact h.apart i he

theorem Stock.cover (h : Stock x r) (i : ℤ) (b : Bool) :
    ∃ k, i ≤ k ∧ k < i+5 ∧ x k = b := by
  by_cases eq : b = r
  · rw [eq]; exact h.frequent i
  by_cases hi : x i = r
  · exact ⟨i+1,by omega,by omega,same (h.apart i hi).1 eq⟩
  exact ⟨i,le_rfl,by omega,same hi eq⟩

theorem decision (hx : Stock x r) (hy : Stock y (!r)) (i j : ℤ) :
    gate x y i j ↔ x i = y j := by
  have hi := hx.mark i
  have hj := hy.mark j
  unfold gate
  revert hi hj
  cases flag x i <;> cases flag y j <;> cases x i <;> cases y j <;> cases r <;> decide

theorem operates (x y : Stream) :
    Service x y (gate x y) ↔ ∃ r, Stock x r ∧ Stock y (!r) := by
  refine ⟨opposed,?_⟩
  rintro ⟨r,hx,hy⟩
  refine ⟨fun i j => (decision hx hy i j).mp,?_,?_⟩
  · intro i j
    obtain ⟨k,hk,hu,he⟩ := hy.cover j (x i)
    exact ⟨k,hk,hu,(decision hx hy i k).mpr he.symm⟩
  · intro i j
    obtain ⟨k,hk,hu,he⟩ := hx.cover i (y j)
    exact ⟨k,hk,hu,(decision hx hy k j).mpr he⟩

theorem Stock.unique (h : Stock x r) {i k : ℤ}
    (hi : x i = r) (hk : x k = r) (hl : i-2 ≤ k) (hu : k ≤ i+2) :
    k = i := by
  have a := (h.apart i hi).1
  have b := (h.apart i hi).2
  have c := (h.apart k hk).1
  have d := (h.apart k hk).2
  by_contra hn
  rcases (show k = i+1 ∨ k = i+2 ∨ i = k+1 ∨ i = k+2 by omega) with e|e|e|e
  · exact a (e ▸ hk)
  · exact b (e ▸ hk)
  · exact c (e ▸ hi)
  · exact d (e ▸ hi)

/-- The five visits centered at the rare occurrence contain just
one possible color match for the opposite shell. -/
theorem forced (h : Service x y trade) (hx : Stock x r) (hy : Stock y (!r))
    (i j : ℤ) : trade i j ↔ x i = y j := by
  refine ⟨h.compatible i j,?_⟩
  intro eq
  by_cases hi : x i = r
  · obtain ⟨k,hl,hu,ht⟩ := h.lower (i-2) j
    have hk := (h.compatible _ _ ht).trans (eq.symm.trans hi)
    rwa [hx.unique hi hk hl (by omega)] at ht
  · have hj : y j = !r := same (eq ▸ hi) (by simp)
    obtain ⟨k,hl,hu,ht⟩ := h.upper i (j-2)
    have hk := (h.compatible _ _ ht).symm.trans (eq.trans hj)
    rwa [hy.unique hj hk hl (by omega)] at ht

end Distinctions.Observer.MotionRank
