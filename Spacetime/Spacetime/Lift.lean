module

public import Spacetime.Pulse
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# An autonomous path Laplacian from all physical encounters

The `Pulse` dependency is Honeycomb Formation's finite path proof (1 January 2027).
Here configurations are actual finite words, with no external sites.
Every valid triple contributes I minus its involution on the complete
amplitude table. No path phase and no proper-word test is given to this sum.
-/

noncomputable section
namespace PathLift

open PathPulse Finset
variable {C : Type} {k : ℕ}

abbrev Word (C : Type) (k : ℕ) := Fin (2*k+1) → C
abbrev Phase (k : ℕ) := Fin (k+1)

def extend (x : Word C k) (i : ℕ) : C :=
  if hi : i < 2*k+1 then x ⟨i,hi⟩ else x ⟨0, by omega⟩

def state (a : ℕ → C) (t : Phase k) : Word C k := fun i => X a t.val i.val

theorem distinct {a : ℕ → C} (ha : Proper a k) :
    Function.Injective (state (k:=k) a) := by
  intro t u heq
  apply Fin.ext
  by_cases h : t.val < u.val
  · exact False.elim (named_discrimination ha h (Nat.le_of_lt_succ u.isLt)
      (congrFun heq ⟨2*t.val+1, by omega⟩))
  by_cases h : u.val < t.val
  · exact False.elim (named_discrimination ha h (Nat.le_of_lt_succ t.isLt)
      (congrFun heq.symm ⟨2*u.val+1, by omega⟩))
  omega

variable [DecidableEq C]

def act (j : ℕ) (x : Word C k) : Word C k := fun i => F (extend x) j i.val

theorem scatter_twice (z : C × C × C) : scatter (scatter z) = z := by
  rcases z with ⟨a,b,c⟩
  simp only [scatter]
  grind

theorem contact_twice (x : ℕ → C) (j : ℕ) : F (F x j) j = x := by
  unfold F
  rw [window_write, scatter_twice]
  have h (y : C × C × C) :
      write (write x j y) j (window x j) = write x j (window x j) := by
    funext i
    simp only [write]
    split_ifs <;> rfl
  rw [h,write_same]

theorem act_twice {j : ℕ} (hj : j+2 ≤ 2*k) (x : Word C k) : act j (act j x) = x := by
  have h : ∀ i, i ≤ 2*k → extend (act j x) i = F (extend x) j i := by
    intro i hi
    exact dite_eq_left (show i < 2*k+1 by omega)
  funext i
  change F (extend (act j x)) j i.val = _
  rw [contact_congr h hj (Nat.le_of_lt_succ i.isLt),contact_twice]
  exact dite_eq_left i.isLt

theorem act_state (a : ℕ → C) (t : Phase k) {j : ℕ} (hj : j+2 ≤ 2*k) :
    act j (state a t) = fun i => F (X a t.val) j i.val := by
  have h : ∀ i, i ≤ 2*k → extend (state a t) i = X a t.val i := by
    intro i hi
    exact dite_eq_left (show i < 2*k+1 by omega)
  funext i
  exact contact_congr h hj (Nat.le_of_lt_succ i.isLt)

def H (ψ : Word C k → ℂ) (x : Word C k) : ℂ :=
  ∑ j ∈ range (2*k-1), (ψ x - ψ (act j x))

def left (v : Phase k → ℂ) (t : Phase k) : ℂ :=
  if h : 0 < t.val then v t - v ⟨t.val-1,by omega⟩ else 0

def right (v : Phase k → ℂ) (t : Phase k) : ℂ :=
  if h : t.val < k then v t - v ⟨t.val+1,by omega⟩ else 0

def lap (v : Phase k → ℂ) (t : Phase k) : ℂ := left v t + right v t


theorem individual {a : ℕ → C} (ha : Proper a k) (ψ : Word C k → ℂ)
    (t : Phase k) {j : ℕ} (hj : j+2 ≤ 2*k) :
    ψ (state a t) - ψ (act j (state a t)) =
       (if j = 2*t.val-2 then left (ψ ∘ state a) t else 0) +
       (if j = 2*t.val then right (ψ ∘ state a) t else 0) := by
  rw [act_state a t hj]
  obtain ⟨active,forwardStep,backStep⟩ := path_law ha (Nat.le_of_lt_succ t.isLt) hj
  by_cases h : j = 2*t.val
  · obtain ⟨ht,hs⟩ := forwardStep h
    rw [hs,ite_eq_left h]
    have hl : (if j = 2*t.val-2 then left (ψ ∘ state a) t else 0) = 0 := by
      by_cases h0 : 0 < t.val
      · exact ite_eq_right (by omega)
      simp [left,h0]
    rw [hl,zero_add,right,dite_eq_left ht]
    rfl
  rw [ite_eq_right h,add_zero]
  by_cases h' : j+2 = 2*t.val
  · obtain ⟨ht,hs⟩ := backStep h'
    rw [hs,ite_eq_left (show j = 2*t.val-2 by omega),left,dite_eq_left ht]
    rfl
  have hi : F (X a t.val) j = X a t.val := by
    by_contra hbad
    rcases active.mp hbad with hh|hh <;> contradiction
  rw [hi]
  change ψ (state a t) - ψ (state a t) = _
  by_cases h0 : 0 < t.val
  · rw [ite_eq_right (show j ≠ 2*t.val-2 by omega),sub_self]
  simp [left,h0]

theorem restrict_H {a : ℕ → C} (ha : Proper a k) (ψ : Word C k → ℂ) :
    H ψ ∘ state a = lap (ψ ∘ state a) := by
  funext t
  change H ψ (state a t) = _
  unfold H
  have r := fun j (hj : j ∈ range (2*k-1)) =>
    individual ha ψ t (j:=j) (by have := mem_range.mp hj; omega)
  rw [sum_congr rfl r, sum_add_distrib, sum_ite_eq', sum_ite_eq', lap]
  simp only [mem_range]
  congr 1
  · split
    · rfl
    · unfold left
      rw [dite_eq_right (show ¬ 0 < t.val by omega)]
  · split
    · rfl
    · unfold right
      rw [dite_eq_right (show ¬ t.val < k by omega)]

theorem stays {a : ℕ → C} (ha : Proper a k) (t : Phase k) {j : ℕ} (hj : j+2 ≤ 2*k) :
    ∃ u : Phase k, act j (state a t) = state a u := by
  rw [act_state a t hj]
  obtain ⟨active,forwardStep,backStep⟩ := path_law ha (Nat.le_of_lt_succ t.isLt) hj
  by_cases h : F (X a t.val) j = X a t.val
  · exact ⟨t,by rw [h]; rfl⟩
  rcases active.mp h with hf|hb
  · obtain ⟨ht,hs⟩ := forwardStep hf
    exact ⟨⟨t.val+1,by omega⟩,by rw [hs];rfl⟩
  · obtain ⟨_,hs⟩ := backStep hb
    exact ⟨⟨t.val-1,by omega⟩,by rw [hs];rfl⟩

/-- Embed the amplitudes by zero extension outside the physical orbit. -/
def embed (a : ℕ → C) (v : Phase k → ℂ) (x : Word C k) : ℂ := by
  classical
  exact if h : ∃ t : Phase k, state a t = x then v h.choose else 0

theorem evaluate {a : ℕ → C} (ha : Proper a k) (v : Phase k → ℂ) (t : Phase k) :
    embed a v (state a t) = v t := by
  have h : ∃ u : Phase k, state a u = state a t := ⟨t,rfl⟩
  rw [embed,dite_eq_left h,distinct ha h.choose_spec]

theorem away {a : ℕ → C} (v : Phase k → ℂ) {x : Word C k}
    (hx : ¬∃ t : Phase k, state a t = x) : embed a v x = 0 := by
  rw [embed,dite_eq_right hx]

theorem intertwine {a : ℕ → C} (ha : Proper a k) (v : Phase k → ℂ) :
    H (embed a v) = embed a (lap v) := by
  funext x
  by_cases h : ∃ t : Phase k, state a t = x
  · obtain ⟨t,rfl⟩ := h
    have hres : embed a v ∘ state a = v := funext (evaluate ha v)
    have hh := restrict_H ha (embed a v)
    rw [hres] at hh
    rw [evaluate ha]
    exact congrFun hh t
  rw [away _ h,H]
  apply sum_eq_zero
  intro j hj
  have hh : j+2 ≤ 2*k := by have := mem_range.mp hj; omega
  have haway : ¬∃ t : Phase k, state a t = act j x := by
    rintro ⟨t,ht⟩
    obtain ⟨u,hu⟩ := stays ha t hh
    rw [ht,act_twice hh] at hu
    exact h ⟨u,hu.symm⟩
  rw [away _ h,away _ haway,sub_self]

theorem all_powers {a : ℕ → C} (ha : Proper a k) (v : Phase k → ℂ) (m : ℕ) :
    H^[m] (embed a v) = embed a (lap^[m] v) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply',ih,intertwine ha,Function.iterate_succ_apply']


/-- An internal label can be recovered from a specific physical site
once the path phase is known. This formula applies to arbitrary words. -/
theorem has_site {i t k : ℕ} (hi : i ≤ k) (ht : t ≤ k) :
    ∃ j : Fin (2*k+1), ix t j.val = i := by
  by_cases h : i < t
  · refine ⟨⟨2*i+1,by omega⟩,?_⟩
    simp only [ix_odd, h, ite_true]
  by_cases e : i = t
  · refine ⟨⟨2*i,by omega⟩,?_⟩
    simp only [ix_even,e,ite_true,ite_false,Nat.lt_irrefl]
  have hp : t < i := by omega
  obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  refine ⟨⟨2*j+1,by omega⟩,?_⟩
  change ix t (2*j+1) = _
  rw [ix_odd,ite_eq_right (show ¬ j < t by omega)]

omit [DecidableEq C] in
theorem same_phase {a b : ℕ → C} (ha : Proper a k) (hb : Proper b k) (hk : 2 ≤ k)
    {t u : Phase k} (heq : state a t = state b u) : t = u := by
  have ht := Nat.le_of_lt_succ t.isLt
  have hu := Nat.le_of_lt_succ u.isLt
  have compare : ∀ i, i < k →
      (i = t.val ∨ i+1 = t.val ↔ i = u.val ∨ i+1 = u.val) := by
    intro i hi
    have hx : X a t.val (2*i) = X b u.val (2*i) :=
      congrFun heq ⟨2*i,by omega⟩
    have hy : X a t.val (2*i+2) = X b u.val (2*i+2) :=
      congrFun heq ⟨2*i+2,by omega⟩
    have c : X a t.val (2*i) = X a t.val (2*i+2) ↔
        X b u.val (2*i) = X b u.val (2*i+2) := by rw [hx,hy]
    rw [outer_eq ha ht (by omega),outer_eq hb hu (by omega)] at c
    omega
  apply Fin.ext
  by_cases h : t.val = 0
  · have h0 := compare 0 (by omega)
    have h1 := compare 1 (by omega)
    omega
  by_cases h' : t.val = k
  · have h0 := compare (k-2) (by omega)
    have h1 := compare (k-1) (by omega)
    omega
  have h0 := compare (t.val-1) (by omega)
  have h1 := compare t.val (by omega)
  omega

omit [DecidableEq C] in
theorem recover_labels {a b : ℕ → C} (ha : Proper a k) (hb : Proper b k) (hk : 2 ≤ k)
    {t u : Phase k} (heq : state a t = state b u) :
    t = u ∧ ∀ i, i ≤ k → a i = b i := by
  obtain rfl := same_phase ha hb hk heq
  refine ⟨rfl, ?_⟩
  intro i hi
  obtain ⟨j,hj⟩ := has_site hi (Nat.le_of_lt_succ t.isLt)
  have h : a (ix t.val j.val) = b (ix t.val j.val) := congrFun heq j
  rwa [hj] at h

variable {I : Type} [Fintype I]

def bank (a : I → ℕ → C) (v : I → Phase k → ℂ) (x : Word C k) : ℂ :=
  ∑ i, embed (a i) (v i) x

theorem joint_evaluate (a : I → ℕ → C) (ha : ∀ i, Proper (a i) k) (hk : 2 ≤ k)
    (sep : ∀ i j, (∀ s, s ≤ k → a i s = a j s) → i = j)
    (v : I → Phase k → ℂ) (i : I) (t : Phase k) :
    bank a v (state (a i) t) = v i t := by
  unfold bank
  rw [sum_eq_single i, evaluate (ha i)]
  · intro j _ hji
    apply away
    rintro ⟨u,hu⟩
    exact hji (sep j i (recover_labels (ha j) (ha i) hk hu).2)
  · simp

theorem joint_lift (a : I → ℕ → C) (ha : ∀ i, Proper (a i) k)
    (v : I → Phase k → ℂ) :
    H (bank a v) = bank a (fun i => lap (v i)) := by
  funext x
  unfold H bank
  simp_rw [← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact congrFun (intertwine (ha i) (v i)) x

theorem joint_powers (a : I → ℕ → C) (ha : ∀ i, Proper (a i) k)
    (v : I → Phase k → ℂ) (n : ℕ) :
    H^[n] (bank a v) = bank a (fun i => lap^[n] (v i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,joint_lift a ha]
    simp only [Function.iterate_succ_apply']



omit [Fintype I] [DecidableEq C] in
theorem pair_injective (a : I → ℕ → C) (ha : ∀ i, Proper (a i) k) (hk : 2 ≤ k)
    (sep : ∀ i j, (∀ s, s ≤ k → a i s = a j s) → i = j) :
    Function.Injective (fun p : I × Phase k => state (a p.1) p.2) := by
  intro p q hpq
  have h := recover_labels (ha p.1) (ha q.1) hk hpq
  exact Prod.ext (sep _ _ h.2) h.1

theorem bank_zero (a : I → ℕ → C) (v : I → Phase k → ℂ) {x : Word C k}
    (hx : ¬∃ p : I × Phase k, state (a p.1) p.2 = x) : bank a v x = 0 := by
  unfold bank
  apply sum_eq_zero
  intro i _
  apply away
  rintro ⟨t,ht⟩
  exact hx ⟨(i,t),ht⟩

theorem joint_isometry [Fintype C] (a : I → ℕ → C) (ha : ∀ i, Proper (a i) k)
    (hk : 2 ≤ k) (sep : ∀ i j, (∀ s, s ≤ k → a i s = a j s) → i = j)
    (v w : I → Phase k → ℂ) :
    ∑ x, star (bank a v x) * bank a w x =
      ∑ p : I × Phase k, star (v p.1 p.2) * w p.1 p.2 := by
  classical
  let e : I × Phase k ↪ Word C k :=
    ⟨fun p => state (a p.1) p.2, pair_injective a ha hk sep⟩
  let f : Word C k → ℂ := fun x => star (bank a v x) * bank a w x
  have h : ∀ x ∈ univ, x ∉ map e univ → f x = 0 := by
    intro x _ hx
    have hn : ¬∃ p : I × Phase k, state (a p.1) p.2 = x := by
      rintro ⟨p,hp⟩
      exact hx (mem_map.mpr ⟨p,mem_univ p,hp⟩)
    dsimp [f]
    rw [bank_zero a w hn,mul_zero]
  rw [← sum_subset (subset_univ (map e univ)) h, sum_map]
  apply sum_congr rfl
  intro p _
  change star (bank a v (state (a p.1) p.2)) * bank a w (state (a p.1) p.2) = _
  rw [joint_evaluate a ha hk sep,joint_evaluate a ha hk sep]
#print axioms distinct
#print axioms scatter_twice
#print axioms contact_twice
#print axioms act_twice
#print axioms act_state
#print axioms individual
#print axioms restrict_H
#print axioms stays
#print axioms evaluate
#print axioms away
#print axioms intertwine
#print axioms all_powers
#print axioms has_site
#print axioms same_phase
#print axioms recover_labels
#print axioms joint_evaluate
#print axioms joint_lift
#print axioms joint_powers
#print axioms pair_injective
#print axioms bank_zero
#print axioms joint_isometry

end PathLift
