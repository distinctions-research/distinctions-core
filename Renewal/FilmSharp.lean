module

public import FilmBudget

@[expose] public section

/-!
# The finite-size constant in the quadratic film bound

With N equally weighted observations per midpoint the multiplier on
the chi-square loss can be reduced to 1 - 1/N². For each N ≥ 2 an
exact example has one midpoint, two independent uniform endpoints
and an endpoint density proportional to 1, 3, ..., 2N-1. Thus the
limiting coefficient of three on squared contrast cannot be raised.
-/

namespace Film
open Seed Window

theorem ties_present {A : Type} (xs : List A) (a : A → Int) (x : A) :
    0 ≤ tied xs a x ∧ (x ∈ xs → 1 ≤ tied xs a x) := by
  induction xs with
  | nil => simp [tied,S]
  | cons b bs ih =>
    simp only [tied,sum_cons,List.mem_cons] at ih ⊢
    by_cases h : a x = a b
    · simp only [tie,h,ite_true] at ih ⊢
      omega
    · have k : x ≠ b := fun e => h (congrArg a e)
      simp only [tie,h,ite_false,k,false_or,Int.zero_add] at ih ⊢
      exact ih

theorem row_minimum_ties {N : Nat} (r : Row N) : (N : Int) ≤ Q r.data r.hits := by
  have h : S r.data (fun _ => 1) ≤ Q r.data r.hits := by
    apply sum_le
    intro x hx
    have k : 1 ≤ r.hits x := (ties_present r.data id x).2 hx
    exact Int.mul_self_le_mul_self (show (0:Int) ≤ 1 by decide) k
  rwa [sum_const,r.count,Int.mul_one] at h

theorem finite_size_bound {M N : Nat} (w : Window M N) :
    3 * sq w.contrast ≤ (scale M N - (M : Int)*N) * w.loss := by
  have h : S w.rows (fun _ => (N : Int)) ≤ w.collisions :=
    sum_le _ (fun r _ => row_minimum_ties r)
  rw [sum_const,w.count] at h
  have k := Int.mul_le_mul_of_nonneg_right h w.pooled_loss_nn
  have b := w.atomic_bound
  rw [Int.sub_mul]
  omega

def level (n i : Nat) := 2 * (i : Int) + 1 - n

theorem level_sums (n k : Nat) :
    S (List.range k) (level n) = (k : Int) * ((k : Int) - n) := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    have h : S (List.range (k+1)) (level n) =
        S (List.range k) (level n) + level n k := by
      simp [List.range_succ,S,append_ints]
    rw [h,ih]
    simp only [level,Int.natCast_succ,Int.mul_sub,Int.mul_add,Int.add_mul,
      Int.one_mul,Int.mul_one]
    omega

def ladder (n : Nat) : Row n where
  data := (List.range n).map (level n)
  count := by simp
  mean := 0
  centered := by
    have h := level_sums n n
    simp only [S,List.map_map,Function.comp_def,id_eq,Int.sub_self,Int.mul_zero] at h ⊢
    exact h

theorem level_cmp (n i j : Nat) :
    cmp (level n i) (level n j) = cmp i j := by
  simp (disch := omega) [cmp,level,show (2*(i:Int)+1-n < 2*(j:Int)+1-n) ↔ (i:Int)<j by omega,
      show (2*(j:Int)+1-n < 2*(i:Int)+1-n) ↔ (j:Int)<i by omega]

theorem range_rank (n i : Nat) :
    S (List.range n) (fun j => cmp i j) = if i < n then level n i else (n : Int) := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have h : S (List.range (n+1)) (fun j => cmp i j) =
        S (List.range n) (fun j => cmp i j) + cmp i n := by
      simp [List.range_succ,S,append_ints]
    rw [h,ih]
    unfold level cmp
    split <;> split <;> split <;> first | omega | split <;> omega

theorem range_ties (n i : Nat) :
    S (List.range n) (fun j => tie i j) = if i < n then 1 else 0 := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have h : S (List.range (n+1)) (fun j => tie i j) =
        S (List.range n) (fun j => tie i j) + tie i n := by
      simp [List.range_succ,S,append_ints]
    rw [h,ih]
    unfold tie
    split <;> split <;> split <;> omega

theorem ladder_values (n : Nat) {x : Int} (hx : x ∈ (ladder n).data) :
    (ladder n).rk x = x ∧ (ladder n).hits x = 1 ∧ 0 < x + n := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have b := List.mem_range.mp hi
  have e := range_rank n i
  have f := range_ties n i
  rw [ite_eq_left b] at e f
  have eq (j : Nat) : tie (level n i) (level n j) = tie i j := by
    unfold tie level
    split <;> split <;> omega
  simp only [ladder,Row.rk,Row.hits,rank,tied,S,List.map_map,Function.comp_def,
    id_eq,level_cmp,eq] at e f ⊢
  exact ⟨e,f,by unfold level; omega⟩

theorem agree_entries {A : Type} (xs : List A) (f g : A → Int)
    (h : ∀ x ∈ xs, f x = g x) : S xs f = S xs g := by
  apply Int.le_antisymm
  · apply sum_le
    intro x hx
    rw [h x hx]
    exact Int.le_refl _
  · apply sum_le
    intro x hx
    rw [h x hx]
    exact Int.le_refl _

def exampleWindow (n : Nat) : Window 1 n := ⟨[ladder n],rfl⟩

theorem example_contrast (n : Nat) :
    (exampleWindow n).contrast = (exampleWindow n).ranks := by
  simp only [exampleWindow,contrast,ranks,sum_cons,show ∀ f : Row n → Int, S [] f = 0 from
    fun _ => rfl,Int.add_zero]
  apply agree_entries
  intro x hx
  have k := (ladder_values n hx).1
  rw [k]
  have d : (ladder n).dev x = x := by simp [Row.dev,ladder]
  rw [d]
  rfl

theorem example_loss (n : Nat) :
    (exampleWindow n).loss = (exampleWindow n).ranks := by
  have r : (exampleWindow n).residual = 0 := by simp [exampleWindow,residual,S,ladder,sq]
  rw [loss,r,Int.sub_zero]
  simp only [exampleWindow,energy,ranks,sum_cons,show ∀ f : Row n → Int, S [] f = 0 from
    fun _ => rfl,Int.add_zero]
  apply agree_entries
  intro x hx
  rw [(ladder_values n hx).1]
  rfl

theorem example_ties (n : Nat) : (exampleWindow n).collisions = n := by
  simp only [exampleWindow,collisions,sum_cons,show ∀ f : Row n → Int, S [] f = 0 from
    fun _ => rfl,Int.add_zero]
  have h : Q (ladder n).data (ladder n).hits = S (ladder n).data (fun _ => 1) := by
    apply agree_entries
    intro x hx
    rw [(ladder_values n hx).2.1]
    rfl
  rw [h,sum_const,Row.count,Int.mul_one]

theorem example_moment (n : Nat) :
    3 * (exampleWindow n).ranks = scale 1 n - (1 : Int)*n := by
  have h := (exampleWindow n).pooled_moment
  rw [example_ties] at h
  omega

/-- Equality holds at every alphabet size. -/
theorem finite_size_exact (n : Nat) :
    3 * sq (exampleWindow n).contrast =
      (scale 1 n - (1 : Int)*n) * (exampleWindow n).loss := by
  rw [example_contrast,example_loss,← example_moment,sq,Int.mul_assoc]

theorem example_nonzero (n : Nat) (hn : 2 ≤ n) : 0 < (exampleWindow n).contrast := by
  have h := example_moment n
  have k := Int.mul_self_le_mul_self (show (0 : Int) ≤ 2 by decide)
    (show (2 : Int) ≤ n by omega)
  have j := Int.mul_le_mul_of_nonneg_left k (show 0 ≤ (n : Int) by omega)
  simp only [scale,Int.natCast_one,Int.one_mul] at h
  rw [example_contrast]
  omega

end Film
