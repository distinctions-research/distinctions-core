module

public import ArrowEnergy

@[expose] public section

/-!
# Strict positivity on finite support with exterior hops retained
-/
namespace ArrowSector
open Seed
variable {N : Nat} {b : Int} {x : Wave}

def Below (N : Nat) (x : Wave) := ∀ j, N ≤ j → x j = 0

theorem total_add (f g : Wave) (n : Nat) :
    total (fun i => f i+g i) n = total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,total,ih]; omega

theorem lag_sum (f : Wave) (n : Nat) :
    total (lag f) (n+2) = total f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,lag,ih,total]

theorem flux_vanish (N : Nat) (b : Int) (l : Nat) (x : Wave) (cut : Below N x) :
    total (lag (flux N b l x)) N = total (flux N b l x) N := by
  have f (j : Nat) (h : N ≤ j+2) : flux N b l x j = 0 := by
    simp [flux,cut _ h,Seed.sq]
  match N with
  | 0 => rfl
  | 1 => simp [total,lag,f 0 (by omega)]
  | n+2 =>
    rw [lag_sum]
    conv => rhs; rw [total,total]
    rw [f n (by omega),f (n+1) (by omega)]
    omega

theorem form (N : Nat) (hb : 2 ≤ b) (l : Nat) (x : Wave) (cut : Below N x) :
    total (square N b l x) N ≤ total (density N b l x) N := by
  have t := total_le (n := N)
    (f := fun i => square N b l x i + lag (flux N b l x) i)
    (g := fun i => density N b l x i + flux N b l x i) (by
      intro i hi
      match i with
      | 0 => rw [lag,Int.add_zero]; exact start_energy N hb l x hi
      | 1 => rw [lag,Int.add_zero]; exact next_energy N hb l x hi
      | j+2 => rw [lag,interior_energy N b l x j hi]; omega)
  rw [total_add,total_add,flux_vanish N b l x cut] at t
  omega

theorem nonnegative_total {f : Wave} (nn : ∀ i, 0 ≤ f i) (n : Nat) :
    0 ≤ total f n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => rw [total]; exact Int.add_nonneg ih (nn _)

theorem zero_forces {f : Wave} (nn : ∀ i, 0 ≤ f i) (n : Nat)
    (z : total f n ≤ 0) : ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    rw [total] at z
    have a := nn n
    have b := nonnegative_total nn n
    intro i hi
    by_cases e : i=n
    · rw [e]; omega
    · exact ih (by omega) i (by omega)

theorem positive_weight (N : Nat) (hb : 2 ≤ b) (l j : Nat) :
    0 < mass b l j * degree b l j * delta N j :=
  Int.mul_pos (Int.mul_pos (mass_pos hb l j) (degree_pos hb l j))
    (Int.pow_pos (by decide))

theorem square_nn (N : Nat) (hb : 2 ≤ b) (l : Nat) (x : Wave) (j : Nat) :
    0 ≤ square N b l x j :=
  Int.mul_nonneg (Int.le_of_lt (positive_weight N hb l j)) (sq_nn _)

theorem acceleration_nonneg (N : Nat) (hb : 2 ≤ b) (l : Nat) (x : Wave) (cut : Below N x) :
    0 ≤ total (density N b l x) N :=
  Int.le_trans (nonnegative_total (square_nn N hb l x) N) (form N hb l x cut)

theorem zero_acceleration (N : Nat) (hb : 2 ≤ b) (l : Nat) (x : Wave) (cut : Below N x)
    (zero : total (density N b l x) N ≤ 0) : ∀ i, x i = 0 := by
  have zeros := zero_forces (square_nn N hb l x) N (Int.le_trans (form N hb l x cut) zero)
  have vanish : ∀ n i : Nat, N ≤ i+n → x i = 0 := by
    intro n
    induction n with
    | zero => exact cut
    | succ n ih =>
      intro i hi
      by_cases e : i<N
      · have a := zeros i e
        unfold square at a
        have u := (Int.mul_eq_zero.mp a).resolve_left (Int.ne_of_gt (positive_weight N hb l i))
        have z := RecordArrow.sq_zero _ u
        rw [ih (i+2) (by omega),Int.mul_zero] at z
        omega
      · exact cut _ (by omega)
  exact fun i => vanish N i (by omega)

/-- The quadratic form is twice the multiplicity-weighted pairing with
the double commutator. N bounds the amplitude support only. -/
theorem strictly_positive (N : Nat) (hb : 2 ≤ b) (l : Nat) (x : Wave)
    (cut : Below N x) (live : ∃ i, x i ≠ 0) :
    0 < total (density N b l x) N := by
  apply Int.lt_of_not_ge
  intro h
  obtain ⟨i,ne⟩ := live
  exact ne (zero_acceleration N hb l x cut h i)

theorem complex_positive (N : Nat) (hb : 2 ≤ b) (l : Nat) (x y : Wave)
    (cx : Below N x) (cy : Below N y) (live : ∃ i, x i ≠ 0 ∨ y i ≠ 0) :
    0 < total (density N b l x) N + total (density N b l y) N := by
  obtain ⟨i,h⟩ := live
  rcases h with a|a
  · exact Int.add_pos_of_pos_of_nonneg (strictly_positive N hb l x cx ⟨i,a⟩)
      (acceleration_nonneg N hb l y cy)
  · exact Int.add_pos_of_nonneg_of_pos (acceleration_nonneg N hb l x cx)
      (strictly_positive N hb l y cy ⟨i,a⟩)

end ArrowSector
