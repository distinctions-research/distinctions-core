module

public import Std

@[expose] public section
/- Finite orbit core of the inspection theorem. A binary status read along
   the orbit of the step is complemented after L steps. The matrix reduction
   giving the orbits and their multiplicities is a separate written proof. -/
namespace Clock
def Period (s : Nat → Bool) (r : Nat) : Prop := ∀ i, s (i+r) = s i
def Flip (s : Nat → Bool) (L : Nat) : Prop := ∀ i, s (i+L) = !(s i)

theorem double (s : Nat → Bool) (L : Nat) (h : Flip s L) :
    Period s (2*L) := by
  intro i
  rw [show i + 2*L = i+L+L by omega, h (i+L), h i]
  simp

theorem multiples (s : Nat → Bool) (r : Nat) (h : Period s r) (n : Nat) :
    Period s (r*n) := by
  induction n with
  | zero => intro i; simp
  | succ n ih =>
    intro i
    rw [Nat.mul_succ, ←Nat.add_assoc,h (i+r*n),ih i]

theorem minimal_dvd (s : Nat → Bool) (r t : Nat) (hr : 0<r) (pr : Period s r)
    (pt : Period s t) (minimal : ∀ j, 0<j → Period s j → r ≤ j) : r ∣ t := by
  have p : Period s (t%r) := by
    intro i
    rw [← multiples s r pr (t/r) (i+t%r), Nat.add_assoc, Nat.mod_add_div, pt i]
  have le := Nat.mod_lt t hr
  have h : t%r = 0 := by
    apply Classical.byContradiction
    intro hn
    have := minimal (t%r) (by omega) p
    omega
  exact Nat.dvd_of_mod_eq_zero h

theorem stripOdd (k r n : Nat) (odd : n%2=1)
    (h : 2^k ∣ r*n) : 2^k ∣ r := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm] at h
    have hm := Nat.dvd_trans (Nat.dvd_mul_right 2 (2^k)) h
    have hmod := Nat.mod_eq_zero_of_dvd hm
    rw [Nat.mul_mod,odd,Nat.mul_one,Nat.mod_mod] at hmod
    obtain ⟨s,hs⟩ := Nat.dvd_of_mod_eq_zero hmod
    rw [hs,Nat.mul_assoc] at h
    have small := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) h
    rw [Nat.pow_succ,Nat.mul_comm,hs]
    exact Nat.mul_dvd_mul_left 2 (ih s small)

theorem clock_size (s : Nat → Bool) (r L k : Nat)
    (hr : 0<r) (pr : Period s r)
    (minimal : ∀ j, 0<j → Period s j → r ≤ j)
    (flip : Flip s L) (pow : 2^k ∣ L) : 2^(k+1) ∣ r := by
  obtain ⟨n,hn⟩ := minimal_dvd s r (2*L) hr pr (double s L flip) minimal
  have odd : n%2=1 := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨m,hm⟩ := Nat.dvd_of_mod_eq_zero h
      rw [hm,Nat.mul_left_comm] at hn
      have hL := Nat.mul_left_cancel (by decide : 0<2) hn
      have hh := flip 0
      rw [hL,multiples s r pr m 0] at hh
      cases he : s 0 <;> simp [he] at hh
    · exact h
  apply stripOdd (k+1) r n odd
  rw [←hn,Nat.pow_succ,Nat.mul_comm]
  exact Nat.mul_dvd_mul_left 2 pow

theorem total_dimension (k : Nat) (blocks : List (Nat × Nat))
    (h : ∀ p ∈ blocks, 2^(k+1) ∣ p.1) :
    2^(k+1) ∣ (blocks.map (fun p => p.1*p.2)).sum := by
  induction blocks with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]
    apply Nat.dvd_add
    · exact Nat.dvd_trans (h p (by simp)) (Nat.dvd_mul_right p.1 p.2)
    · exact ih (fun a ha => h a (by simp [ha]))
end Clock
