module

public import Distinctions.Flight.Radical
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# Removing simultaneous zeros from a four-leg comparison

The leg phases have been divided by 2π. Momentum closure after projection
means t₀ + t₁ = t₂ + t₃. The four tested sizes are listed in descending
order, so a zero of size j gives s³ t = n sʲ.
-/
noncomputable section
namespace Distinctions.Flight
open Finset

abbrev Legs := Fin 4 → ℝ
def Closed (t : Legs) := t 0 + t 1 = t 2 + t 3
def factor (x : ℝ) : ℂ := 1 - Complex.exp ((x:ℂ) * (2 * Real.pi * Complex.I))
def window (t : Legs) (b : ℝ) : ℂ := ∏ i, factor (b * t i)

theorem factor_zero (x : ℝ) : factor x = 0 ↔ ∃ n : ℤ, x = n := by
  rw [factor, sub_eq_zero, eq_comm, Complex.exp_eq_one_iff]
  have hn : (2 * (Real.pi:ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  simp only [mul_left_inj' hn, ← Complex.ofReal_intCast, Complex.ofReal_inj]

theorem window_zero (t : Legs) (b : ℝ) :
    window t b = 0 ↔ ∃ i, ∃ n : ℤ, b*t i = n := by
  simp [window, prod_eq_zero_iff, factor_zero]

def size (s : ℝ) (j : Fin 4) := s ^ (3-j.val)
def base : ℝ := Real.sqrt (Real.sqrt 2)

theorem base_pos : 0 < base := by unfold base; positivity

theorem base_four : base ^ 4 = 2 := by
  unfold base
  rw [show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]

private def signLeg (i : Fin 4) : ℤ := if i.val < 2 then 1 else -1

/-- A zero projection does not count against a removable ray window. -/
theorem avoid_integers {s : ℝ} (hs : s^4 = 2) (t : Legs) (hc : Closed t) :
    ∃ j, ∀ i, ∀ n : ℤ, n ≠ 0 → size s j * t i ≠ n := by
  by_contra! h
  choose i n nn hn using h
  have key (j : Fin 4) : s^3*t (i j) = (n j:ℝ)*s^j.val := by
    rw [← hn j, size, mul_right_comm, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hi : Function.Injective i := by
    intro j k he
    apply different_legs hs (nn j) (b:=n k)
    rw [← key, ← key, he]
  let e := Equiv.ofBijective i ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩)
  let a := fun j => signLeg (i j) * n j
  have hm : ∑ j, (a j:ℝ)*s^j.val = 0 := by
    calc
      _ = ∑ j, (signLeg (i j):ℝ)*(s^3*t (i j)) := by
        apply sum_congr rfl
        intro j _
        rw [key, ← mul_assoc]
        simp [a]
      _ = ∑ l, (signLeg l:ℝ)*(s^3*t l) :=
        e.sum_comp (fun l => (signLeg l:ℝ)*(s^3*t l))
      _ = 0 := by
        norm_num [Fin.sum_univ_four,signLeg,show (3 : Fin 4).val = 3 by rfl]
        unfold Closed at hc
        linear_combination s^3 * hc
  have hnz : signLeg (i 0) ≠ 0 := by unfold signLeg; split <;> norm_num
  exact mul_ne_zero hnz (nn 0) (powers_independent hs a hm 0)

theorem four_sizes {s : ℝ} (hs : s^4 = 2) (t : Legs) (hc : Closed t)
    (ht : ∀ i, t i ≠ 0) : ∃ j, window t (size s j) ≠ 0 := by
  obtain ⟨j,hj⟩ := avoid_integers hs t hc
  refine ⟨j,fun h => ?_⟩
  obtain ⟨i,n,hn⟩ := (window_zero _ _).mp h
  apply hj i n _ hn
  have h₀ : s ≠ 0 := by intro he; simp [he] at hs
  intro he
  exact (mul_ne_zero (pow_ne_zero _ h₀) (ht i)) (hn.trans (by simp [he]))

/-- Continuous-value convention for (1-exp(2πibt))/t at t=0. -/
def ray (b x : ℝ) : ℂ :=
  if x = 0 then -((b:ℂ)*(2*Real.pi*Complex.I)) else factor (b*x) / x

def transfer (t : Legs) (b : ℝ) : ℂ := ∏ i, ray b (t i)

theorem transfer_nonzero (t : Legs) (hc : Closed t) :
    ∃ j, transfer t (size base j) ≠ 0 := by
  obtain ⟨j,hj⟩ := avoid_integers base_four t hc
  have hb : size base j ≠ 0 := pow_ne_zero _ base_pos.ne'
  refine ⟨j, Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)⟩
  unfold ray
  split
  · exact neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hb)
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero))
  · rename_i hi
    refine div_ne_zero (fun h => ?_) (Complex.ofReal_ne_zero.mpr hi)
    obtain ⟨n,hn⟩ := (factor_zero _).mp h
    exact hj i n (fun he => mul_ne_zero hb hi (hn.trans (by simp [he]))) hn

def strength (t : Legs) := ∑ j, ‖window t (size base j)‖ ^ 2

theorem strength_pos (t : Legs) (hc : Closed t) (ht : ∀ i, t i ≠ 0) :
    0 < strength t := by
  obtain ⟨j,hj⟩ := four_sizes base_four t hc ht
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ _,pow_pos (norm_pos_iff.mpr hj) _⟩

theorem uniform_on_compact {K : Set Legs} (hk : IsCompact K) (hne : K.Nonempty)
    (hc : ∀ t ∈ K, Closed t) (ht : ∀ t ∈ K, ∀ i, t i ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ K, δ ≤ strength t := by
  have hh : Continuous strength := by
    unfold strength window factor
    fun_prop
  obtain ⟨t,h,hm⟩ := hk.exists_isMinOn hne hh.continuousOn
  exact ⟨strength t,strength_pos t (hc t h) (ht t h),fun _ hu => hm hu⟩

open scoped ComplexConjugate

def decode (w d : Fin 4 → ℂ) : ℂ :=
  (∑ i, conj (w i) * d i) / ((∑ i, ‖w i‖^2 : ℝ) : ℂ)

theorem decode_exact (w : Fin 4 → ℂ) (hw : ∃ j, w j ≠ 0) (f : ℂ) :
    decode w (fun j => w j * f) = f := by
  obtain ⟨j,hj⟩ := hw
  have h : 0 < ∑ i, ‖w i‖^2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ _,pow_pos (norm_pos_iff.mpr hj) _⟩
  rw [decode, div_eq_iff (Complex.ofReal_ne_zero.mpr h.ne'), mul_comm f,
    Complex.ofReal_sum, Finset.sum_mul]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← mul_assoc, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem recover (t : Legs) (hc : Closed t) (f : ℂ) :
    decode (fun j => transfer t (size base j)) (fun j => transfer t (size base j) * f) = f :=
  decode_exact _ (transfer_nonzero t hc) f

end Distinctions.Flight

