module

public import Distinctions.Observer.ReturnEchoPeriod

@[expose] public section

/-!
# The last usable copy

Job i arrives in round i+1 and stays live through i+r. After that
the number of waiting cuts is L. A copy during duty cannot be used
for clearing. Assigning it a wait equal to the horizon models this
case exactly at every cut that is actually observed.

The results concern spare slots. Physical service additionally requires
m ≥ min T r so each live answer already has a slot.
-/

namespace Distinctions.Observer.ReturnEcho
open Finset

def stream (T r m L : ℕ) : Calendar ℕ where
  jobs := range T
  due i := i+r
  echo i := i+r+L+1
  spare t := m - min t r

variable (T r m L : ℕ)

/-- A job counts exactly when its last read is in both the packet
block and the last L rounds before the cut. -/
theorem overlap {a t : ℕ} (ht : t ≤ T) :
    (stream T r m L).work a t t = min (t-r-(a-r)) L := by
  have eq : ((stream T r m L).jobs.filter fun i =>
      a ≤ (stream T r m L).due i ∧ (stream T r m L).due i < t ∧
        t < (stream T r m L).echo i) = Ico (max (a-r) (t-r-L)) (t-r) := by
    ext i
    simp only [stream,mem_filter,mem_range,mem_Ico]
    omega
  rw [Calendar.work, eq, Nat.card_Ico]
  omega

theorem service :
    (stream T r m L).Tests (fun t => pattern L (m-r) (t-r)) T := by
  intro a t hat ht
  rw [overlap T r m L ht]
  change min (t-r-(a-r)) L + pattern L (m-r) (a-r) ≤ m - min t r + pattern L (m-r) (t-r)
  have := interval (m-r) L (show a-r ≤ t-r by omega)
  omega

theorem full_blocks (q : ℕ) (endBy : r + L*q ≤ T) :
    q * (L-(m-r)) ≤ (stream T r m L).pressure (r + L*q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at endBy
    rw [Nat.succ_mul, Nat.mul_succ, ← Nat.add_assoc]
    specialize ih (by omega)
    by_cases h : L = 0
    · simp [h]
    have b := (stream T r m L).pressure_passes T (r + L*q) (r + L*q + L)
      (by omega) endBy
    rw [overlap T r m L endBy] at b
    have gap : min (r+L*q+L-r-(r+L*q-r)) L = L := by omega
    have cap : (stream T r m L).spare (r+L*q+L) = m-r := by
      change m - min (r + L*q + L) r = m-r
      omega
    rw [gap,cap] at b
    have := (stream T r m L).rising (Nat.le_add_right (r+L*q) L)
    omega

/-- An exact formula for every horizon, with no divisibility assumption. -/
theorem exact_cost : (stream T r m L).pressure T = pattern L (m-r) (T-r) := by
  apply le_antisymm
  · apply (stream T r m L).minimal _ (service T r m L)
    exact fun _ _ h => growing (m-r) L (Nat.sub_le_sub_right h r)
  by_cases h : L = 0
  · simp [pattern,h]
  by_cases short : T ≤ r
  · simp [pattern,Nat.sub_eq_zero_of_le short]
  have pos : 0 < L := by omega
  obtain ⟨q,k,hk,hN⟩ : ∃ q k, k < L ∧ T-r = L*q+k :=
    ⟨(T-r)/L,(T-r)%L,Nat.mod_lt _ pos,(Nat.div_add_mod _ _).symm⟩
  rw [hN, fragment (m-r) q k hk]
  have bound := full_blocks T r m L q (by omega)
  by_cases edge : T = r+L*q
  · have := (stream T r m L).rising (show r+L*q ≤ T by omega)
    omega
  have b := (stream T r m L).pressure_passes T (r+L*q) T (by omega) le_rfl
  rw [overlap T r m L le_rfl] at b
  have gap : min (T-r-(r+L*q-r)) L = k := by rw [hN]; omega
  have cap : (stream T r m L).spare T = m-r := by
    change m - min T r = m-r
    omega
  rw [gap,cap] at b
  have := (stream T r m L).rising (show r+L*q ≤ T by omega)
  omega

/-- D=0 denotes no return when the duty lasts at least one round. -/
def delayed (D : ℕ) := stream T r m (if D < r then T else D-r)

theorem early {D : ℕ} (hr : 0 < r) (hm : r ≤ m) (hD : D < r) :
    (delayed T r m D).pressure T = T-m := by
  rw [delayed,if_pos hD,exact_cost]
  by_cases hz : T = 0
  · simp [hz,pattern]
  have eq := fragment (L := T) (m-r) 0 (T-r) (by omega)
  simp only [Nat.mul_zero,Nat.zero_add,Nat.zero_mul] at eq
  rw [eq]
  omega

theorem on_time : (delayed T r m r).pressure T = 0 := by
  simp [delayed,exact_cost,pattern]

theorem late {D : ℕ} (hD : r < D) :
    (delayed T r m D).pressure T =
      ((T-r)/(D-r)) * (D-r-(m-r)) + ((T-r) % (D-r) - (m-r)) := by
  rw [delayed,if_neg (by omega),exact_cost,pattern,if_neg (by omega)]

/-- Cross-multiplied form of the limiting late-echo rate.
The entire finite-size correction stays below D periods of one bit. -/
theorem delayed_rate {D : ℕ} (hm : r ≤ m) (hD : r < D) :
    (delayed T r m D).pressure T * (D-r) ≤ T * (D-m) ∧
    T * (D-m) < (delayed T r m D).pressure T * (D-r) + D*(D-r) := by
  rw [delayed,if_neg (by omega),exact_cost]
  have h := rate (L := D-r) (m-r) (by omega) (T-r)
  rw [show D-r-(m-r) = D-m by omega] at h
  have up := Nat.mul_le_mul_right (D-m) (Nat.sub_le T r)
  have pad := Nat.mul_le_mul_right (D-m) (show T ≤ (T-r)+r by omega)
  rw [Nat.add_mul] at pad
  have small := Nat.mul_le_mul_left r (show D-m ≤ D-r by omega)
  have cap := Nat.add_mul (D-r) r (D-r)
  rw [show D-r+r = D by omega] at cap
  omega

end Distinctions.Observer.ReturnEcho
