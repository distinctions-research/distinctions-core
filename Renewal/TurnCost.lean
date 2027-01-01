module

public import TurnWait

@[expose] public section
namespace TurnWait
set_option maxRecDepth 1000
set_option maxHeartbeats 1000000

theorem maximum (m : Nat) (f : Nat → Int) :
    ∃ i, i ≤ m ∧ ∀ j, j ≤ m → f j ≤ f i := by
  induction m with
  | zero =>
    refine ⟨0,by omega,?_⟩
    intro j h
    rw [show j=0 by omega]
    omega
  | succ m ih =>
    obtain ⟨i,a,b⟩ := ih
    by_cases e : f (m+1) ≤ f i
    · refine ⟨i,by omega,?_⟩
      intro j h
      by_cases c : j=m+1
      · rwa [c]
      · exact b j (by omega)
    · refine ⟨m+1,by omega,?_⟩
      intro j h
      by_cases c : j=m+1
      · rw [c]; omega
      · have z := b j (by omega)
        omega

theorem comparison {m : Nat} (pos : 0 < m) (f g : Nat → Int)
    (ordered : ∀ d, d ≤ m → H m f d ≤ H m g d) :
    ∀ j, j ≤ m → f j ≤ g j := by
  obtain ⟨i,a,b⟩ := maximum m (fun j => f j - g j)
  have t := ordered i a
  have l := b (lower m i) (by unfold lower; split <;> omega)
  have r := b (upper m i) (by unfold upper; split <;> omega)
  intro j hj
  have v := b j hj
  unfold H at t
  omega

theorem unique {m : Nat} (pos : 0 < m) (f g : Nat → Int)
    (eq : ∀ d, d ≤ m → H m f d = H m g d) (j : Nat) (hj : j ≤ m) :
    f j = g j :=
  Int.le_antisymm (comparison pos f g (fun i h => by rw [eq i h]; omega) j hj)
    (comparison pos g f (fun i h => by rw [eq i h]; omega) j hj)

def denA (m : Nat) : Int := 4*(3^m+1)*m
def denB (m : Nat) : Int := 32*(3^m+1)*(3^m+1)*m

theorem normalization (m : Nat) (pos : 0 < m) : 0 < denA m ∧ 0 < denB m := by
  have a : 0 < (3:Int)^m := Int.pow_pos (by decide)
  have b : 0 < (3:Int)^m+1 := by omega
  exact ⟨Int.mul_pos (Int.mul_pos (by decide) b) (by omega),
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) b) b) (by omega)⟩

theorem initial (m : Nat) :
    A m 0 = 3*((3:Int)^m-1) ∧
    B m 0 = 39*((3:Int)^m-1)*(3^m+1)-24*m*3^m := by
  simp only [A,B,first,second,Int.natCast_zero,Nat.sub_zero,Int.pow_zero]
  constructor <;> renewal_poly

theorem thresholds :
    154472 * denA 4855 < 10^9 * A 4855 0 ∧
    10^9 * A 4856 0 < 154472 * denA 4856 ∧
    154472 * denB 7889 < 10^9 * B 7889 0 ∧
    10^9 * B 7890 0 < 154472 * denB 7890 ∧
    10^9 * B 4096 0 > 154472 * denB 4096 ∧
    10^9 * A 8192 0 < 154472 * denA 8192 ∧
    10^9 * B 8192 0 < 154472 * denB 8192 := by
  simp only [(initial _).1, (initial _).2, denA, denB]
  have c (n : Nat) : (3:Int)^n = ((3:Nat)^n : Nat) := by
    rw [Int.natCast_pow]; rfl
  simp only [c]
  decide +kernel

theorem intervals :
    91552 * denA 8192 < 10^9 * A 8192 0 ∧
    10^9 * A 8192 0 < 91553 * denA 8192 ∧
    148773 * denB 8192 < 10^9 * B 8192 0 ∧
    10^9 * B 8192 0 < 148774 * denB 8192 := by
  simp only [(initial _).1, (initial _).2, denA, denB]
  have c (n : Nat) : (3:Int)^n = ((3:Nat)^n : Nat) := by
    rw [Int.natCast_pow]; rfl
  simp only [c]
  decide +kernel

end TurnWait
