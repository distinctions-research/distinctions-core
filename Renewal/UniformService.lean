module

public import VacancyOrbit
public import R67Use

@[expose] public section

/-!
Uniform service on a moving matching. The operator acts on the vector
of ones before normalization. A repeated physical port contributes twice.
The sum below ranges over exactly the N slots, including the dummy slot.
-/
namespace UniformService
open Vacancy

def total (f : Int → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n + f n

theorem congr_total {n : Nat} {f g : Int → Int}
    (h : ∀ i, Slot n i → f i = g i) : total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun i hi => h i ⟨hi.1, by have := hi.2; omega⟩),
        h n ⟨by omega, by omega⟩]

def unitAt (a x i : Int) := if a = i then x else 0

theorem collect (a x : Int) (n : Nat) :
    total (unitAt a x) n = if Slot n a then x else 0 := by
  induction n with
  | zero => simp [total, Slot]; omega
  | succ n ih =>
    rw [total, ih]
    unfold Slot unitAt
    split <;> split <;> split <;> omega

/-- Incoming mobile weight at white site j for constant amplitude x. -/
def incoming (f : Board) (j x i : Int) :=
  if i ≠ 0 ∧ f i = j then x else 0

theorem white {n : Nat} {f : Board} (hf : matching n f)
    (x j : Int) (hj : Slot n j) :
    total (incoming f j x) n = if f 0 = j then 0 else x := by
  obtain ⟨a,ha,h⟩ := hf.2.2 j hj
  have u : ∀ i, Slot n i → (f i = j ↔ a=i) := by
    intro i hi
    exact ⟨fun e => hf.2.1 a i ha hi (h.trans e.symm), fun e => e ▸ h⟩
  have z : Slot n 0 := ⟨by omega,by have := ha.1; have := ha.2;omega⟩
  simp only [u 0 z]
  have eq : total (incoming f j x) n = total (unitAt a (if a=0 then 0 else x)) n := by
    apply congr_total
    intro i hi
    unfold incoming unitAt
    simp only [u i hi]
    by_cases e : a=i
    · subst i; by_cases g : a=0 <;> simp [g]
    · simp [e]
  rw [eq, collect, ite_eq_left ha]

def outGap (x i : Int) := 3*x - (2*x + if i=0 then 0 else x)
def inGap (n : Nat) (f : Board) (x j : Int) :=
  3*x - (2*x + total (incoming f j x) n)

theorem squared {n : Nat} {f : Board} (hn : 0 < n) (hf : matching n f) (x y : Int) :
    total (fun i => outGap y i * outGap y i) n +
    total (fun j => inGap n f x j * inGap n f x j) n = x*x+y*y := by
  have z : Slot n 0 := ⟨by omega,by omega⟩
  have a : total (fun i => outGap y i * outGap y i) n = total (unitAt 0 (y*y)) n := by
    apply congr_total
    intro i _
    by_cases e : i=0
    · simp [unitAt, outGap, e, show 3*y-2*y=y by omega]
    · simp [unitAt, outGap,e,Ne.symm e,show 3*y-(2*y+y)=0 by omega]
  have b : total (fun j => inGap n f x j * inGap n f x j) n =
      total (unitAt (f 0) (x*x)) n := by
    apply congr_total
    intro j hj
    unfold inGap unitAt
    rw [white hf x j hj]
    split
    · rw [show 3*x-(2*x+0)=x by omega]
    · rw [show 3*x-(2*x+x)=0 by omega,Int.zero_mul]
  rw [a,b, collect,collect,ite_eq_left z,ite_eq_left (hf.1 0 z), Int.add_comm]

theorem at_every_table {n : Nat} (hn : 3 ≤ n) (k x y : Int) :
    total (fun i => outGap y i * outGap y i) n +
    total (fun j => inGap n (state n k) x j * inGap n (state n k) x j) n = x*x+y*y :=
  squared (by omega) (is_matching _ _ (by omega)) x y

theorem all_reassigned {n k s r : Int} (hn : 3 ≤ n) (p : Part n r)
    (eq : k = (n-1)*s+r) (range : -n+1 < s ∧ s < n-1)
    (large : s < -1 ∨ 0 < s) (i : Int) (hi : 0 < i) (lt : i<n) :
    state n k i ≠ state n 0 i := by
  have a : Slot n i := ⟨by omega,lt⟩
  rw [start n i hn a, at_coord hn p eq, simple a]
  intro h
  have e : (s+height n r i)%n=i%n := h.trans (Int.emod_eq_of_lt a.1 lt).symm
  unfold height at e
  rw [ite_eq_right (by omega : i≠0)] at e
  split at e <;> have := small e (by omega) (by omega) <;> omega

end UniformService
