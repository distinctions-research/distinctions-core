module

public import VacancyOrbit
public import SharedTurn

@[expose] public section

/-!
# Two sweeps change every recipient, even without a preferred direction
-/
namespace Receiver
open Vacancy

def band (n j k : Int) : Prop :=
  ∃ s r, (s=2*j ∨ s= -(2*j)) ∧ Part n r ∧ k = (n-1)*s+r

def mark (i : Int) := i%4
def contrast (i w : Int) := (mark w - mark i)%4
def seen (i w : Int) := contrast i w / 2
def label (n k i : Int) := seen i (state n k i)

theorem residue {n : Int} (period : 4 ∣ n) (t : Int) : (t%n)%4 = t%4 := by
  obtain ⟨d,rfl⟩ := period
  have h := Int.mul_ediv_add_emod t (4*d)
  rw [Int.mul_assoc] at h
  omega

theorem readout {n j k i : Int} (hn : 4 ≤ n) (period : 4 ∣ n) (a : band n j k)
    (p : 0 < i) (q : i < n) : label n k i = j%2 := by
  obtain ⟨s,r,b,t,e⟩ := a
  unfold label seen contrast mark
  rw [at_coord (by omega) t e,simple ⟨by omega,q⟩,residue period]
  unfold height
  split <;> try omega

theorem simultaneous {n j k l : Int} (hn : 4 ≤ n) (period : 4 ∣ n)
    (a : band n j k) (b : band n (j+1) l) :
    ∀ i, 0 < i → i < n →
      label n k i ≠ label n l i ∧ state n k i ≠ state n l i := by
  intro i u v
  have e : label n k i ≠ label n l i := by
    rw [readout hn period a u v,readout hn period b u v]; omega
  exact ⟨e,fun h => e (by unfold label; rw [h])⟩

theorem local_change (n k : Int) (hn : 4 ≤ n) :
    ∃ i, 0 < i ∧ i < n ∧ ∀ j, j ≠ 0 → label n k j ≠ label n (k+1) j → j=i := by
  obtain ⟨i,hi,lo,_,_,h⟩ := changed n k (by omega)
  refine ⟨i,hi,lo,?_⟩
  intro j p q
  by_cases e : j=i
  · exact e
  · exact False.elim (q (by unfold label;rw [h j p e]))

open Mistake Mistake.Readings

/-- An operational interpretation in the earlier two-holder model.
The required marks are a resource, indexed by the ring modulo four. -/
def reports (i w : Int) : V := ⟨mark w,mark w,mark i,mark i⟩

theorem contact (i w : Int) :
    L (reports i w) ∧ (turn (reports i w)).a = mark i ∧
    dot (turn (reports i w)) (neg x) = mark w - mark i ∧
    turn (turn (turn (turn (reports i w)))) = reports i w := by
  have h : L (reports i w) := by simp only [L,reports]; omega
  refine ⟨h,?_,?_,restore_pair _ h⟩ <;> simp [reports,x,neg,dot,turn] <;> omega

theorem service {n j k i : Int} (hn : 4 ≤ n) (period : 4 ∣ n) (a : band n j k)
    (p : 0 < i) (q : i < n) :
    (dot (turn (reports i (state n k i))) (neg x) % 4)/2 = j%2 := by
  rw [(contact _ _).2.2.1]
  exact readout hn period a p q

/-- A decoder needs to remember only the bit at the last reading. -/
theorem no_false_certificate {n i k l : Int} (flip : label n k i ≠ label n l i) :
    state n k i ≠ state n l i := fun e => flip (by unfold label; rw [e])

end Receiver
