module

public import TurnoverBit

@[expose] public section

/-!
# A two-site certificate of complete turnover

The endpoints in claimant order are two cells apart on the permanent
cycle. Their agreement certifies every claimant, at every reachable
matching. No propagation or timing premise enters the implication.
-/
namespace Receiver
open Vacancy

def agreeAt (n k : Int) := label n k 1 = label n k (n-1)

theorem extremes {n k i : Int} (hn : 3 ≤ n) (p4 : 4 ∣ n) (hi : 0 < i) (lo : i < n) :
    label n k i = label n k 1 ∨ label n k i = label n k (n-1) := by
  have t := part n k hn
  let s := k/(n-1)
  let r := k%(n-1)
  have u : 0 ≤ r ∧ r < n-1 := t
  have row (j : Int) (p : 0 < j) (q : j < n) :
      label n k j = ((s + if n-r ≤ j then 1 else 0)%4)/2 := by
    unfold label state
    rw [simple ⟨by omega,q⟩]
    unfold seen contrast mark
    rw [residue p4]
    change ((s + height n r j)%4 - j%4)%4/2 = _
    unfold height
    rw [ite_eq_right (show j≠0 by omega)]
    split <;> omega
  rw [row i hi lo,row 1 (by omega) (by omega),row (n-1) (by omega) (by omega)]
  split
  · right
    rw [ite_eq_left (show n-r≤n-1 by omega)]
  · left
    rw [ite_eq_right (show ¬n-r≤1 by omega)]


variable {n k l : Int}

theorem unanimous (hn : 3 ≤ n) (p : 4 ∣ n) : agreeAt n k ↔
    ∀ i, 0 < i → i < n → label n k i = label n k 1 := by
  constructor
  · intro e i u v
    exact (extremes hn p u v).elim id (fun a => a.trans e.symm)
  · intro a
    exact (a (n-1) (by omega) (by omega)).symm

def completed (n k l : Int) :=
  agreeAt n k ∧ agreeAt n l ∧ label n k 1 ≠ label n l 1

theorem sound (hn : 3 ≤ n) (p : 4 ∣ n) (h : completed n k l) :
    ∀ i, 0 < i → i < n → state n k i ≠ state n l i := by
  intro i u v
  apply no_false_certificate
  rw [(unanimous hn p).mp h.1 i u v,(unanimous hn p).mp h.2.1 i u v]
  exact h.2.2

theorem visited (hn : 4 ≤ n) (p : 4 ∣ n) {j : Int}
    (a : band n j k) (b : band n (j+1) l) : completed n k l := by
  unfold completed agreeAt
  rw [readout hn p a (by decide) (by omega),readout hn p a (by omega) (by omega),
    readout hn p b (by decide) (by omega),readout hn p b (by omega) (by omega)]
  omega

/-- Each of the two inputs to the test is individually insufficient.
The witnesses agree on one endpoint but differ in global unanimity. -/
theorem both_needed :
    ∃ n k l t, 4 ∣ n ∧ 8 ≤ n ∧ agreeAt n k ∧ ¬ agreeAt n l ∧ agreeAt n t ∧
    label n k 1 = label n l 1 ∧ label n l (n-1) = label n t (n-1) := by
  refine ⟨8,7,8,14,by decide,by decide,?_,?_,?_,rfl,rfl⟩
  · rfl
  · unfold agreeAt;decide
  · rfl

end Receiver
