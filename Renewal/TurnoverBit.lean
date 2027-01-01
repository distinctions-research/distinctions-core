module

public import RenewalWindow

@[expose] public section

/-!
# A bounded coherent witness, and what it cannot retain

The bare observable is the color comparison. A separately addressable
qubit requires a dressed transfer. This extension multiplies only the
transfer of the claimant whose bit changes. It is not an added time
schedule or a stream of new bits.
-/
namespace Receiver
open Vacancy

abbrev Memory := Int → Bool
def record (n k : Int) (i : Int) := decide (0 < i ∧ i < n ∧ label n k i = 1)

def attach (n k : Int) (m : Memory) : Memory := fun i => m i ^^ record n k i
def edit (n k l : Int) (m : Memory) : Memory :=
  fun i => m i ^^ (record n k i ^^ record n l i)

theorem undo (n k : Int) (m : Memory) : attach n k (attach n k m) = m := by
  funext i; simp [attach]

theorem dressing (n k l : Int) (m : Memory) :
    edit n k l (attach n k m) = attach n l m := by
  funext i
  simp only [attach,edit]
  cases m i <;> cases record n k i <;> cases record n l i <;> rfl

theorem physical (n k : Int) (hn : 4 ≤ n) :
    ∃ i, 0 < i ∧ i < n ∧ ∀ m j, j ≠ i → edit n k (k+1) m j = m j := by
  obtain ⟨i,u,v,h⟩ := local_change n k hn
  refine ⟨i,u,v,?_⟩
  intro m j e
  by_cases g : j=0
  · subst j; simp [record,edit]
  have f : label n k j = label n (k+1) j :=
    Classical.byContradiction (fun r => e (h j g r))
  simp [record,edit,f]

def follow (n k : Int) (m : Memory) : List Int → Memory
  | [] => m
  | l::ls => follow n l (edit n k l m) ls

theorem endpoints (n k : Int) (m : Memory) (ls : List Int) (z : Int) :
    follow n k m (ls ++ [z]) = edit n k z m := by
  induction ls generalizing k m with
  | nil => rfl
  | cons l ls ih =>
    rw [List.cons_append,follow,ih]
    funext i
    simp only [edit]
    cases m i <;> cases record n k i <;> cases record n l i <;> cases record n z i <;> rfl

theorem closed (n k : Int) (m : Memory) (ls : List Int) :
    follow n k m (ls ++ [k]) = m := by rw [endpoints];funext i;simp [edit]

theorem display {n j k : Int} (hn : 4 ≤ n) (p : 4 ∣ n) (a : band n j k) :
    record n k = fun i => decide (0 < i ∧ i < n ∧ j%2 = 1) := by
  funext i
  by_cases h : 0 < i ∧ i < n
  · simp only [record,readout hn p a h.1 h.2]
  · simp only [record];simp [← and_assoc,h]

theorem fresh {n k : Int} (hn : 4 ≤ n) (p : 4 ∣ n) (a : band n 0 k) :
    attach n k (fun _ => false) = fun _ => false := by
  funext i; simp [attach,display hn p a]


theorem witness {n j k l : Int} (hn : 4 ≤ n) (p : 4 ∣ n)
    (a : band n j k) (b : band n (j+1) l) (ls : List Int) (m : Memory)
    (i : Int) (u : 0 < i) (v : i < n) :
    follow n k m (ls ++ [l]) i = !m i := by
  rw [endpoints,edit,display hn p a,display hn p b]
  by_cases t : j%2=1
  · simp [u,v,t,show (j+1)%2≠1 by omega]
  · simp [u,v,t,show (j+1)%2=1 by omega]

/-- The same bit certifies any net contrast change, even off the packet.
No converse for repeated changes is asserted. -/
theorem no_false {n k l : Int} (ls : List Int) (m : Memory)
    (i : Int) (h : follow n k m (ls ++ [l]) i ≠ m i) :
    state n k i ≠ state n l i := by
  apply no_false_certificate
  intro e
  apply h
  simp [endpoints,edit,record,e]

end Receiver
