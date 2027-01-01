module

public import Std

@[expose] public section

/-!
# A physical matching in the single-vacancy order sector

Each mobile slot i = 1,...,n−1 identifies a claimant. Slot 0 is a
convenient label for the unclaimed receiver. Outside [0,n) the table
has value −1. The coordinate s may be negative.
-/
namespace Vacancy

abbrev Slot (n i : Int) := 0 ≤ i ∧ i < n
abbrev Part (n r : Int) := 0 ≤ r ∧ r < n-1
abbrev Board := Int → Int

def height (n r i : Int) :=
  if i = 0 then n-r else if n-r ≤ i then i+1 else i

def board (n s r : Int) : Board := fun i =>
  if 0 ≤ i ∧ i < n then (s + height n r i) % n else -1

def state (n k : Int) := board n (k/(n-1)) (k%(n-1))

def matching (n : Int) (f : Board) :=
  (∀ i, Slot n i → Slot n (f i)) ∧
  (∀ i j, Slot n i → Slot n j → f i = f j → i = j) ∧
  (∀ a, Slot n a → ∃ i, Slot n i ∧ f i = a)

theorem part (n k : Int) (hn : 3 ≤ n) : Part n (k%(n-1)) :=
  ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

theorem small {n a b : Int} (eq : a%n = b%n) (lo : -n < a-b) (hi : a-b < n) :
    a=b := by
  by_cases h : a ≥ b
  · have v := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq
    rw [Int.emod_eq_of_lt (by omega) hi] at v
    omega
  · have v := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq.symm
    rw [Int.emod_eq_of_lt (by omega) (show b-a<n by omega)] at v
    omega

theorem translate {n a b : Int} (h : a%n=b%n) (k : Int) : (a+k)%n=(b+k)%n := by
  rw [Int.add_emod a,Int.add_emod b,h]

theorem simple {n r s i : Int} (hi : Slot n i) :
    board n s r i = (s+height n r i)%n := ite_eq_left hi

theorem vacant {n : Int} (hn : 3 ≤ n) (s r : Int) :
    board n s r 0 = (s-r)%n := by
  rw [simple (by unfold Slot;omega)]
  simp only [height,ite_true]
  rw [show s+(n-r)=(s-r)+n*1 by omega,Int.add_mul_emod_self_left]

theorem first {n r : Int} (hr : Part n r) (s : Int) :
    board n s r 1 = (s+1)%n := by
  rw [simple (by unfold Slot;omega)]
  simp only [height,ite_eq_right (show (1:Int) ≠ 0 by decide),ite_eq_right (show ¬ n-r ≤ 1 by omega)]

theorem bounds {n r i : Int} (hr : Part n r) (hi : Slot n i) :
    1 ≤ height n r i ∧ height n r i ≤ n := by
  unfold height; split <;> try split
  all_goals omega

theorem unique_height {n r i j : Int} (_hr : Part n r) (hi : Slot n i) (hj : Slot n j)
    (e : height n r i = height n r j) : i=j := by
  unfold height at e
  repeat' first | omega | split at e


theorem full {n r : Int} (hn : 3 ≤ n) (hr : Part n r) (s : Int) :
    matching n (board n s r) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [simple hi]
    exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  · intro i j hi hj e
    rw [simple hi,simple hj] at e
    have a := bounds hr hi
    have b := bounds hr hj
    have k := small e (by omega) (by omega)
    exact unique_height hr hi hj (by omega)
  · intro a ha
    let x := (a-s-1)%n + 1
    have l := Int.emod_nonneg (a-s-1) (show n ≠ 0 by omega)
    have u := Int.emod_lt_of_pos (a-s-1) (show 0<n by omega)
    have t : ∃ i, Slot n i ∧ height n r i=x := by
      by_cases e : x=n-r
      · exact ⟨0,⟨by omega,by omega⟩,by simp [height,e]⟩
      by_cases e' : x<n-r
      · exact ⟨x,⟨by omega,by omega⟩,by unfold height; repeat' first | omega | split⟩
      · exact ⟨x-1,⟨by omega,by omega⟩,by unfold height; repeat' first | omega | split⟩
    obtain ⟨i,hi,h⟩ := t
    refine ⟨i,hi,?_⟩
    rw [simple hi,h,show s+x=(a-s-1)%n+(1+s) by unfold x; omega,
      Int.emod_add_emod,show a-s-1+(1+s)=a by omega,Int.emod_eq_of_lt ha.1 ha.2]

theorem is_matching (n k : Int) (hn : 3 ≤ n) :
    matching n (state n k) := full hn (part n k hn) _

theorem hole (n k : Int) (hn : 3 ≤ n) : state n k 0 = (-k)%n := by
  rw [state,vacant hn]
  have e := Int.mul_ediv_add_emod k (n-1)
  rw [Int.sub_mul,Int.one_mul] at e
  rw [show k/(n-1) - k%(n-1) = -k + n*(k/(n-1)) by omega,Int.add_mul_emod_self_left]

theorem recover {n r q s t : Int} (hn : 3 ≤ n) (hr : Part n r) (hq : Part n q) :
    board n s r = board n t q ↔ s%n=t%n ∧ r=q := by
  constructor
  · intro h
    have a := congrFun h 1
    rw [first hr,first hq] at a
    have c : s%n=t%n := by simpa [Int.add_assoc] using translate a (-1)
    have b := congrFun h 0
    rw [vacant hn,vacant hn] at b
    have f := translate c (-r)
    rw [Int.add_neg_eq_sub,Int.add_neg_eq_sub] at f
    have e := small (f.symm.trans b) (by omega) (by omega)
    exact ⟨c,by omega⟩
  · rintro ⟨h,rfl⟩
    funext i
    unfold board
    split
    · exact translate h _
    · rfl

end Vacancy
