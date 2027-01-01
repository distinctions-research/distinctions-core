module

public import Distinctions.Observer.WitnessGasPatch
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# A single recurring comparison joins the two parity classes

The operational check sees the actual private return and current issuance.
A test on marks alone specifies when a particular opposing assignment
can survive a sequence of comparisons. Its failure excludes that assignment
for every possible preparation.
-/
namespace Distinctions.Observer.WitnessGas.Echo.Line

local infixl:65 " ⊞ " => plus

def Link (d : World) (v : History) (x : Int) (t : Nat) : Prop :=
  issued d v t x ⊞ issued d v t (x+1) = d t x ⊞ d t (x+1) ∨
  (v t x).1.2 ⊞ (v t (x+1)).1.2 = d t x ⊞ d t (x+1)

def Linked (d : World) (v : History) (x : Int) (n : Nat) : Prop :=
  ∀ t, 4 ≤ t → t ≤ 2*n → Link d v x t

def missing (d w : World) (x : Int) (t : Nat) := w t x ⊞ d t x
def earlier (d w : World) (x : Int) (t : Nat) := w (t-2) x ⊞ d t x

def Compatible (d w : World) (x : Int) (n : Nat) : Prop :=
  ∀ t, 4 ≤ t → t ≤ 2*n →
    missing d w x t = missing d w (x+1) t ∨ earlier d w x t = earlier d w (x+1) t

def Distinguishes (d : World) (a x : Int) (n : Nat) : Prop :=
  ¬ Compatible d (plan d a false true) x n ∧ ¬ Compatible d (plan d a true false) x n

theorem exchange {a b c d : K} (h : a ⊞ b = c ⊞ d) :
    a ⊞ c = b ⊞ d := by
  rw [← same, medial, h, same]

variable {d : World} {v : History} {n : Nat} {x a b : Int}

theorem returned (run : Runs d v) (t : Nat) (ht : 2 ≤ t) (y : Int) :
    (v t y).1.2 = issued d v (t-2) y := by
  obtain ⟨k,rfl⟩ : ∃ k, t = k+2 := ⟨t-2,by omega⟩
  rw [run (k+1)]
  change (v (k+1) (y-1)).2.1 = issued d v k y
  rw [right d v run, Int.sub_add_cancel]

theorem transfer {p q : Bool} (run : Runs d v) (h : Reads d (issued d v) a b n p q)
    (lo : a ≤ x) (hi : x+1 ≤ b) (link : Linked d v x n) :
    Compatible d (plan d a p q) x n := by
  intro t l r
  rcases link t l r with u|u
  · left
    rw [h t (by omega) r x lo (by omega), h t (by omega) r (x+1) (by omega) hi] at u
    exact exchange u
  · right
    rw [returned run t (by omega) x, returned run t (by omega) (x+1),
      h (t-2) (by omega) (by omega) x lo (by omega),
      h (t-2) (by omega) (by omega) (x+1) (by omega) hi] at u
    exact exchange u

theorem one_choice (hn : 2 ≤ n) (h : Regular d a b n) (run : Runs d v)
    (passes : Tested d v a b n) (lo : a ≤ x) (hi : x+1 ≤ b)
    (link : Linked d v x n) (info : Distinguishes d a x n) :
    ∃ p, Started d v a b (answer d p) := by
  obtain ⟨p,q,s⟩ := two_choices hn (by omega) h run passes
  have e := transfer run s lo hi link
  have pq : p = q := by
    cases p <;> cases q
    · rfl
    · exact (info.1 e).elim
    · exact (info.2 e).elim
    · rfl
  subst q
  have u : plan d a p p = answer d p := by
    funext t y
    simp [plan, shade]
  exact ⟨p, u ▸ recover hn run passes s⟩

/-- With actual independent, uniform residuals there are seven accepted
pairs out of sixteen at a link. No such law is postulated on arbitrary marks. -/
def legal : Finset (K × K) := Finset.univ.filter fun p => p.1 = z ∨ p.2 = z

theorem seven : legal.card = 7 := by decide

theorem link_count (m : Nat) :
    Fintype.card (Fin m → ↥legal) = 7^m ∧ Fintype.card (Fin m → K × K) = 16^m := by
  simp [Fintype.card_fun, Fintype.card_coe, seven, K, Fintype.card_prod]

end Distinctions.Observer.WitnessGas.Echo.Line
