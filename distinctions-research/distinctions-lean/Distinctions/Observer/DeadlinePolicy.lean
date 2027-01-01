module

public import Distinctions.Observer.DeadlineLocal

@[expose] public section

/-!
# A distributed policy for asymmetric budgets

With positive slack on both sides, compare the two flags by opposite
predictions. Exactly one prediction is false. Both stations know which
one once the packet arrives. When one side runs out of slack the other
side suppresses its own flag and pays for both jobs. The policy can
start with unequal public credits and never needs a receipt for an error.
-/

namespace Distinctions.Observer.Deadline
open Scheduled

def choose (d side : Bool) (x y : ℕ) : Mode :=
  if d then
    if x = 0 then .protect else if y = 0 then .spend else .compare side
  else .compare side

def bill (d side : Bool) (x y : ℕ) (q r : Bool) :=
  debit d (choose d side x y) q r

/-- Compare charges just one of the stations, irrespective of what
faults generated the two flags. -/
theorem opposite (q r : Bool) :
    debit true (.compare false) q r + debit true (.compare true) r q = 1 := by
  cases q <;> cases r <;> decide

theorem fund (d : Bool) (n x y : ℕ) (q r : Bool)
    (h : 2*((if d then 1 else 0) + n) ≤ potential x y) :
    let i := bill d false x y q r
    let j := bill d true y x r q
    i ≤ x ∧ j ≤ y ∧ 2*n ≤ potential (x-i) (y-j) := by
  unfold potential at *
  cases d
  · simp [bill,debit] at *
    omega
  · simp only [if_true] at h
    have hp := opposite q r
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by omega
      simp [bill,choose,hx,hy,debit] at *
      omega
    by_cases hy : y = 0
    · simp [bill,choose,hx,hy,debit] at *
      omega
    simp only [bill,choose,hx,hy,if_true,if_false]
    omega

theorem protects (d s : Bool) (x y : ℕ) (h : 2*(if d then 1 else 0) ≤ potential x y)
    (hp : choose d s x y = .protect) : choose d (!s) y x = .spend := by
  cases d
  · simp [choose] at hp
  · simp [choose] at hp
    have hx : x = 0 := by
      by_contra hx
      simp [hx] at hp
      split at hp <;> contradiction
    have hy : y ≠ 0 := by simp only [if_true,potential] at h; omega
    simp [choose,hx,hy]

/-- Each station runs its own copy of the credit counter. The second
counter is updated from the peer's flag and the local flag in reverse
order. No private belief is ever sent. -/
def plan (s : Bool) : (ds : List Bool) → ℕ → ℕ → Belief → Strategy ds
  | [], _, _, _ => .stop
  | d :: ds, x, y, z =>
    .step (rule (choose d s x y) z) fun p =>
      plan s ds (x - bill d s x y p.start.flag p.peer)
        (y - bill d (!s) y x p.peer p.start.flag)
        (catchUp d (choose d s x y) z p)

private theorem paid (d s : Bool) (x y : ℕ) (a b : Bool) (z w : Belief) (u v : PairJob)
    (hp : 2*(if d then 1 else 0) ≤ potential x y)
    (hz : ready a z) :
    let c := rule (choose d s x y) z
    let e := rule (choose d (!s) y x) w
    let l := side d c e a b u v
    let z' := catchUp d (choose d s x y) z l.packet
    ready (moved a l.packet) z' ∧ l.errors + reserve z' ≤
      reserve z + bill d s x y (firstFlag c a u) (firstFlag e b v) := by
  apply service _ _ _ _ _ _ _ hz
  · intro h
    rw [protects d s x y hp h]
    exact quiet_flag true w b v.1 (Or.inl rfl)
  · intro hd
    simp [choose,hd]

theorem attaining (ds : List Bool) (x y : ℕ) (a b : Bool) (z w : Belief) (i j : ℕ)
    (h : 2 * gaps ds ≤ potential x y) (hz : ready a z) (hw : ready b w)
    (hi : x + reserve z ≤ i) (hj : y + reserve w ≤ j) :
    Safe (plan false ds x y z) (plan true ds y x w) a b i j := by
  induction ds generalizing x y a b z w i j with
  | nil => simp [plan,Safe]
  | cons d ds ih =>
    rw [gaps] at h
    have hp : 2*(if d then 1 else 0) ≤ potential x y := by omega
    have hq : 2*(if d then 1 else 0) ≤ potential y x := by unfold potential at *; omega
    rw [plan,plan,Safe]
    intro u v
    let c := rule (choose d false x y) z
    let e := rule (choose d true y x) w
    let l := side d c e a b u v
    let r := side d e c b a v u
    let z' := catchUp d (choose d false x y) z l.packet
    let w' := catchUp d (choose d true y x) w r.packet
    let f := firstFlag c a u
    let g := firstFlag e b v
    let I := bill d false x y f g
    let J := bill d true y x g f
    obtain ⟨hl,hk⟩ : ready (moved a l.packet) z' ∧ l.errors + reserve z' ≤ reserve z + I :=
      paid d false x y a b z w u v hp hz
    obtain ⟨hr,ht⟩ : ready (moved b r.packet) w' ∧ r.errors + reserve w' ≤ reserve w + J :=
      paid d true y x b a w z v u hq hw
    obtain ⟨hu,hv,hd⟩ : I ≤ x ∧ J ≤ y ∧ 2*gaps ds ≤ potential (x-I) (y-J) :=
      fund d (gaps ds) x y f g h
    change l.errors ≤ i ∧ r.errors ≤ j ∧
      Safe (plan false ds (x-I) (y-J) z') (plan true ds (y-J) (x-I) w')
        (moved a l.packet) (moved b r.packet) (i-l.errors) (j-r.errors)
    exact ⟨by omega,by omega,ih _ _ _ _ _ _ _ _ hd hl hr (by omega) (by omega)⟩

end Distinctions.Observer.Deadline
