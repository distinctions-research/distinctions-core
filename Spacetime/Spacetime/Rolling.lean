module

public import Std

@[expose] public section

/-! A memoryless operation on two locally ordered rows of carriers.
For a visit with current active roles (r,c,f) and reserve roles (b,d,e)
  1. swap (center,forward), then (rear,center) on the active row;
  2. exchange active and reserve at rear and center;
  3. include forward in the exchange only if it is terminal.
The induction parameter k counts remaining visits in the proof. -/
namespace Rolling
variable {α : Type}
abbrev Rows (α : Type) := List α × List α

/-- The residual singleton represents the terminal exchange of the last visit. -/
def half : Nat → List α → List α → Rows α
  | 0, [a], [b] => ([b],[a])
  | k+1, r::c::f::xs, b::d::e::ys =>
    let rest := half k (c::xs) (e::ys)
    (b::d::rest.1, f::r::rest.2)
  | _, a, b => (a,b)

def dest (k i : Nat) :=
  if i = 0 then min 1 (2*k) else
  if i%2 = 0 then i-2 else min (i+2) (2*k)

theorem half_formula (k : Nat) (as bs : List α)
    (hx : as.length = 2*k+1) (hb : bs.length = 2*k+1) :
    (half k as bs).1 = bs ∧ (half k as bs).2.length = 2*k+1 ∧
    ∀ i, i < 2*k+1 → (half k as bs).2[dest k i]? = as[i]? := by
  induction k generalizing as bs with
  | zero =>
    match as,bs with
    | [a],[b] =>
      refine ⟨rfl,rfl,?_⟩
      intro i hi
      have : i = 0 := by omega
      subst i
      rfl
    | [],_ | _::_::_,_ | _,[] | _,_::_::_ => simp at hx hb
  | succ k ih =>
    match as, bs with
    | r::c::f::xs,b::d::e::ys =>
      simp only [List.length_cons] at hx hb
      obtain ⟨h₁,h₂,h₃⟩ := ih (c::xs) (e::ys)
        (by simp; omega) (by simp; omega)
      simp only [half,h₁, List.length_cons,h₂,true_and]
      refine ⟨by omega,?_⟩
      intro i hi
      match i with
      | 0 =>
        rw [show dest (k+1) 0 = 1 by unfold dest; split <;> omega]
        rfl
      | 1 =>
        rw [show dest (k+1) 1 = dest k 0 + 2 by simp [dest]; omega]
        exact h₃ 0 (by omega)
      | 2 =>
        rw [show dest (k+1) 2 = 0 by simp [dest]]
        rfl
      | j+3 =>
        rw [show dest (k+1) (j+3) = dest k (j+1)+2 by
          unfold dest
          repeat' first | omega | split]
        exact h₃ (j+1) (by omega)
    | [],_ | [_],_ | [_,_],_ | _,[] | _,[_] | _,[_,_] =>
      simp only [List.length_nil,List.length_cons] at hx hb
      omega

def round (k : Nat) (m : Rows α) : Rows α :=
  let s := half k m.1 m.2
  let t := half k s.1.reverse s.2.reverse
  (t.1.reverse,t.2.reverse)


def pos (k i : Nat) := if i < k then 2*i+1 else 2*(2*k-i)
theorem pos_bound {k i : Nat} (h : i < 2*k+1) : pos k i < 2*k+1 := by
  unfold pos
  split <;> omega
theorem pos_bij (k : Nat) :
    (∀ i j, i < 2*k+1 → j < 2*k+1 → pos k i = pos k j → i = j) ∧
    (∀ x, x < 2*k+1 → ∃ i, i < 2*k+1 ∧ pos k i = x) := by
  constructor
  · intro i j hi hj
    unfold pos
    split <;> split <;> omega
  · intro x hx
    by_cases h : x%2 = 0
    · refine ⟨2*k-x/2, by omega,?_⟩
      unfold pos
      split <;> omega
    · refine ⟨x/2, by omega,?_⟩
      unfold pos
      split <;> omega

def left (n i t : Nat) := if i < t then i+n-t else i-t
def right (n i t : Nat) := if i+t < n then i+t else i+t-n

theorem fwd {k i : Nat} (h : i < 2*k+1) :
    dest k (pos k i) = pos k (right (2*k+1) i 1) := by
  unfold right dest pos
  repeat' first | omega | split

theorem bwd {k i : Nat} (h : i < 2*k+1) :
    dest k (2*k - pos k i) = 2*k - pos k (left (2*k+1) i 1) := by
  unfold left dest pos
  repeat' first | omega | split

def Valid (n : Nat) (m : Rows α) := m.1.length = n ∧ m.2.length = n

theorem one (k : Nat) (m : Rows α) (hm : Valid (2*k+1) m) :
    Valid (2*k+1) (round k m) ∧
    ∀ i, i < 2*k+1 →
    (round k m).1[pos k (right (2*k+1) i 1)]? = m.1[pos k i]? ∧
    (round k m).2[pos k (left (2*k+1) i 1)]? = m.2[pos k i]? := by
  obtain ⟨xa,xb,xc⟩ := half_formula k m.1 m.2 hm.1 hm.2
  obtain ⟨ya,yb,yc⟩ := half_formula k m.2.reverse (half k m.1 m.2).2.reverse
    (by simp [hm.2]) (by simp [xb])
  simp only [round, xa, ya, List.reverse_reverse]
  constructor
  · simp [Valid, xb, yb]
  intro i hi
  constructor
  · rw [← fwd hi]
    exact xc _ (pos_bound hi)
  have hl : left (2*k+1) i 1 < 2*k+1 := by unfold left; split <;> omega
  have hx := pos_bound hi
  have hy := pos_bound hl
  rw [List.getElem?_reverse (by omega), yb, Nat.add_sub_cancel, ← bwd hi]
  rw [yc _ (by omega),List.getElem?_reverse (by rw [hm.2]; omega),hm.2]
  congr 1
  omega

def laps (k : Nat) (m : Rows α) : Nat → Rows α
  | 0 => m
  | t+1 => round k (laps k m t)

theorem orbit (k : Nat) (m : Rows α) (hm : Valid (2*k+1) m) (t : Nat)
    (ht : t ≤ 2*k+1) :
    Valid (2*k+1) (laps k m t) ∧
    ∀ i, i < 2*k+1 →
    (laps k m t).1[pos k (right (2*k+1) i t)]? = m.1[pos k i]? ∧
    (laps k m t).2[pos k (left (2*k+1) i t)]? = m.2[pos k i]? := by
  induction t with
  | zero =>
    refine ⟨hm,?_⟩
    intro i hi
    simp [right,left,hi,laps]
  | succ t ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    obtain ⟨hc,hd⟩ := one _ _ ha
    refine ⟨hc,?_⟩
    intro i hi
    have hr : right (2*k+1) i t < 2*k+1 := by unfold right; split <;> omega
    have hl : left (2*k+1) i t < 2*k+1 := by unfold left; split <;> omega
    have h₁ := (hd _ hr).1.trans (hb _ hi).1
    have h₂ := (hd _ hl).2.trans (hb _ hi).2
    rw [show right (2*k+1) (right (2*k+1) i t) 1 = right (2*k+1) i (t+1) by
      unfold right; repeat' first | omega | split] at h₁
    rw [show left (2*k+1) (left (2*k+1) i t) 1 = left (2*k+1) i (t+1) by
      unfold left; repeat' first | omega | split] at h₂
    exact ⟨h₁,h₂⟩


/-- The first lane moves by +1 and the second by -1 in each round.
Their common slot occurs at the unique half-difference modulo the odd size. -/
def date (n i j : Nat) :=
  let d := if i ≤ j then j-i else j+n-i
  if d%2=0 then d/2 else (d+n)/2

theorem pairDate {k i j : Nat} (hi : i < 2*k+1) (hj : j < 2*k+1) :
    date (2*k+1) i j < 2*k+1 ∧ ∀ t, t < 2*k+1 →
    (pos k (right (2*k+1) i t) = pos k (left (2*k+1) j t) ↔ t = date (2*k+1) i j) := by
  constructor
  · simp only [date]
    repeat' first | omega | split
  intro t ht
  have hr : right (2*k+1) i t < 2*k+1 := by unfold right; split <;> omega
  have hl : left (2*k+1) j t < 2*k+1 := by unfold left; split <;> omega
  have h : ∀ a b, a < 2*k+1 → b < 2*k+1 → (pos k a = pos k b ↔ a = b) :=
    fun a b ha hb => ⟨(pos_bij k).1 a b ha hb,congrArg _⟩
  rw [h _ _ hr hl]
  simp only [right,left,date]
  repeat' first | omega | split

theorem exactReturn (k : Nat) (m : Rows α) (hm : Valid (2*k+1) m) :
    laps k m (2*k+1) = m := by
  obtain ⟨ha,hb⟩ := orbit k m hm (2*k+1) (by omega)
  apply Prod.ext
  · apply List.ext_getElem?
    intro x
    by_cases h : x < 2*k+1
    · obtain ⟨i,hi,rfl⟩ := (pos_bij k).2 _ h
      have hh := (hb i hi).1
      rw [show right (2*k+1) i (2*k+1) = i by unfold right; split <;> omega] at hh
      exact hh
    · rw [List.getElem?_eq_none (by rw [ha.1]; omega),List.getElem?_eq_none (by rw [hm.1]; omega)]
  · apply List.ext_getElem?
    intro x
    by_cases h : x < 2*k+1
    · obtain ⟨i,hi,rfl⟩ := (pos_bij k).2 _ h
      have hh := (hb i hi).2
      rw [show left (2*k+1) i (2*k+1) = i by unfold left; split <;> omega] at hh
      exact hh
    · rw [List.getElem?_eq_none (by rw [ha.2]; omega),List.getElem?_eq_none (by rw [hm.2]; omega)]

/-- With shared-frame input names a,b,a,a,b,a the triple on (2,3,4)
flips a,a,b to b,b,a. The new role maps use exactly the indicated sources. -/
def F (x y z : Nat) : Nat × Nat × Nat :=
  if x=y then (z,z,x) else if x=z then (y,x,y) else if y=z then (y,x,x) else (x,y,z)
theorem oneFReading (a b : Nat) :
    let (x,y,z) := F a a b
    ([y,z,b,x,a,a] = [b,a,b,b,a,a]) ∧
    ([y,z,a,x,a,b] = [b,a,a,b,a,b]) := by simp [F]

/-- Keeping duplicated names at all sites costs two ordinary F calls. -/
theorem rawNames (a b : Nat) :
    let (x,y,u) := F a a b
    let (v,w,z) := F u b a
    ([y,w,v,x,a,z] = [b,a,b,b,a,b]) ∧
    ([y,w,z,x,a,v] = [b,a,b,b,a,b]) := by
  by_cases h : a=b
  · subst b; simp [F]
  · simp [F,h]

def count (b x y z : Nat) : Nat :=
  (if x=b then 1 else 0) + (if y=b then 1 else 0) + (if z=b then 1 else 0)

theorem F_bound (b x y z : Nat) :
    let (u,v,w) := F x y z
    count b u v w ≤ count b x y z + 1 := by
  by_cases h : x=y
  · subst y; simp [F,count]; repeat' first | omega | split
  by_cases g : x=z
  · subst z; simp [F,count,h]; repeat' first | omega | split
  by_cases f : y=z
  · subst z; simp [F,count,h]; repeat' first | omega | split
  simp [F,h,g,f]

/-- h₀ expresses the original count on all six sites, including r unchanged.
Any post-collision reattachment permutation preserves the count. -/
theorem tooFew (b x y z r : Nat) (h₀ : count b x y z + r = 2) :
    let (u,v,w) := F x y z
    count b u v w + r < 4 := by
  have h := F_bound b x y z
  cases hx : F x y z with
  | mk u p =>
    cases p with
    | mk v w =>
      rw [hx] at h
      change count b u v w ≤ count b x y z + 1 at h
      change count b u v w + r < 4
      omega

def tau (a b x : Nat) := if x = a then b else if x = b then a else x
theorem tau_reverse (a b x : Nat) : tau a b (tau a b x) = x := by
  unfold tau
  repeat' first | omega | split

/-- Reinterpreting the fifth input (zero-based wire 5) in a new relative
frame acts by the physical change tau on its reading. -/
theorem oneWithFrame (a b : Nat) :
    let (x,y,z) := F a a b
    let p := tau a b a
    ([y,z,b,x,a,p] = [b,a,b,b,a,b]) ∧
    ([y,z,p,x,a,b] = [b,a,b,b,a,b]) := by simp [F,tau]

#print axioms tooFew
#print axioms oneWithFrame
#print axioms half_formula
#print axioms orbit
#print axioms pairDate
#print axioms exactReturn
#print axioms rawNames
end Rolling
