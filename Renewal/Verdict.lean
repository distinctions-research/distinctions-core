module

public import Std

@[expose] public section

/-!
# Reversal-compatible answers under additive transport

DCCCLXXI. The forward crossing transports h to h+p. The answer on the
reverse crossing must be the same. With uniform independent inputs and
equal-size input and answer alphabets, exact uniformity given either
share says that the rows and columns of both answer tables are injective.
We prove the binary obstruction and exhibit all six trit solutions.
-/

namespace Encounter.Verdict

abbrev Table (k : Nat) := Fin k → Fin k → Fin k
variable {k : Nat} [NeZero k] {Q R : Table k}

def Latin (Q : Table k) : Prop :=
  (∀ p h z, Q p h = Q p z → h = z) ∧
  (∀ h p u, Q p h = Q u h → p = u)

def Compatible (Q R : Table k) : Prop :=
  Latin Q ∧ Latin R ∧ ∀ p h, Q p h = R p (h+p)

/-- Row zero at all positions is common to the two tables. -/
theorem row_zero (g : Compatible Q R) (h : Fin k) : Q 0 h = R 0 h := by
  simpa using g.2.2 0 h

theorem exclusions (g : Compatible Q R) (p h : Fin k) (nz : p ≠ 0) :
    Q p h ≠ Q 0 h ∧ Q p h ≠ Q 0 (h+p) := by
  refine ⟨fun e => nz (g.1.2 h p 0 e),?_⟩
  rw [row_zero g, g.2.2 p h]
  exact fun e => nz (g.2.1.2 (h+p) p 0 e)

theorem no_binary (Q R : Table 2) : ¬ Compatible Q R := by
  intro g
  obtain ⟨a,b⟩ := exclusions g 1 0 (by decide)
  have c : Q 0 0 ≠ Q 0 (0+1) := fun e => by
    have := g.1.1 0 0 (0+1) e
    revert this
    decide
  exact (by decide : ∀ x y z : Fin 2, x ≠ y → x ≠ z → y ≠ z → False)
    _ _ _ a b c

abbrev T := Fin 3
abbrev Rule := Table 3
abbrev Code := T × T × T

def first (Q : Rule) : Code := (Q 0 0,Q 0 1,Q 0 2)
def pick (v : Code) (x : T) := if x = 0 then v.1 else if x = 1 then v.2.1 else v.2.2

theorem recover_first (Q : Rule) (x : T) : pick (first Q) x = Q 0 x := by
  have e : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide
  rcases e with e|e|e <;> subst x <;> rfl

def plus (v : Code) (p h : T) := pick v (h-p)
def minus (v : Code) (p h : T) := pick v (h+p)

theorem three_distinct (p h : T) (nz : p ≠ 0) :
    h ≠ h+p ∧ h ≠ h-p ∧ h+p ≠ h-p := by
  revert nz h p
  decide

theorem last_value (x y z w : T) (a : x ≠ y) (b : x ≠ z) (c : y ≠ z)
    (d : y ≠ w) (e : z ≠ w) : x = w := by
  revert e d c b a w z y x
  decide

theorem forced (Q R : Rule) (g : Compatible Q R) (p h : T) :
    Q p h = Q 0 (h-p) := by
  by_cases nz : p = 0
  · subst p
    rw [show h - (0:T) = h by revert h; decide]
  obtain ⟨a,b⟩ := exclusions g p h nz
  obtain ⟨u,v,w⟩ := three_distinct p h nz
  exact last_value _ _ _ _ a b (fun e => u (g.1.1 0 _ _ e))
    (fun e => v (g.1.1 0 _ _ e)) (fun e => w (g.1.1 0 _ _ e))

theorem tables (Q R : Rule) (g : Compatible Q R) :
    Q = plus (first Q) ∧ R = minus (first Q) := by
  constructor
  · funext p h
    exact (forced Q R g p h).trans (recover_first Q _).symm
  · funext p h
    have e : h-p+p = h := by revert h p; decide
    have f : h-p-p = h+p := by revert h p; decide
    have b := g.2.2 p (h-p)
    rw [e,forced Q R g,f] at b
    exact b.symm.trans (recover_first Q _).symm

def keys : List Code :=
  [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]

theorem key_iff (v : Code) : v ∈ keys ↔
    v.1 ≠ v.2.1 ∧ v.1 ≠ v.2.2 ∧ v.2.1 ≠ v.2.2 := by
  rcases v with ⟨x,y,z⟩
  revert z y x
  decide

theorem key_required (Q : Rule) (h : Latin Q) : first Q ∈ keys := by
  rw [key_iff]
  exact ⟨fun e => absurd (h.1 0 0 1 e) (by decide),
    fun e => absurd (h.1 0 0 2 e) (by decide),
    fun e => absurd (h.1 0 1 2 e) (by decide)⟩

theorem trit_sums :
    (∀ a b : T, a-b+b = a ∧ a+b-b = a ∧ a+b+b = a-b ∧ a-b-b = a+b) ∧
    (∀ a b c : T, (a-b = c-b → a = c) ∧ (a-b = a-c → b = c) ∧
      (a+b = c+b → a = c) ∧ (a+b = a+c → b = c)) := by decide

theorem pick_inj (v : Code) (hv : v ∈ keys) (x y : T) (e : pick v x = pick v y) : x = y := by
  obtain ⟨a,b,c⟩ := (key_iff v).mp hv
  have choices : ∀ z : T, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  rcases choices x with rfl|rfl|rfl <;> rcases choices y with rfl|rfl|rfl <;>
    simp [pick,a,b,c,Ne.symm a,Ne.symm b,Ne.symm c] at e ⊢

theorem key_sufficient (v : Code) (hv : v ∈ keys) :
    Compatible (plus v) (minus v) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · exact fun p h z e => (trit_sums.2 h p z).1 (pick_inj v hv _ _ e)
  · exact fun h p u e => (trit_sums.2 h p u).2.1 (pick_inj v hv _ _ e)
  · exact fun p h z e => (trit_sums.2 h p z).2.2.1 (pick_inj v hv _ _ e)
  · exact fun h p u e => (trit_sums.2 h p u).2.2.2 (pick_inj v hv _ _ e)
  · exact fun p h => congrArg (pick v) (trit_sums.1 h p).2.2.1.symm

theorem complete (Q R : Rule) : Compatible Q R ↔
    ∃ v ∈ keys, Q = plus v ∧ R = minus v := by
  constructor
  · exact fun g => ⟨first Q,key_required Q g.1,tables Q R g⟩
  · rintro ⟨v,hv,rfl,rfl⟩
    exact key_sufficient v hv

theorem first_plus (v : Code) : first (plus v) = v := by
  cases v with
  | mk a z => cases z; rfl

theorem distinct_keys (a b : Code) (e : plus a = plus b) : a = b :=
  (first_plus a).symm.trans ((congrArg first e).trans (first_plus b))

theorem exactly_six : keys.length = 6 ∧ keys.Nodup ∧
    (∀ a b, plus a = plus b → a = b) ∧
    ∀ Q R : Rule, Compatible Q R ↔ ∃ v ∈ keys, Q = plus v ∧ R = minus v :=
  ⟨rfl,by decide,distinct_keys,complete⟩


/-! ## Acting twice on occupied work bits -/

def verdict (direction : Bool) (p h : T) : T :=
  if direction then h-p else h+p

def advance (direction : Bool) (p h : T) : T :=
  if direction then h+p else h-p

def act (q : T) (w : Bool × Bool) : Bool × Bool :=
  if q = 1 then (!w.1,w.2) else if q = 2 then (w.1,!w.2) else w

theorem repeat_verdict (d : Bool) (p h : T) :
    verdict (!d) p (advance d p h) = verdict d p h := by
  revert h p d
  decide

theorem return_trit (d : Bool) (p h : T) :
    advance (!d) p (advance d p h) = h := by
  revert h p d
  decide

theorem act_twice (q : T) (w : Bool × Bool) : act q (act q w) = w := by
  unfold act
  split
  · simp
  · split <;> simp

def step (d : Bool) (p : T) (input : T × Bool × Bool) : T × Bool × Bool :=
  (advance d p input.1,act (verdict d p input.1) input.2)

theorem reverse_step (d : Bool) (p : T) (input : T × Bool × Bool) :
    step (!d) p (step d p input) = input := by
  simp only [step, return_trit, repeat_verdict,act_twice]

end Encounter.Verdict
