module

public import Distinctions.Observer.Scheduled
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option

@[expose] public section

/-!
# Compiling a repair schedule into one reversible gate

The four wires are the fresh bit, two exposed bits and private matter.
The private tape has room for the initial dummy and one record per job.
A record contains the old controller state and, only when necessary, the
received word. Clean records never contain the bit returned to the user.
The tape length selects the writer and reader, so the same permutation
handles all dates, including the final flush.

The construction spends extra private dimensions to keep the records
explicit. Its optimality concerns the number of adaptive dates.
-/

namespace Distinctions.Observer.LearnerGate

open Scheduled

abbrev Program := List (Day Memory)
abbrev Entry := Memory × Option Word
abbrev Tape (n : ℕ) := {l : List Entry // l.length ≤ n}
abbrev Address (n : ℕ) := Memory × Tape n
abbrev Wires (n : ℕ) := Bool × Word × Address n

instance tapeFinite (n : ℕ) : Finite (Tape n) := by
  let f : ((j : Fin (n+1)) × List.Vector Entry j.val) → Tape n :=
    fun p => ⟨p.2.val, p.2.property.le.trans (Nat.le_of_lt_succ p.1.isLt)⟩
  refine Finite.of_surjective f ?_
  rintro ⟨l,hl⟩
  exact ⟨⟨⟨l.length,Nat.lt_succ_of_le hl⟩,⟨l,rfl⟩⟩,rfl⟩

noncomputable local instance tapeFintype (n : ℕ) : Fintype (Tape n) := Fintype.ofFinite _

variable {n : ℕ}

def room (a : Address n) : Prop := a.2.val.length < n

def remaining (ds : Program) (a : Address n) : Program :=
  (probe :: ds).drop a.2.val.length

def current (ds : Program) (a : Address n) := (remaining ds a).headD probe

def save (a : Address n) (h : room a) (s : Memory) (p : Option Word) : Address n :=
  (s, ⟨(a.1,p) :: a.2.val, by rw [List.length_cons]; exact h⟩)

def send (ds : Program) (a : Address n) (w : Bool) : Word × Address n :=
  ((current ds a).write a.1 w,a)

def receipt (ds : Program) (a : Address n) (u : Word) :=
  if u = (current ds a).write a.1 ((current ds a).read a.1 u).1 then none else some u

def next (ds : Program) (a : Address n) (h : room a) (u : Word) : Address n :=
  save a h ((current ds a).read a.1 u).2 (receipt ds a u)

def column (ds : Program) (v : {v : Wires n // room v.2.2}) : Wires n :=
  let w := v.val.1
  let u := v.val.2.1
  let a := v.val.2.2
  (((current ds a).read a.1 u).1, send ds (next ds a v.property u) w)

/-- The first exposed site always receives the bit being written. -/
def Systematic (ds : Program) := ∀ d ∈ ds, ∀ s x, (d.write s x).1 = x

theorem policy_systematic (N m : ℕ) : Systematic (policy N m) := by
  intro d hd s x
  simp only [policy,plan,suffix,List.mem_append,List.mem_replicate] at hd
  rcases hd with ⟨_,he⟩ | ⟨_,he⟩ | ⟨_,he⟩ | ⟨_,he⟩ <;>
    subst d <;> cases s <;> rfl

theorem current_cases (ds : Program) (a : Address n) :
    current ds a = probe ∨ current ds a ∈ ds := by
  unfold current
  have h : ∀ d ∈ remaining ds a, d = probe ∨ d ∈ ds := by
    intro d hd
    exact List.mem_cons.mp (List.mem_of_mem_drop hd)
  cases e : remaining ds a with
  | nil => exact Or.inl rfl
  | cons d l => exact h d (by simp [e])

theorem first {ds : Program} (hs : Systematic ds) (a : Address n) (x : Bool) :
    ((send ds a x).1).1 = x := by
  unfold send
  dsimp only
  rcases current_cases ds a with h|h
  · rw [h]; rfl
  · exact hs _ h _ _

theorem clean_read {ds : Program} (hc : Clean ds) (a : Address n) (x : Bool) :
    (current ds a).read a.1 ((current ds a).write a.1 x) = (x,a.1) := by
  rcases current_cases ds a with h|h
  · rw [h]
    cases x <;> rfl
  · exact hc _ h false _ _

private theorem restore (ds : Program) (a : Address n) (u : Word) :
    (receipt ds a u).getD ((current ds a).write a.1 ((current ds a).read a.1 u).1) = u := by
  unfold receipt
  split
  · exact (Eq.symm ‹_›)
  · rfl

theorem injective {ds : Program} (hs : Systematic ds) :
    Function.Injective (column (n := n) ds) := by
  rintro ⟨⟨x,u,a⟩,ha⟩ ⟨⟨y,v,b⟩,hb⟩ h
  obtain ⟨hy,hw⟩ := Prod.mk.inj h
  have hbit : x = y := by
    have hbit := congrArg (fun z : Word × Address n => z.1.1) hw
    exact (first hs _ _).symm.trans (hbit.trans (first hs _ _))
  have hr : next ds a ha u = next ds b hb v :=
    congrArg Prod.snd hw
  have he := congrArg (fun z : Address n => z.2.val) hr
  change (a.1, receipt ds a u) :: a.2.val = (b.1, receipt ds b v) :: b.2.val at he
  obtain ⟨hh,ht⟩ := List.cons.inj he
  obtain ⟨hm,hp⟩ := Prod.mk.inj hh
  have hab : a = b := Prod.ext hm (Subtype.ext ht)
  subst b
  change ((current ds a).read a.1 u).1 = ((current ds a).read a.1 v).1 at hy
  have huv : u = v := by
    have h₁ := restore ds a u
    rw [hp, hy, restore] at h₁
    exact h₁.symm
  exact Subtype.ext (by simp only [hbit,huv])

/-- Complete the prescribed columns to a permutation of every basis state.
The choice of permutation on unused columns has no effect on any visit. -/
noncomputable def gate {ds : Program} (hs : Systematic ds) (n : ℕ) :
    Equiv.Perm (Wires n) := by
  classical
  exact (Equiv.ofInjective (column ds) (injective hs)).extendSubtype

variable {ds : Program}

theorem gate_apply (hs : Systematic ds) (a : Address n) (ha : room a)
    (u : Word) (w : Bool) :
    gate hs n (w,u,a) =
      (((current ds a).read a.1 u).1, send ds (next ds a ha u) w) := by
  classical
  unfold gate
  rw [Equiv.extendSubtype_apply_of_mem (Equiv.ofInjective (column ds) (injective hs)) (w,u,a) ha]
  rfl

/-- The remainder after a clean gap is literally the same on both
letters, even when the next arrival is supplied independently. -/
theorem clean (hs : Systematic ds) (hc : Clean ds)
    (a : Address n) (ha : room a) (x w : Bool) :
    gate hs n (w, send ds a x) = (x,send ds (save a ha a.1 none) w) := by
  rw [show send ds a x = ((current ds a).write a.1 x,a) from rfl,
    gate_apply hs a ha]
  simp [next, receipt, clean_read hc]

theorem advance (ds : Program) (a : Address n) (ha : room a) (s p) :
    remaining ds (save a ha s p) = (remaining ds a).tail := by
  simp only [remaining, save, List.length_cons, List.tail_drop]

/-- A fourth wire loaded with no evidence and an exposed dummy 01. -/
def start (N : ℕ) : Address (N+1) := (none, ⟨[], Nat.zero_le _⟩)

def launch (N : ℕ) : Address (N+1) :=
  save (start N) (Nat.succ_pos N) none none

theorem boot (hs : Systematic ds) (hc : Clean ds) (N : ℕ) (x : Bool) :
    gate hs (N+1) (x,(false,true),start N) = (false,send ds (launch N) x) :=
  clean hs hc (start N) (Nat.succ_pos N) false x

/-- Specification using the *actual* output of the same permutation at
each step. The successor does not depend on the next fresh input. -/
def Works (U : Equiv.Perm (Wires n)) (ds : Program) (b : Bool) :
    ℕ → Address n → ℕ → Prop
  | 0, _, _ => True
  | k+1, a, m => room a ∧ ∀ x f, ∃ y a',
      (∀ z, U (z,expose b (send ds a x).1 f,a) = (y, send ds a' z)) ∧
      (if y = x then 0 else 1) ≤ m ∧
      Works U ds b k a' (m - if y = x then 0 else 1)

theorem compile (hs : Systematic ds) (b : Bool) {a : Address n} {m : ℕ}
    (h : Safe b (remaining ds a) a.1 m)
    (ht : (remaining ds a).length + a.2.val.length ≤ n) :
    Works (gate hs n) ds b (remaining ds a).length a m := by
  generalize he : remaining ds a = l at *
  induction l generalizing a m with
  | nil => trivial
  | cons d l ih =>
    have ha : room a := by unfold room; rw [List.length_cons] at ht; omega
    refine ⟨ha, ?_⟩
    intro x f
    let u := expose b (d.write a.1 x) f
    have hd : current ds a = d := by rw [current, he, List.headD_cons]
    refine ⟨(d.read a.1 u).1,next ds a ha u,?_,(h (x,f)).1,?_⟩
    · intro z
      change gate hs n (z, expose b ((current ds a).write a.1 x) f, a) = _
      rw [hd, gate_apply hs a ha, hd]
    · apply ih
      · rw [next,advance,he]
        rfl
      · change Safe b l ((current ds a).read a.1 u).2 _
        rw [hd]
        exact (h (x,f)).2
      · simp only [next, save, List.length_cons] at ht ⊢
        omega

/-- A single finite collision for each horizon and error allowance.
The starts, histories and both laws all use its very same columns. -/
theorem adaptive_gate (N m : ℕ) (hm : 0 < m) :
    let ds := policy N m
    let U := gate (policy_systematic N m) (N+1)
    (∀ x, U (x,(false,true),start N) = (false,send ds (launch N) x)) ∧
    (∀ b, Works U ds b N (launch N) m) ∧
    (∀ (a : Address (N+1)) (ha : room a) x w,
      U (w,send ds a x) = (x,send ds (save a ha a.1 none) w)) ∧
    adaptive none ds = N - 3*m := by
  have hc := policy_clean N m
  have hs := policy_systematic N m
  obtain ⟨hl,ha,hopt⟩ := optimal N m hm
  refine ⟨boot hs hc N,?_,clean hs hc,hopt⟩
  intro b
  have hb : remaining (policy N m) (launch N) = policy N m := by
    rw [launch, advance]
    rfl
  have ht : (remaining (policy N m) (launch N)).length + (launch N).2.val.length ≤ N+1 := by
    rw [hb, hl]
    exact le_rfl
  have hv : Safe b (remaining (policy N m) (launch N)) (launch N).1 m := by
    rw [hb]
    exact ha b
  simpa only [hb,hl] using compile hs b hv ht

end Distinctions.Observer.LearnerGate
