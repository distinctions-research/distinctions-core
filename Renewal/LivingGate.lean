module

public import LivingRing

@[expose] public section

/-!
# A reversible three-station rule for repeated service

This construction includes a payload at each occupied slot. The first
station is vacant. Exchange the first two payloads and toggle the middle
order exactly when the two outside orders differ. The middle station is
now vacant. Apply the same rule there on the next round.

The outside orders are read without changing them. Two aligned initial
orders suffice to keep the two cuts within capacity forever. The third
station supplies an input, so this circuit does not satisfy the isolated
controller hypothesis of LivingDriver. The payloads can be arbitrary
classical labels. The rule certifies a discrete permutation and does
not construct a quantum gate, an autonomous clock or an initial vacancy.
-/
namespace LivingRing

variable {A : Type}

abbrev Cell (A : Type) := Bool × Option A
abbrev Triple (A : Type) := Cell A × Cell A × Cell A

def retune (a b c : Bool) := (b ^^ a) ^^ c

def handoff (x : Triple A) : Triple A :=
  ((x.1.1,x.2.1.2), (retune x.1.1 x.2.1.1 x.2.2.1,x.1.2), x.2.2)

theorem retune_inverse (a b c : Bool) : retune a (retune a b c) c = b := by
  cases a <;> cases b <;> cases c <;> decide

theorem retune_aligned (a c : Bool) : retune a a c = c := by
  cases a <;> cases c <;> decide

/-- Reversible even outside the set of viable configurations. -/
theorem handoff_twice (x : Triple A) : handoff (handoff x) = x := by
  simp [handoff,retune_inverse]

/-- The slots in one snapshot, in coordinates starting at the vacancy.
Only the values at indices 0 through n+1 represent actual stations. -/
def snapshot (n : Nat) (s : Orders) (data : Nat → A) (t : Nat) : Nat → Cell A
  | 0 => (s t 0,none)
  | i+1 => (s t (i+1),some (data ((t+i)%(n+1))))

/-- The first station of the old triple becomes the last station of
the new frame. Every other physical site outside the triple is unchanged. -/
def gateRun (n : Nat) (s : Orders) (data : Nat → A) :=
  ∀ t, let x := snapshot n s data t
       let y := snapshot n s data (t+1)
       handoff (x 0,x 1,x 2) = (y (n+1),y 0,y 1) ∧
       ∀ j, 0 < j → j < n → y (j+1) = x (j+2)

variable {n : Nat} {s : Orders}

theorem gate_complete (hn : 0 < n) (h : Retains n s) (p : perfect n s) (data : Nat → A) :
    gateRun n s data := by
  intro t
  have same : s t 1 = s t 0 :=
    (zero_change _ _).mp (Nat.eq_zero_of_le_zero ((capacity_iff _ _ _ _).mp (p t)))
  constructor
  · simp only [snapshot,handoff,h.last t,same,retune_aligned,
      (forced_redraw h p t).1,h.middle t 0 hn,show t+1+n=t+(n+1) by omega,
      Nat.add_mod_right,Nat.add_zero]
  · intro j _ hj
    simp [snapshot,h.middle t j hj,show t+1+j=t+(j+1) by omega]

theorem gate_retains (data : Nat → A) (run : gateRun n s data) : Retains n s := by
  constructor
  · intro t j _lt
    cases j with
    | zero => exact (congrArg (fun q : Triple A => q.2.2.1) (run t).1).symm
    | succ j => exact congrArg Prod.fst ((run t).2 (j+1) (by omega) _lt)
  · intro t
    exact (congrArg (fun q : Triple A => q.1.1) (run t).1).symm

/-- A mistuned pair also propagates its mismatch under this reversible
rule. The operation transports readiness but cannot create it. -/
theorem gate_defect (hn : 0 < n) (data : Nat → A) (run : gateRun n s data) (t : Nat) :
    change (s (t+1) 1) (s (t+1) 0) = change (s t 1) (s t 0) := by
  have mid : retune (s t 0) (s t 1) (s t 2) = s (t+1) 0 :=
    congrArg (fun q : Triple A => q.2.1.1) (run t).1
  rw [← mid,(gate_retains data run).middle t 0 hn]
  exact (show ∀ a b c, change c (retune a b c) = change b a by decide) _ _ _

theorem gate_sustains (hn : 0 < n) (data : Nat → A) (run : gateRun n s data) :
    perfect n s ↔ capacity n s 0 0 := by
  refine ⟨fun p => p 0,?_⟩
  intro initial t
  induction t with
  | zero => exact initial
  | succ t ih => rwa [capacity_iff,gate_defect hn data run,← capacity_iff]

/-- Build an infinite run from any list of n+1 initial occupied orders
given as the first n+1 values of seed. The vacancy starts aligned with
the first donor. The chosen order stream works for every payload bank. -/
theorem local_realization (hn : 0 < n) (seed : Nat → Bool) :
    ∃ s, perfect n s ∧ (∀ i, i ≤ n → s 0 (i+1) = seed i) ∧
      ∀ {B : Type} (data : Nat → B), gateRun n s data := by
  let w := fun i => seed (i%(n+1))
  have r : repeats w (n+1) := by intro i; simp [w,Nat.add_mod_right]
  obtain ⟨a,h,p,eq⟩ := realize_word n w r
  refine ⟨a,p,?_,fun data => gate_complete hn h p data⟩
  intro i hi
  rw [read_slot h 0 i hi,eq,Nat.zero_add]
  simp [w,Nat.mod_eq_of_lt (show i<n+1 by omega)]

/-- A scheduler that sees only the old vacancy and its donor, with
no other state or input, cannot select the new order on every admissible
initial profile. The two profiles agree on those stations even at t=0. -/
theorem two_sites_insufficient (hn : 0 < n) (rule : Bool → Bool → Bool) :
    ∃ a, perfect n a ∧ (∀ {B : Type} (data : Nat → B), gateRun n a data) ∧
      a 1 0 ≠ rule (a 0 0) (a 0 1) := by
  let seed (i : Nat) := if i = 0 then false else !(rule false false)
  obtain ⟨a,p,x,run⟩ := local_realization hn seed
  refine ⟨a,p,@run,?_⟩
  have h := gate_retains (fun _ => ()) (run (fun _ => ()))
  have first : a 0 1 = false := x 0 (Nat.zero_le _)
  have second : a 0 2 = !(rule false false) := x 1 hn
  have init := (zero_change _ _).mp (Nat.eq_zero_of_le_zero
    ((capacity_iff _ _ _ _).mp (p 0)))
  rw [(forced_redraw h p 0).1,h.middle 0 0 hn,second,← init,first]
  cases rule false false <;> decide

end LivingRing
