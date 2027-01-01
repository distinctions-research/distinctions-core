module

public import Std

@[expose] public section

/-!
# Finite service and a reversible path extension

Only Std is required. The state type need not be finite. The service subset
has an assumed injective encoding in K positions. Consecutive service
after a simultaneous entry uses one distinct position for every launch and
date. We also extend a partial one-to-one successor to a reversible rule
using a direction bit.
-/

namespace Distinctions.Observer.Lifetime

def OneOne {X Z : Type} (f : X → Z) : Prop := ∀ x y, f x = f y → x = y

/-- Finite pigeonhole principle in the form needed below. -/
theorem count_nat {a b : Nat} (f : Nat → Nat)
    (small : ∀ i, i < a → f i < b)
    (sep : ∀ i j, i < a → j < a → f i = f j → i = j) : a ≤ b := by
  induction a generalizing b f with
  | zero => omega
  | succ a ih =>
    have m := small a (by omega)
    cases b with
    | zero => omega
    | succ b =>
      let g := fun i => if f i = b then f a else f i
      have used : ∀ i, i < a → f i ≠ f a := by
        intro i hi e
        have := sep i a (by omega) (by omega) e
        omega
      have gs : ∀ i, i < a → g i < b := by
        intro i hi
        have := used i hi
        have h := small i (by omega)
        unfold g
        split <;> omega
      have gi : ∀ i j, i < a → j < a → g i = g j → i = j := by
        intro i j hi hj e
        have := used i hi
        have h := used j hj
        apply sep i j (by omega) (by omega)
        unfold g at e
        split at e <;> split at e <;> omega
      exact Nat.succ_le_succ (ih g gs gi)

theorem count_fin {a b : Nat} (f : Fin a → Fin b) (inj : OneOne f) :
    a ≤ b := by
  let g : Nat → Nat := fun i => if h : i < a then (f ⟨i,h⟩).val else 0
  apply count_nat g
  · intro i hi
    simp only [g, dif_pos hi]
    exact (f ⟨i,hi⟩).isLt
  · intro i j hi hj eq
    simp only [g, dif_pos hi, dif_pos hj] at eq
    exact congrArg Fin.val (inj ⟨i,hi⟩ ⟨j,hj⟩ (Fin.ext eq))

variable {X : Type} {H D K : Nat}

def run (U : X → X) (s : X) : Nat → X
  | 0 => s
  | t+1 => U (run U s t)

theorem run_add (U : X → X) (s : X) (a b : Nat) :
    run U s (a+b) = run U (run U s a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg U ih

theorem cancel_run {U : X → X} (iu : OneOne U)
    (a b : X) (n : Nat) (eq : run U a n = run U b n) : a = b := by
  induction n with
  | zero => exact eq
  | succ n ih => exact ih (iu _ _ eq)

structure Entry (X : Type) (D H : Nat) where
  step : X → X
  injective : OneOne step
  service : X → Prop
  start : Fin D → X
  distinct : OneOne start
  outside : ∀ i, ¬ service (start i)
  inside : ∀ i t, t < H → service (run step (start i) (t+1))

namespace Entry

/-- The immediately preceding outside date rules out all overlaps
between two different ages, even on a periodic orbit. -/
theorem no_overlap (p : Entry X D H) (i j : Fin D) (s t : Nat)
    (st : s < t) (ht : t < H)
    (eq : run p.step (p.start i) (s+1) = run p.step (p.start j) (t+1)) : False := by
  let k := t-s-1
  have e : t+1 = (k+1)+(s+1) := by unfold k; omega
  rw [e, run_add p.step (p.start j) (k+1) (s+1)] at eq
  have same := cancel_run p.injective _ _ (s+1) eq
  apply p.outside i
  rw [same]
  exact p.inside j k (by unfold k; omega)

theorem separate (p : Entry X D H) (i j : Fin D) (s t : Fin H)
    (eq : run p.step (p.start i) (s.val+1) = run p.step (p.start j) (t.val+1)) :
    i = j ∧ s = t := by
  have a : ¬ s.val < t.val := fun h => p.no_overlap i j _ _ h t.isLt eq
  have b : ¬ t.val < s.val := fun h => p.no_overlap j i _ _ h s.isLt eq.symm
  have same : s = t := Fin.ext (by omega)
  subst t
  exact ⟨p.distinct i j (cancel_run p.injective _ _ _ eq),rfl⟩

def row (a : Fin (H*D)) : Fin D :=
  ⟨a.val % D, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt a.isLt))⟩

def age (a : Fin (H*D)) : Fin H :=
  ⟨a.val / D, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq a.isLt (Nat.mul_comm H D))⟩

def cell (p : Entry X D H) (a : Fin (H*D)) : {x // p.service x} :=
  ⟨run p.step (p.start (row a)) ((age a).val+1),p.inside (row a) _ (age a).isLt⟩

theorem injection (p : Entry X D H) : OneOne p.cell := by
  intro a b eq
  have h := p.separate (row a) (row b) (age a) (age b) (congrArg Subtype.val eq)
  have r : a.val % D = b.val % D := congrArg Fin.val h.1
  have t : a.val / D = b.val / D := congrArg Fin.val h.2
  apply Fin.ext
  calc
    a.val = a.val % D + D * (a.val / D) := (Nat.mod_add_div _ _).symm
    _ = b.val % D + D * (b.val / D) := by rw [r,t]
    _ = b.val := Nat.mod_add_div _ _

/-- K can be the exact number of service states or any upper bound with
an injective service encoding. Neither D nor H needs to be positive. -/
theorem bound (p : Entry X D H)
    (code : {x // p.service x} → Fin K) (distinctCode : OneOne code) :
    H*D ≤ K := by
  apply count_fin (fun a => code (p.cell a))
  intro a b h
  exact p.injection a b (distinctCode _ _ h)

end Entry

structure Path (X : Type) where
  next : X → Option X
  prev : X → Option X
  inverse : ∀ x y, next x = some y ↔ prev y = some x

namespace Path

def flip (z : X × Bool) : X × Bool := (z.1,!z.2)

def step (p : Path X) : X × Bool → X × Bool
  | (x,true) =>
    match p.next x with
    | none => (x,false)
    | some y => (y,true)
  | (x,false) =>
    match p.prev x with
    | none => (x,true)
    | some y => (y,false)

def back (p : Path X) (z : X × Bool) : X × Bool := flip (p.step (flip z))

@[simp] theorem flip_twice (z : X × Bool) : flip (flip z) = z := by
  cases z; simp [flip]

theorem forward (p : Path X) {x y : X} (h : p.next x = some y) :
    p.step (x,true) = (y,true) := by simp [step,h]

theorem rewind (p : Path X) {x y : X} (h : p.next x = some y) :
    p.step (y,false) = (x,false) := by simp [step,(p.inverse x y).mp h]

@[simp] theorem back_step (p : Path X) (z : X × Bool) : p.back (p.step z) = z := by
  rcases z with ⟨x,b⟩
  cases b
  · cases e : p.prev x with
    | none => simp [back,step,flip,e]
    | some y => simp [back,step,flip,e,(p.inverse y x).mpr e]
  · cases e : p.next x with
    | none => simp [back,step,flip,e]
    | some y => simp [back,step,flip,e,(p.inverse x y).mp e]

@[simp] theorem step_back (p : Path X) (z : X × Bool) : p.step (p.back z) = z := by
  have h := congrArg flip (p.back_step (flip z))
  simpa only [back,flip_twice] using h

theorem step_injective (p : Path X) : OneOne p.step := by
  intro x y h
  simpa only [back_step] using congrArg p.back h

theorem step_surjective (p : Path X) (z : X × Bool) : ∃ w, p.step w = z :=
  ⟨p.back z,p.step_back z⟩

end Path
end Distinctions.Observer.Lifetime

/-! The service bound is sharp even with a time reflection fixing each launch. -/
namespace Distinctions.Observer.Lifetime.Counter

variable {H D : Nat}

abbrev Register (H D : Nat) := Fin (H+1) × Fin D

def tick (x : Register H D) : Register H D :=
  (if h : x.1.val < H then ⟨x.1.val+1,by omega⟩ else ⟨0,by omega⟩,x.2)

def reflect (x : Register H D) : Register H D :=
  (if h : x.1.val = 0 then ⟨0,by omega⟩ else ⟨H-x.1.val+1,by omega⟩,x.2)

def prior (x : Register H D) : Register H D :=
  (if x.1.val = 0 then ⟨H,by omega⟩ else ⟨x.1.val-1,by omega⟩,x.2)

def start (i : Fin D) : Register H D := (⟨0,by omega⟩,i)

theorem tick_val (x : Register H D) :
    (tick x).1.val = if x.1.val < H then x.1.val+1 else 0 := by
  simp only [tick]
  split <;> simp_all

theorem prior_val (x : Register H D) :
    (prior x).1.val = if x.1.val = 0 then H else x.1.val-1 := by
  simp only [prior]
  split <;> simp_all

theorem reflect_val (x : Register H D) :
    (reflect x).1.val = if x.1.val = 0 then 0 else H-x.1.val+1 := by
  simp only [reflect]
  split <;> simp_all

theorem prev_tick (x : Register H D) : prior (tick x) = x := by
  refine Prod.ext ?_ rfl
  apply Fin.ext
  simp only [prior_val,tick_val]
  repeat' split
  all_goals omega

theorem tick_prev (x : Register H D) : tick (prior x) = x := by
  refine Prod.ext ?_ rfl
  apply Fin.ext
  simp only [prior_val,tick_val]
  repeat' split
  all_goals omega

theorem reflect_involutive (x : Register H D) : reflect (reflect x) = x := by
  refine Prod.ext ?_ rfl
  apply Fin.ext
  simp only [reflect_val]
  repeat' split
  all_goals omega

theorem reverse (x : Register H D) : reflect (tick (reflect x)) = prior x := by
  refine Prod.ext ?_ rfl
  apply Fin.ext
  simp only [reflect_val,tick_val,prior_val]
  repeat' split
  all_goals omega

theorem launch_fixed (i : Fin D) : reflect (start (H:=H) i) = start i := by
  simp [reflect,start]

theorem orbit (i : Fin D) (n : Nat) (h : n ≤ H) :
    run tick (start i) n = ((⟨n,by omega⟩,i) : Register H D) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, ih (by omega)]
    simp [tick,show n < H by omega]

def clock (H D : Nat) : Entry (Register H D) D H where
  step := tick
  injective := by
    intro x y h
    simpa only [prev_tick] using congrArg prior h
  service x := 0 < x.1.val
  start := start
  distinct := by intro i j h; exact congrArg Prod.snd h
  outside := by intro i; simp [start]
  inside := by
    intro i t h
    rw [orbit i (t+1) (by omega)]
    exact Nat.succ_pos _

theorem slot_lt (i : Fin D) (t : Nat) :
    t * D + i.val < (t+1) * D := by
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left i.isLt _

def slot (x : {s // (clock H D).service s}) : Fin (H*D) :=
  ⟨(x.val.1.val - 1) * D + x.val.2.val, by
    apply Nat.lt_of_lt_of_le (slot_lt _ _)
    apply Nat.mul_le_mul_right
    have hx : 0 < x.val.1.val := x.property
    omega⟩

theorem slot_injective : OneOne (slot (H:=H) (D:=D)) := by
  intro x y h
  have px : 0 < x.val.1.val := x.property
  have py : 0 < y.val.1.val := y.property
  have same : (x.val.1.val - 1) * D + x.val.2.val =
      (y.val.1.val - 1) * D + y.val.2.val := congrArg Fin.val h
  have ht : x.val.1.val = y.val.1.val := by
    have a := slot_lt x.val.2 (x.val.1.val-1)
    have b := slot_lt y.val.2 (y.val.1.val-1)
    have c : ¬ (x.val.1.val < y.val.1.val) := by
      intro i
      have u := Nat.mul_le_mul_right D
        (show x.val.1.val-1+1 ≤ y.val.1.val-1 by omega)
      omega
    have e : ¬ (y.val.1.val < x.val.1.val) := by
      intro i
      have u := Nat.mul_le_mul_right D
        (show y.val.1.val-1+1 ≤ x.val.1.val-1 by omega)
      omega
    omega
  rw [ht] at same
  exact Subtype.ext (Prod.ext (Fin.ext ht) (Fin.ext (Nat.add_left_cancel same)))

theorem sharp (a : Fin (H*D)) : slot ((clock H D).cell a) = a := by
  have e := orbit (Entry.row a) ((Entry.age a).val+1)
    (show (Entry.age a).val+1 ≤ H by exact (Entry.age a).isLt)
  apply Fin.ext
  change ((run tick (start (H:=H) (Entry.row a)) ((Entry.age a).val+1)).1.val-1) * D +
    (run tick (start (H:=H) (Entry.row a)) ((Entry.age a).val+1)).2.val = a.val
  rw [e]
  change a.val / D * D + a.val % D = a.val
  rw [Nat.mul_comm, Nat.add_comm]
  exact Nat.mod_add_div _ _

end Distinctions.Observer.Lifetime.Counter
