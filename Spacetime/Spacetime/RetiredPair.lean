module

public import Std

@[expose] public section

/-!
The operational latency of retired pairs. All actual collisions use F.
The prescribed wiring hands a pair to the next site, then admits an independent
probe stream at each retired cell. A link has one baseline stroke. The stream
index counts additional strokes from that link's first occupied output slot.
No delay is inserted in the stream transducer. The delay formula is a theorem.
-/

namespace RetiredPair

abbrev C := Fin 4
abbrev a : C := 0
abbrev b : C := 1
abbrev d : C := 2
abbrev e : C := 3
abbrev Pair := C × C
abbrev Stream := Nat → C

/-- Swap the two names throughout a triple containing exactly two names. -/
def F (x y z : C) : C × C × C :=
  if x = y then (z,z,x)
  else if x = z then (y,x,y)
  else if y = z then (y,x,x)
  else (x,y,z)

def tau (x y z : C) : C :=
  if z = x then y else if z = y then x else z

/-- The left position retires. The moving operation is on the last two outputs. -/
theorem handover : ∀ X : C, F a X a = (X,a,X) := by decide

/-- A nontrivial ordered edge can keep its function on that next pair only
on the specified fresh stock. The operation is tested on every third word. -/
theorem forcedStock : ∀ X z : C, X ≠ a →
    ((∀ w : C, (F (F a X z).2.1 (F a X z).2.2 w).2.2 = tau a X w) ↔ z = a) := by
  decide

def retire : Pair → List C → List C × Pair
  | p, [] => ([], p)
  | p, z::zs =>
    let s := F p.1 p.2 z
    let r := retire s.2 zs
    (s.1 :: r.1, r.2)

theorem liveEdge (X : C) (n : Nat) :
    retire (a,X) (List.replicate n a) = (List.replicate n X, (a,X)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, retire, handover X, ih]

/-- For the independent stream the first two positions form the fixed pair. -/
def keep (p : Pair) (z : C) : Pair :=
  ((F p.1 p.2 z).1,(F p.1 p.2 z).2.1)

def cell (x y : C) (f : Stream) : Nat → Pair
  | 0 => (x,y)
  | t+1 => keep (cell x y f t) (f t)

def signal (x y : C) (f : Stream) (t : Nat) : C :=
  let p := cell x y f t
  (F p.1 p.2 (f t)).2.2

theorem fixedPair : ∀ x y z : C, x ≠ y →
    (keep (x,y) z = (x,y) ∨ keep (x,y) z = (y,x)) ∧
    (F x y z).2.2 = tau x y z := by decide

theorem tauSymm : ∀ x y z : C, tau y x z = tau x y z := by decide
theorem tauTwice : ∀ x y z : C, tau x y (tau x y z) = z := by decide
theorem tauSelf : ∀ x z : C, tau x x z = z := by decide

theorem cellUnequal (x y : C) (h : x ≠ y) (f : Stream) (t : Nat) :
    cell x y f t = (x,y) ∨ cell x y f t = (y,x) := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [cell]
    rcases ih with hxy|hyx
    · rw [hxy]
      exact (fixedPair x y _ h).1
    · rw [hyx]
      exact (fixedPair y x _ (Ne.symm h)).1.symm

theorem immediate (x y : C) (h : x ≠ y) (f : Stream) (t : Nat) :
    signal x y f t = tau x y (f t) := by
  unfold signal
  rcases cellUnequal x y h f t with hxy|hyx
  · rw [hxy]
    exact (fixedPair x y _ h).2
  · rw [hyx]
    exact (fixedPair y x _ (Ne.symm h)).2.trans (tauSymm x y (f t))

theorem cellEqual (x : C) (f : Stream) (t : Nat) :
    cell x x f (t+1) = (f t,f t) := by
  induction t with
  | zero => simp [cell,keep,F]
  | succ t ih =>
    rw [cell,ih]
    simp [keep,F]

theorem fifoStart (x : C) (f : Stream) : signal x x f 0 = x := by
  simp [signal, cell, F]

theorem fifo (x : C) (f : Stream) (t : Nat) :
    signal x x f (t+1) = f t := by
  simp [signal,cellEqual,F]

def route (X : C) : List C → Stream → Stream
  | [], f => f
  | c::cs, f => route X cs (signal X c f)

def act (X : C) : List C → C → C
  | [], z => z
  | c::cs, z => act X cs (tau X c z)

def extra (X : C) : List C → Nat
  | [] => 0
  | c::cs => (if X = c then 1 else 0) + extra X cs

def latency (X : C) (cs : List C) := cs.length + extra X cs

theorem translated (X : C) (cs : List C) (f : Stream) (t : Nat) :
    route X cs f (t + extra X cs) = act X cs (f t) := by
  induction cs generalizing t f with
  | nil => rfl
  | cons c cs ih =>
    rw [route, extra, ← Nat.add_assoc, ih, act]
    by_cases h : X = c
    · subst c
      simp only [ite_true, fifo, tauSelf]
    · simp only [h, ite_false, Nat.add_zero, immediate X c h]

theorem early (X : C) (cs : List C) (f g : Stream) (t : Nat)
    (ht : t < extra X cs) : route X cs f t = route X cs g t := by
  induction cs generalizing f g with
  | nil => simp [extra] at ht
  | cons c cs ih =>
    rw [route,route]
    by_cases h : t < extra X cs
    · exact ih _ _ h
    · rw [extra] at ht
      split at ht
      · rename_i hc
        subst c
        have h' : t = 0 + extra X cs := by omega
        rw [h', translated, translated, fifoStart, fifoStart]
      · omega

theorem actInjective (X : C) (cs : List C) : Function.Injective (act X cs) := by
  induction cs with
  | nil => exact fun _ _ h => h
  | cons c cs ih =>
    intro z w h
    rw [act,act] at h
    have eq := congrArg (tau X c) (ih h)
    simpa only [tauTwice] using eq

theorem firstDifference (X : C) (cs : List C) (f g : Stream) (h : f 0 ≠ g 0) :
    (∀ t < extra X cs, route X cs f t = route X cs g t) ∧
    route X cs f (extra X cs) ≠ route X cs g (extra X cs) := by
  refine ⟨early X cs f g, ?_⟩
  have h₁ := translated X cs f 0
  have h₂ := translated X cs g 0
  rw [Nat.zero_add] at h₁ h₂
  rw [h₁,h₂]
  exact fun eq => h (actInjective X cs eq)

def six : List C := [b,b,d,d,e,e]

theorem sixAction : ∀ X z : C, act X six z = z := by decide
theorem sixExtra : ∀ X : C, extra X six = if X = a then 0 else 2 := by decide
theorem sixLatency : ∀ X : C, latency X six = if X = a then 6 else 8 := by decide

theorem sixSignal (X : C) (f : Stream) (t : Nat) :
    route X six f (t + (if X = a then 0 else 2)) = f t := by
  rw [← sixExtra X, translated, sixAction]

theorem census (cs : List C) :
    extra a cs + extra b cs + extra d cs + extra e cs = cs.length := by
  have one : ∀ x : C, (if a = x then 1 else 0) + (if b = x then 1 else 0) +
      (if d = x then 1 else 0) + (if e = x then 1 else 0) = (1:Nat) := by decide
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [extra, List.length_cons]
    have := one c
    omega

theorem noExtra (x : C) (cs : List C) : extra x cs = 0 ↔ x ∉ cs := by
  induction cs with
  | nil => simp [extra]
  | cons c cs ih =>
    by_cases h : x = c
    · subst c; simp [extra]
    · simp [extra,h,ih]

theorem fixAbsent (x v : C) (cs : List C) (hne : v ≠ x) (hv : extra v cs = 0) :
    act x cs v = v := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [extra] at hv
    split at hv
    · omega
    · rename_i h
      rw [act]
      have t : tau x c v = v := by simp [tau,hne,h]
      rw [t]
      apply ih
      omega

/-- All four source settings must implement the same permutation. -/
def common (cs : List C) : Prop := ∀ X z : C, act X cs z = act a cs z

/-- A positive equal latency penalty at all three nontrivial sources. -/
def balanced (cs : List C) (k : Nat) : Prop :=
  0 < k ∧ ∀ X : C, X ≠ a → extra X cs = k

theorem sixWitness : a ∉ six ∧ common six ∧ balanced six 2 := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · intro X z; rw [sixAction,sixAction]
  · intro X hx; rw [sixExtra]; simp [hx]

/-- Common permutation implies an additional cost. If each nonzero letter
occurs exactly once, the zero source sends a to the first letter permanently.
Each nonzero source fixes a. Those output permutations cannot agree. -/
theorem shortest (cs : List C) (k : Nat) (ha : a ∉ cs) (hc : common cs)
    (hb : balanced cs k) : 6 ≤ cs.length := by
  have za := (noExtra a cs).mpr ha
  have zb := hb.2 b (by decide)
  have zd := hb.2 d (by decide)
  have ze := hb.2 e (by decide)
  have length : cs.length = 3*k := by have := census cs; omega
  have pos := hb.1
  have notOne : k ≠ 1 := by
    intro hk
    cases cs with
    | nil => simp at length; omega
    | cons c cs =>
      have ne : c ≠ a := fun h => ha (h ▸ List.mem_cons_self)
      have never := hb.2 c ne
      simp only [extra, ite_true, hk] at never
      have rest : extra c cs = 0 := by omega
      have h₁ := fixAbsent c a (c::cs) (Ne.symm ne) za
      have h₂ := fixAbsent a c cs ne rest
      rw [hc c a, act] at h₁
      have h₃ : tau a c a = c := by simp [tau]
      rw [h₃,h₂] at h₁
      exact ne h₁
  omega

def blocks : Nat → List C
  | 0 => []
  | m+1 => six ++ blocks m

theorem actAppend (X : C) (cs ds : List C) (z : C) :
    act X (cs ++ ds) z = act X ds (act X cs z) := by
  induction cs generalizing z with
  | nil => rfl
  | cons c cs ih => simp only [List.cons_append,act,ih]

theorem extraAppend (X : C) (cs ds : List C) :
    extra X (cs ++ ds) = extra X cs + extra X ds := by
  induction cs with
  | nil => simp [extra]
  | cons c cs ih => simp only [List.cons_append,extra,ih,Nat.add_assoc]

theorem blocksAction (m : Nat) (X z : C) : act X (blocks m) z = z := by
  induction m with
  | zero => rfl
  | succ m ih => rw [blocks, actAppend, sixAction, ih]

theorem blocksExtra (m : Nat) (X : C) : extra X (blocks m) = if X = a then 0 else 2*m := by
  induction m with
  | zero => simp [blocks,extra]
  | succ m ih =>
    rw [blocks, extraAppend, sixExtra, ih]
    split <;> omega

theorem blocksLatency (m : Nat) (X : C) :
    latency X (blocks m) = if X = a then 6*m else 8*m := by
  have len : (blocks m).length = 6*m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [blocks,List.length_append,ih]
      have : six.length = 6 := by rfl
      omega
  unfold latency
  rw [len,blocksExtra]
  split <;> omega

theorem blocksSignal (m : Nat) (X : C) (f : Stream) (t : Nat) :
    route X (blocks m) f (t + (if X = a then 0 else 2*m)) = f t := by
  rw [← blocksExtra m X, translated, blocksAction]

/-- Attach each retired label to the corresponding auxiliary cell.
Empty input on either side ends the line. -/
def attach : List C → List C → Stream → Stream
  | x::xs, c::cs, f => attach xs cs (signal x c f)
  | _, _, f => f

theorem attached (cs : List C) (X : C) (f : Stream) :
    attach (retire (a,X) (List.replicate cs.length a)).1 cs f = route X cs f := by
  rw [liveEdge]
  change attach (List.replicate cs.length X) cs f = route X cs f
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons, List.replicate_succ, attach, route, ih]

/-- Initially the source is outside the measured line. Two earlier retirements
ensure the line begins on initially fresh sites. A probe injected on stroke
three (zero-based) reaches link i no earlier than stroke i+3. Its shared
site i+2 was last in a maintenance triple on stroke i+2. -/
theorem separated (i j : Nat) (reach : i+3 ≤ j) :
    i+2 < j ∧ i+2 < j+1 ∧ i+2 < j+2 := by omega

theorem twoEarlier (cs : List C) (X : C) (f : Stream) :
    attach ((retire (a,X) (List.replicate (cs.length+2) a)).1.drop 2) cs f =
      route X cs f := by
  rw [← attached cs X f, liveEdge, liveEdge]
  simp only [List.replicate_succ, List.drop_succ_cons, List.drop_zero]

theorem delivered (m : Nat) (X : C) (f : Stream) (t : Nat) :
    attach ((retire (a,X) (List.replicate ((blocks m).length+2) a)).1.drop 2)
      (blocks m) f (t + (if X = a then 0 else 2*m)) = f t := by
  rw [twoEarlier, blocksSignal]

#print axioms delivered
#print axioms forcedStock
#print axioms liveEdge
#print axioms firstDifference
#print axioms sixWitness
#print axioms shortest
#print axioms blocksLatency
#print axioms blocksSignal

end RetiredPair
