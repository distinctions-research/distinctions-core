module

public import Std

@[expose] public section

/-! ReturnHome XV. A dirty trit including arbitrary coherence is restored on
every packet. Handedness is a physical component of the frame. A site holds
two occupied packets. General permutations allow reference correlations. -/
namespace ReturnHome.Renewal

abbrev D := Fin 3
abbrev Triple (T : Type) := T × T × T
abbrev Digits := Triple D
variable {T : Type}

def BA : Triple T → Triple T | (x,y,z) => (y,x,z)
def BC : Triple T → Triple T | (x,y,z) => (x,z,y)

/-- Each branch is a chronological pair of occupied swaps. -/
def R (k : D) (v : Triple T) : Triple T :=
  if k=0 then BA (BA v) else if k=1 then BA (BC v) else BC (BA v)

theorem actions (x y z : T) :
    R 0 (x,y,z) = (x,y,z) ∧ R 1 (x,y,z) = (z,x,y) ∧
    R 2 (x,y,z) = (y,z,x) := ⟨rfl,rfl,rfl⟩

theorem sum_R (i j : D) (v : Triple T) : R i (R j v) = R (i+j) v := by
  have cases3 : ∀ k : D, k=0 ∨ k=1 ∨ k=2 := by decide
  rcases cases3 i with rfl|rfl|rfl <;>
    rcases cases3 j with rfl|rfl|rfl <;> rfl

theorem undo_R (i : D) (v : Triple T) :
    R (-i) (R i v) = v ∧ R i (R (-i) v) = v := by
  rw [sum_R, sum_R, (show ∀ k : D, -k+k=0 by decide),
    (show ∀ k : D, k+ -k=0 by decide)]
  exact ⟨rfl,rfl⟩

def digits (u : Digits) : D := u.1 + u.2.1 + u.2.2

theorem mirror_digits : ∀ u : Digits, digits (BA u) = digits u := by
  simp only [Prod.forall]
  decide

theorem cyclic_digits : ∀ (k : D) (u : Digits), digits (R k u) = digits u := by
  simp only [Prod.forall]
  decide

theorem mirror_R (i : D) (v : Triple T) :
    BA (R i v) = R (-i) (BA v) := by
  rcases (show ∀ k : D, k=0 ∨ k=1 ∨ k=2 by decide) i with rfl|rfl|rfl <;> rfl

theorem cyclic_R (i j : D) (v : Triple T) :
    R i (R j v) = R j (R i v) := by
  rw [sum_R, sum_R, (show ∀ a b : D, a+b=b+a by decide)]

def sign (h : Bool) (i : D) : D := if h then -i else i
def power (h : Bool) (u : Digits) : D := sign h (1 + digits u)

theorem flip_sign : ∀ (h : Bool) (i : D), sign (!h) i = -sign h i := by decide

theorem flip_power (h : Bool) (u : Digits) :
    power (!h) (BA u) = -power h u := by
  rw [power, mirror_digits, flip_sign]
  rfl

/-- Each digit is touched separately. Restore in the reverse order. -/
def borrow (r : D) (u : Digits) : D := r - u.1 - u.2.1 - u.2.2
def repay (s : D) (u : Digits) : D := s + u.2.2 + u.2.1 + u.1

theorem borrow_spec :
    ∀ (r : D) (u : Digits), borrow r u = r - digits u ∧
     repay (borrow r u) u = r ∧ borrow (repay r u) u = r := by
  simp only [Prod.forall]
  decide

theorem phase_diff : ∀ (h : Bool) (r m : D),
    -sign h (r-m) + sign h (1+r) = sign h (1+m) := by decide

def echo (h : Bool) (u : Digits) (r : D) (x : Triple T) : D × Triple T :=
  let y := R (sign h (1+r)) x
  let s := borrow r u
  let z := R (-sign h s) y
  (repay s u,z)

theorem echo_exact (h : Bool) (u : Digits) (r : D) (x : Triple T) :
    echo h u r x = (r, R (power h u) x) := by
  unfold echo
  dsimp only
  rw [(borrow_spec r u).2.1, (borrow_spec r u).1, sum_R, phase_diff]
  rfl

theorem echo_mirror (h : Bool) (u : Digits) (r : D) (x : Triple T) :
    echo (!h) (BA u) r (BA x) = (r, BA (echo h u r x).2) := by
  rw [echo_exact, echo_exact, flip_power]
  exact congrArg (fun w => (r,w)) (mirror_R (power h u) x).symm

theorem echo_cyclic (h : Bool) (u : Digits) (r k : D) (x : Triple T) :
    echo h (R k u) r (R k x) = (r, R k (echo h u r x).2) := by
  rw [echo_exact, echo_exact, power, cyclic_digits, cyclic_R]
  rfl

structure Packet (T : Type) where
  u : Digits
  r : D
  x : Triple T

structure Gate (P : Type) where
  f : P → P
  g : P → P
  gf : ∀ p, g (f p) = p
  fg : ∀ p, f (g p) = p

def W (h : Bool) : Gate (Packet T) where
  f p := ⟨p.u,(echo h p.u p.r p.x).1,(echo h p.u p.r p.x).2⟩
  g p := ⟨p.u,p.r,R (-power h p.u) p.x⟩
  gf p := by simp only [echo_exact,(undo_R _ _).1]
  fg p := by simp only [echo_exact,(undo_R _ _).2]

theorem W_exact (h : Bool) (p : Packet T) :
    (W h).f p = ⟨p.u,p.r,R (power h p.u) p.x⟩ := by
  simp only [W,echo_exact]

def Packet.mirror (p : Packet T) : Packet T := ⟨BA p.u,p.r,BA p.x⟩

theorem W_mirror (h : Bool) (p : Packet T) :
    (W (!h)).f p.mirror = ((W h).f p).mirror := by
  simp only [W_exact,Packet.mirror,flip_power,mirror_R]

/-- No separability between r, x, u or a spectator z is required. -/
theorem W_coeff {K Z : Type} (h : Bool) (ψ : Packet T → Z → K)
    (u : Digits) (r s : D) (x : Triple T) (z : Z) :
    ψ ((W h).g ⟨u,r,x⟩) z = ψ ⟨u,r,((W h).g ⟨u,s,x⟩).x⟩ z := rfl


variable {P : Type}
abbrev Site (P : Type) := P × P
abbrev Tape (P : Type) := Nat → Site P

def opening (l r : Site P) : Site P × Site P := ((r.2,l.1),(l.2,r.1))
def closing (l r : Site P) : Site P × Site P := ((l.2,r.1),(r.2,l.1))

theorem open_close (l r : Site P) :
    closing (opening l r).1 (opening l r).2 = (l,r) ∧
    opening (closing l r).1 (closing l r).2 = (l,r) := ⟨rfl,rfl⟩

theorem open_symmetric (l r : Site P) : opening r l = (opening l r).swap := rfl

def direct (G : Gate P) : Gate (Site P) where
  f a := (G.f a.1,a.2)
  g a := (G.g a.1,a.2)
  gf a := by simp only [G.gf]
  fg a := by simp only [G.fg]

/-- Work triple of p controlled by the ternary registers of y. -/
def joint (h : Bool) : Gate (Site (Packet T)) where
  f a := (⟨a.1.u,a.1.r,R (power h a.2.u) a.1.x⟩,a.2)
  g a := (⟨a.1.u,a.1.r,R (-power h a.2.u) a.1.x⟩,a.2)
  gf a := by simp only [(undo_R _ _).1]
  fg a := by simp only [(undo_R _ _).2]

theorem joint_echo (h : Bool) (p y : Packet T) :
    (joint h).f (p,y) =
      (⟨p.u,(echo h y.u p.r p.x).1,(echo h y.u p.r p.x).2⟩,y) := by
  simp only [joint,echo_exact]

theorem joint_mirror (h : Bool) (p y : Packet T) :
    (joint (!h)).f (p.mirror,y.mirror) =
    (((joint h).f (p,y)).1.mirror,((joint h).f (p,y)).2.mirror) := by
  simp only [joint,Packet.mirror,flip_power,mirror_R]

/-- Order positions radially from the opening on either arm. -/
def outward (K : Gate (Site P)) (tip next : Site P) : Site P × Site P :=
  (K.f (tip.1,next.2),(tip.2,next.1))

def inward (K : Gate (Site P)) (done tip : Site P) : Site P × Site P :=
  (((K.g done).1,tip.1),(tip.2,(K.g done).2))

theorem outward_inward (K : Gate (Site P)) (a b : Site P) :
    inward K (outward K a b).1 (outward K a b).2 = (a,b) ∧
    outward K (inward K a b).1 (inward K a b).2 = (a,b) := by
  simp only [outward,inward,K.gf,K.fg,true_and]

theorem coefficient {J Z : Type} (K : Gate (Site P)) (ψ : Site P × Site P → Z → J)
    (a b : Site P) (z : Z) :
    ψ (inward K (outward K a b).1 (outward K a b).2) z = ψ (a,b) z := by
  rw [(outward_inward K a b).1]

/-- The opening sites are 0,1 in physical coordinates. Right tape index 0
means physical 1. The seed is the y on the opposite opening site. -/
def previous (seed : P) (s : Tape P) : Nat → P
  | 0 => seed
  | i+1 => (s i).1

def active (seed : P) (s : Tape P) (i : Nat) : Site P :=
  (previous seed s i, (s i).1)

def settled (K : Gate (Site P)) (seed : P) (s : Tape P) (i : Nat) : Site P :=
  K.f (previous seed s i,(s (i+1)).2)

def normal (K : Gate (Site P)) (seed : P) (s : Tape P) (d : Nat) : Tape P := fun i =>
  if i < d then settled K seed s i else if i = d then active seed s i else s i

theorem seed_at_open (l r : Tape P) :
    opening (l 0) (r 0) = (active (r 0).2 l 0,active (l 0).2 r 0) := rfl

theorem single (K : Gate (Site P)) (seed : P) (s : Tape P) (i : Nat) :
    outward K (active seed s i) (s (i+1)) =
    (settled K seed s i,active seed s (i+1)) := rfl

theorem reverse_single (K : Gate (Site P)) (seed : P) (s : Tape P) (i : Nat) :
    inward K (settled K seed s i) (active seed s (i+1)) =
    (active seed s i,s (i+1)) := by
  exact (outward_inward K (active seed s i) (s (i+1))).1

def edit (F : Site P → Site P → Site P × Site P) (d : Nat) (s : Tape P) : Tape P :=
  let pair := F (s d) (s (d+1))
  fun i => if i=d then pair.1 else if i=d+1 then pair.2 else s i

theorem elsewhere (K : Gate (Site P)) (seed : P) (s : Tape P) (d i : Nat)
    (hi : i ≠ d) (hj : i ≠ d+1) :
    normal K seed s d i = normal K seed s (d+1) i := by
  unfold normal
  by_cases h : i < d
  · simp [h,show i < d+1 by omega]
  · simp [h,hi,hj,show ¬i < d+1 by omega]

theorem advance (K : Gate (Site P)) (seed : P) (s : Tape P) (d : Nat) :
    edit (outward K) d (normal K seed s d) = normal K seed s (d+1) := by
  funext i
  by_cases hi : i=d
  · subst i
    simp [edit,normal,single,show ¬d+1 < d by omega]
  by_cases hj : i=d+1
  · subst i
    simp [edit,normal,single,show ¬d+1 < d by omega]
  simp only [edit,hi,hj,ite_false,elsewhere K seed s d i hi hj]

theorem retreat (K : Gate (Site P)) (seed : P) (s : Tape P) (d : Nat) :
    edit (inward K) d (normal K seed s (d+1)) = normal K seed s d := by
  funext i
  by_cases hi : i=d
  · subst i
    simp [edit,normal,reverse_single]
  by_cases hj : i=d+1
  · subst i
    simp [edit,normal,reverse_single,show ¬d+1 < d by omega]
  simp only [edit,hi,hj,ite_false,elsewhere K seed s d i hi hj]

/-- Any finite tip walk. Other-arm moves or spent-tag moves may idle. -/
inductive Path (K : Gate (Site P)) (seed : P) (s : Tape P) : Nat → Tape P → Prop where
  | start : Path K seed s 0 (fun i => if i=0 then active seed s 0 else s i)
  | right {d v} : Path K seed s d v → Path K seed s (d+1) (edit (outward K) d v)
  | left {d v} : Path K seed s (d+1) v → Path K seed s d (edit (inward K) d v)
  | idle {d v} : Path K seed s d v → Path K seed s d v

theorem any_path (K : Gate (Site P)) (seed : P) (s : Tape P) (d : Nat) (v : Tape P)
    (h : Path K seed s d v) : v = normal K seed s d := by
  induction h with
  | start =>
    funext i
    cases i <;> simp [normal]
  | right _ ih => rw [ih,advance]
  | left _ ih => rw [ih,retreat]
  | idle _ ih => exact ih

theorem delivered (K : Gate (Site P)) (seed : P) (s : Tape P) (d : Nat) (v : Tape P)
    (h : Path K seed s d v) (i : Nat) (hi : i < d) :
    v i = K.f (previous seed s i, (s (i+1)).2) := by
  rw [any_path K seed s d v h,normal,ite_eq_left hi]
  rfl

theorem displaced (K : Gate (Site P)) (seed : P) (s : Tape P) (d : Nat) (v : Tape P)
    (h : Path K seed s d v) (i : Nat) (hi : i < d) :
    v i = match i with
      | 0 => K.f (seed,(s 1).2)
      | j+1 => K.f ((s j).1,(s (j+2)).2) := by
  rw [delivered K seed s d v h i hi]
  cases i <;> rfl


/-- Once both arms retract, the inverse opening recovers both original tapes.
The two directions may apply different reversible work maps. -/
def rejoin (l r : Tape P) : Tape P × Tape P :=
  (fun i => if i=0 then (closing (l 0) (r 0)).1 else l i,
   fun i => if i=0 then (closing (l 0) (r 0)).2 else r i)

theorem closed_pair (K J : Gate (Site P)) (l r u v : Tape P)
    (hl : Path K (r 0).2 l 0 u) (hr : Path J (l 0).2 r 0 v) :
    rejoin u v = (l,r) := by
  rw [any_path K _ _ 0 _ hl, any_path J _ _ 0 _ hr]
  apply Prod.ext <;> funext i <;> cases i <;> simp [rejoin,normal,closing,active,previous]

/-- Changing only the initial site i cannot affect either output there after
the head passes. The independently supplied seed comes from the other arm. -/
theorem no_self (K : Gate (Site P)) (seed : P) (s t : Tape P)
    (d e : Nat) (v w : Tape P)
    (h : Path K seed s d v) (g : Path K seed t e w)
    (i : Nat) (hi : i < d) (hj : i < e) (same : ∀ j, j ≠ i → s j = t j) :
    v i = w i := by
  rw [delivered K _ _ _ _ h i hi, delivered K _ _ _ _ g i hj,
    same (i+1) (by omega)]
  cases i with
  | zero => rfl
  | succ j => rw [previous, previous, same j (by omega)]

#print axioms actions
#print axioms sum_R
#print axioms undo_R
#print axioms mirror_digits
#print axioms cyclic_digits
#print axioms mirror_R
#print axioms cyclic_R
#print axioms flip_sign
#print axioms flip_power
#print axioms borrow_spec
#print axioms phase_diff
#print axioms echo_exact
#print axioms echo_mirror
#print axioms echo_cyclic
#print axioms W_exact
#print axioms W_mirror
#print axioms W_coeff
#print axioms open_close
#print axioms open_symmetric
#print axioms joint_echo
#print axioms joint_mirror
#print axioms outward_inward
#print axioms coefficient
#print axioms seed_at_open
#print axioms single
#print axioms reverse_single
#print axioms elsewhere
#print axioms advance
#print axioms retreat
#print axioms any_path
#print axioms delivered
#print axioms displaced
#print axioms closed_pair
#print axioms no_self
end ReturnHome.Renewal
