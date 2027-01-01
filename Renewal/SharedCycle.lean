module

public import SharedStreams

@[expose] public section

/-!
# Period of the complete projected display on a ring

The streams return in N ticks. There could still be an undetected
global complement of all display parities. The sum over one full
circuit rules it out, even for the nonlinear word switch.
-/
namespace SharedCycle
open SharedStreams DateCheck

def forward (v : Line) : Nat → Line
  | 0 => v
  | n+1 => tick (forward v n)

theorem follows (v : Line) (n : Nat) : At v n (forward v n) := by
  induction n with
  | zero => exact At.start
  | succ n ih => exact ih.next

def up (f : Int → Bool) (i : Int) : Nat → Bool
  | 0 => false
  | n+1 => up f i n ^^ f (i+n)

def down (f : Int → Bool) (i : Int) : Nat → Bool
  | 0 => false
  | n+1 => down f i n ^^ f (i-n)

theorem front (f : Int → Bool) (i : Int) (n : Nat) :
    up f i (n+1) = (f i ^^ up f (i+1) n) := by
  induction n with
  | zero => simp [up]
  | succ n ih =>
    rw [up,ih,up,Bool.xor_assoc,show i+((n+1:Nat):Int)=i+1+n by omega]

theorem reversed (f : Int → Bool) (i : Int) (n : Nat) :
    down f i n = up f (i+1-n) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [down,ih,front,show i+1-((n+1:Nat):Int)=i-n by omega,
      show i-(n:Int)+1=i+1-n by omega,Bool.xor_comm]

def Period (f : Int → Bool) (N : Nat) := ∀ i, f (i+N) = f i

theorem periodic_up {f : Int → Bool} {N : Nat} (h : Period f N) (i : Int) (n : Nat) :
    up f (i+N) n = up f i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [up,up,ih,show i+N+n=i+n+N by omega,h]

theorem independent_origin {f : Int → Bool} {N : Nat} (h : Period f N) (i : Int) :
    up f i N = up f 0 N := by
  have step (j : Int) : up f j N = up f (j+1) N := by
    have a := front f j N
    rw [up,h,Bool.xor_comm] at a
    have b := congrArg (fun x => f j ^^ x) a
    change (f j ^^ (f j ^^ up f j N)) = (f j ^^ (f j ^^ up f (j+1) N)) at b
    rwa [inv,inv] at b
  have go (j : Int) (n : Nat) : up f (j+n) N = up f j N := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show j+((n+1:Nat):Int)=j+n+1 by omega,← step,ih]
  by_cases k : 0 ≤ i
  · simpa [Int.toNat_of_nonneg k] using go 0 i.toNat
  · have r := go i (-i).toNat
    rw [show i+((-i).toNat:Int)=0 by omega] at r
    exact r.symm

theorem circuit {f : Int → Bool} {N : Nat} (h : Period f N) (i : Int) :
    down f i N = up f i N := by
  rw [reversed,independent_origin h,independent_origin h i]

theorem swap_tail (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem telescope (v : Line) (i : Int) (n : Nat) :
    (up (A v) i n ^^ up (B v) i n) = (p (v.y (i-1)) ^^ p (v.y (i+n-1))) := by
  induction n with
  | zero => simp [up]
  | succ n ih =>
    rw [up,up,swap_tail,ih,paired,inv]
    rw [show i+((n+1:Nat):Int)-1=i+n by omega]
    simp only [Z,Repair.d,Bool.xor_assoc,inv]


theorem changes (v : Line) (i : Int) :
    p ((tick v).u i) = (p (v.u i) ^^ (A v i ^^ B v i)) := by
  rw [paired,inv]
  exact shift _ _ _

theorem trajectory (v : Line) (i : Int) (n : Nat) :
    p ((forward v n).u i) =
      (p (v.u i) ^^ (down (A v) i n ^^ up (B v) i n)) := by
  induction n with
  | zero => simp [forward,down,up]
  | succ n ih =>
    rw [forward,changes,ih,(travel (follows v n) i).1,(travel (follows v n) i).2,
        down,up,swap_tail (down _ _ _) (A v _),Bool.xor_assoc]

structure Closed (v : Line) (N : Nat) : Prop where
  u : Period (fun i => p (v.u i)) N
  y : Period (fun i => p (v.y i)) N

theorem closed_streams {v : Line} {N : Nat} (h : Closed v N) :
    Period (A v) N ∧ Period (B v) N := by
  have eu : ∀ j, p (v.u (j+N)) = p (v.u j) := h.u
  have ey : ∀ j, p (v.y (j+N)) = p (v.y j) := h.y
  constructor <;> intro i
  · rw [A,A,eu,show i+N-1=i-1+N by omega,ey]
  · rw [B,B,eu,ey]

def display (v : Line) (i : Int) := (p (v.u i),p (v.y i))

theorem full_return {v : Line} {N : Nat} (h : Closed v N) :
    display (forward v N) = display v := by
  have ey : ∀ j, p (v.y (j+N)) = p (v.y j) := h.y
  obtain ⟨a,b⟩ := closed_streams h
  funext i
  have k : p ((forward v N).u i) = p (v.u i) := by
    rw [trajectory,circuit a,telescope,show i+N-1=i-1+N by omega,ey]
    simp
  have q := (travel (follows v N) i).2
  rw [b,B,B,k,Repair.d,Repair.d] at q
  have r := congrArg (fun x => p (v.u i) ^^ x) q
  simp only [inv] at r
  exact Prod.ext k r


theorem indistinguishable {v w : Line} (h : display v = display w) :
    display (tick v) = display (tick w) := by
  have u (i) : p (v.u i) = p (w.u i) := congrArg Prod.fst (congrFun h i)
  have y (i) : p (v.y i) = p (w.y i) := congrArg Prod.snd (congrFun h i)
  funext i
  simp only [display,tick,even,odd,shift,u,y]

theorem recurrence {v : Line} {N : Nat} (h : Closed v N) (n : Nat) :
    display (forward v (N+n)) = display (forward v n) := by
  induction n with
  | zero => exact full_return h
  | succ n ih => exact indistinguishable ih

theorem impossible {v : Line} {N : Nat} (pos : 0 < N) (h : Closed v N)
    (reader : (Int → Bool × Bool) → Nat) :
    ¬ ∀ n, n ≤ N → reader (display (forward v n)) = n := by
  intro works
  have a := works 0 (by omega)
  have b := works N (by omega)
  rw [full_return h] at b
  exact Nat.ne_of_gt pos (b.symm.trans a)

def pulse (N : Nat) : Line :=
  ⟨fun i => (decide (i%(N:Int)=0),false,false,false),
    fun _ => (false,false,false,false)⟩

theorem pulse_closed (N : Nat) : Closed (pulse N) N := by
  constructor <;> intro i <;> simp [pulse,p]

theorem pulse_signal (N : Nat) (i : Int) :
    A (pulse N) i = decide (i%(N:Int)=0) := by
  simp [pulse,p,A,Repair.d]

theorem detected (N n : Nat) (i : Int) :
    A (forward (pulse N) n) i = true ↔ (N:Int) ∣ i-(n:Int) := by
  rw [(travel (follows _ _) _).1,pulse_signal,decide_eq_true_eq,Int.dvd_iff_emod_eq_zero]

theorem distinct {N j k : Nat} (a : j < k) (b : k < N) :
    display (forward (pulse N) j) ≠ display (forward (pulse N) k) := by
  intro h
  have e : A (forward (pulse N) j) k = A (forward (pulse N) k) k := by
    unfold A
    congr 1
    · exact congrArg Prod.snd (congrFun h (k-1))
    · exact congrArg Prod.fst (congrFun h k)
  have on : A (forward (pulse N) k) k = true := (detected _ _ _).mpr (by simp)
  have div := (detected _ _ _).mp (e.trans on)
  have q := Int.le_of_dvd (by omega : 0 < (k:Int)-j) div
  omega



/-! At the halfway point a single conserved parity controls the only
difference from a translation of the original public display. -/

theorem concatenate (f : Int → Bool) (i : Int) (m n : Nat) :
    up f i (m+n) = (up f i m ^^ up f (i+m) n) := by
  induction n with
  | zero => simp [up]
  | succ n ih =>
    rw [← Nat.add_assoc,up,ih,up,Bool.xor_assoc,show i+((m+n:Nat):Int)=i+m+n by omega]

theorem across (v : Line) (i : Int) (n : Nat) :
    p (v.u (i+n)) = (p (v.u i) ^^ (up (A v) (i+1) n ^^ up (B v) i n)) := by
  induction n with
  | zero => simp [up]
  | succ n ih =>
    rw [up,up,swap_tail]
    rw [← Bool.xor_assoc (p (v.u i)),← ih]
    rw [A,B,show i+1+n-1=i+n by omega,show i+1+n=i+((n+1:Nat):Int) by omega]
    unfold Repair.d
    generalize p (v.u (i+↑n)) = a
    generalize p (v.u (i+↑(n+1))) = b
    generalize p (v.y (i+↑n)) = c
    cases a <;> cases b <;> cases c <;> decide

theorem half_even (v : Line) (i : Int) (d : Nat) :
    p ((forward v d).u i) =
      (p (v.u (i+d)) ^^ up (A v) (i+1-d) (d+d)) := by
  rw [trajectory,reversed,across,concatenate,Int.sub_add_cancel]
  generalize p (v.u i) = x
  generalize up (A v) (i+1-d) d = a
  generalize up (A v) (i+1) d = b
  generalize up (B v) i d = c
  cases x <;> cases a <;> cases b <;> cases c <;> decide

def flipPair (z : Bool × Bool) (s : Bool) := (z.1 ^^ s,z.2 ^^ s)

theorem halfway (v : Line) (i : Int) (d : Nat) :
    display (forward v d) i =
      flipPair (display v (i+d)) (up (A v) (i+1-d) (d+d)) := by
  have e := (travel (follows v d) i).2
  simp only [display,flipPair,Prod.mk.injEq,half_even,B,Repair.d] at e ⊢
  generalize p (v.u (i+d)) = a at *
  generalize p (v.y (i+d)) = b at *
  generalize p ((forward v d).y i) = c at *
  generalize up (A v) (i+1-d) (d+d) = f at *
  cases a <;> cases b <;> cases c <;> cases f <;> simp_all


theorem sector {v w : Line} {t : Int} {N : Nat} (h : Closed v N) (r : At v t w) :
    up (A w) 0 N = up (A v) 0 N := by
  have a (n : Nat) : up (A w) 0 n = up (A v) (0-t) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [up,up,ih,(travel r _).1,show 0+(n:Int)-t=0-t+n by omega]
  rw [a,independent_origin (closed_streams h).1]

theorem half_ring {v : Line} {d : Nat} (h : Closed v (d+d)) :
    display (forward v d) = fun i =>
      flipPair (display v (i+d)) (up (A v) 0 (d+d)) := by
  funext i
  rw [halfway,independent_origin (closed_streams h).1]

theorem phase_criterion {v : Line} {d : Nat} (h : Closed v (d+d)) :
    display (forward v d) = (fun i => display v (i+d)) ↔ up (A v) 0 (d+d) = false := by
  rw [half_ring h]
  constructor
  · intro same
    have r := congrArg Prod.fst (congrFun same 0)
    change ((display v (0+d)).1 ^^ up (A v) 0 (d+d)) = (display v (0+d)).1 at r
    generalize (display v (0+d)).1 = x at r
    cases x <;> simp at r <;> exact r
  · intro off
    funext i
    simp [flipPair,off]

end SharedCycle
