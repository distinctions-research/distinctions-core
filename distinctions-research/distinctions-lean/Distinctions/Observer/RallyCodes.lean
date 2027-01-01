module

public import Distinctions.Observer.RallyBlind

@[expose] public section

/-!
# A private choice among several reversible scans

Run one binary shift per bit of a codeword. In the line experiment
each coordinate can choose one of two readings with opposite answers.
On a short ring those two readings always coincide. Hence at most
one codeword can reproduce the line on every coordinate.
-/
namespace Distinctions.Observer.RallyTwin.Codes

variable {w r T n : Nat} {I J : Type}

def parallel (I : Type) (r w : Nat) :
    Protocol (I → Bool) (I → Probe.Tape r) r w where
  choose q window i := (Probe.scan r w).choose (q i) (fun x => window x i)
  update q near i := (Probe.scan r w).update (q i) (fun d => near d i)

def inverse (I : Type) (r w : Nat) : LocalInverse (parallel I r w) r where
  back q near i := (Probe.inverse r w).back (q i) (fun d => near d i)
  undo q f := by
    funext x i
    exact congrFun ((Probe.inverse r w).undo (q i) (fun y => f y i)) x
  redo q f := by
    funext x i
    exact congrFun ((Probe.inverse r w).redo (q i) (fun y => f y i)) x

def project (i : I) (s : (I → Probe.Tape r) × (Int → I → Bool)) :=
  (s.1 i, fun x => s.2 x i)

theorem component (i : I) (w : Nat) (s : (I → Probe.Tape r) × (Int → I → Bool))
    (t : Nat) :
    project i ((parallel I r w).run s t) = (Probe.scan r w).run (project i s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Protocol.run, Protocol.run, ← ih]
    rfl

abbrev Diary (I : Type) (w r T : Nat) :=
  Fin (T+1) → (I → Probe.Tape r) × (Fin w → I → Bool)

def select (i : I) (h : Diary I w r T) : Probe.Diary w r T :=
  fun t => ((h t).1 i,fun x => (h t).2 x i)

theorem isolate (i : I) (w T : Nat) (s : (I → Probe.Tape r) × (Int → I → Bool)) :
    select i ((parallel I r w).diary s T) = (Probe.scan r w).diary (project i s) T := by
  funext t
  unfold select Protocol.diary
  rw [← component]
  rfl

def launch (I : Type) (r T : Nat) (x : Int) (_ : I) := Probe.pulse r T x

def seed (a b : Probe.Plan w r T) (c : I → Bool) (i : I) :=
  if c i then a.start else b.start

theorem unique (hw : 0 < w) (pos : 0 < n) (short : n < w + 2*(T*r))
    (code : J → I → Bool) (inj : ∀ x y, code x = code y → x = y) :
    ∃ q : J → I → Probe.Tape r, ∀ m (z : Fin n → I → Bool),
      let hit := fun j => (parallel I r w).diary (q j,launch I r T) T =
        (parallel I r w).ringDiary pos m (q j,z) T
      ∀ x y, hit x → hit y → x = y := by
  obtain ⟨a,b,ha,hb,hr⟩ := Probe.pair hw pos short
  let q := fun j => seed a b (code j)
  refine ⟨q, ?_⟩
  intro m z hit
  have reads (j : J) (h : hit j) (i : I) :
      code j i = a.read ((Probe.scan r w).ringDiary pos m (a.start,fun l => z l i) T) := by
    unfold hit at h
    rw [unroll] at h
    have e := congrArg (select i) h
    rw [isolate, isolate] at e
    change (Probe.scan r w).diary (seed a b (code j) i,Probe.pulse r T) T =
      (Probe.scan r w).diary (seed a b (code j) i,liftRing pos m (fun l => z l i)) T at e
    rw [← unroll] at e
    unfold seed at e
    cases bit : code j i with
    | false =>
      simp only [bit,Bool.false_eq_true,if_false] at e
      rw [hr, ← e, hb]
    | true =>
      simp only [bit,if_true] at e
      rw [← e, ha]
  intro x y hx hy
  apply inj
  funext i
  exact (reads x hx i).trans (reads y hy i).symm

end Distinctions.Observer.RallyTwin.Codes
