module

public import CollisionBulk

@[expose] public section

/-!
# The hidden marker and an exact boundary cost

Even the rule with no additional tracks has a static field. Every
bond bit is fixed separately under both motion and the reader.
It exposes a preparation cost. In the one-excitation experiment,
the launch has already selected the bond that will trigger the mixer.
On an interval of stationary marks the same field counts two ends.
-/
namespace Collision.Edge
open Wave Arms Bulk

/-- The channel crossing the bond from either side contributes a bit. -/
def bit (x : State) (i : Int) : Bool :=
  x (i,.mark) ^^ x (i+1,.mark) ^^ x (i+1,.east) ^^ x (i,.west)

theorem static (x : State) (i : Int) : bit (step x) i = bit x i := by
  simp only [bit,step,Int.add_sub_cancel]
  generalize x (i,.mark) = a
  generalize x (i+1,.mark) = b
  generalize x (i,.east) = c
  generalize x (i,.west) = d
  generalize x (i+1,.east) = e
  generalize x (i+1,.west) = f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem along (x : State) (i : Int) (t : Nat) : bit (run t x) i = bit x i := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,static,ih]

theorem read_fixed (x : State) (i j : Int) : bit (flip x j) i = bit x i := by
  unfold bit
  rw [flip_apply, flip_apply, flip_apply, flip_apply]
  simp only
  generalize x (i,.mark) = a
  generalize x (i+1,.mark) = b
  generalize x (i+1,.east) = c
  generalize x (i,.west) = d
  split <;> split <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem required (x : State) (i : Int) (h : ready x i) : bit x i = true := by
  obtain ⟨ne,eq,z,ze,_⟩ := h
  simp [bit,eq,z,ze]
  cases e : x (i,.east) <;> cases w : x (i,.west) <;> simp_all

theorem preselected (x : State) (i : Int) (t : Nat) (h : ready (run t x) i) :
    bit x i = true := by rw [← along x i t]; exact required _ _ h

theorem at_zero (b : Bool) (i : Int) : bit (arm 0 b) i = decide (i = 0) := by
  have m : ∀ j : Int, arm 0 false (j,.mark) = decide (j = 0) := by
    intro j
    rw [Bool.eq_iff_iff]
    simp [arm]
    omega
  have u : ∀ j : Int, arm 0 true (j,.mark) = false := by
    intro j
    simp [arm]
  cases b
  · unfold bit
    rw [m,m]
    simp [arm, Bool.xor_assoc]
  · unfold bit
    rw [u,u]
    simp [arm]

theorem installed (d : Nat) (b : Bool) (i : Int) :
    bit (arm d b) i = decide (i = 0) := by
  induction d with
  | zero => simpa using at_zero b i
  | succ d ih =>
    rw [← static, moves_arm]
    have t : (↑(d+1) : Int)-1 = ↑d := by omega
    rw [t,ih]

theorem edges (n : Nat) (hn : 0 < n) (i : Int) :
    bit (marks n) i = true ↔ i = -1 ∨ i = (n : Int)-1 := by
  have parity (x y : Bool) : (x ^^ y) = true ↔ ¬(x = true ↔ y = true) := by
    cases x <;> cases y <;> simp
  simp [bit,marks,parity]
  omega

theorem vacuum (i : Int) : bit (marks 0) i = false := by
  have z : ∀ j : Int, marks 0 (j,.mark) = false := by
    intro j
    simp [marks]
  unfold bit
  rw [z,z]
  rfl

theorem free_write (n : Nat) (i : Int) : bit (write n) i = decide (i = -1) := by
  induction n with
  | zero =>
    have a := vacuum i
    simp [bit,marks] at a
    simp [bit,write,insertEast,marks,show i+1 = 0 ↔ i = -1 by omega]
    rw [a]
    generalize (decide (0 ≤ i + 1) && decide (i + 1 < 0)) = b
    cases b <;> cases decide (i = -1) <;> rfl
  | succ n ih => rw [← writes, static, ih]

end Collision.Edge
