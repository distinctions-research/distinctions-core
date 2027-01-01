module

public import CollisionWave

@[expose] public section

/-!
# A phase-sensitive collision can be invisible to every classical record

Compare two laws, both using exactly the same permutation. The second
changes the sign on simultaneous occupation of the two moving tracks,
after each step. In a finite circuit this is a controlled-Z on each pair.
On our profiles there is at most one occupied pair anywhere. Existence
therefore agrees with the parity of their number. The flag below tracks
the amplitude sign on one basis trajectory. It is not an apparatus bit.
-/

namespace Collision.Wave
open Readout

def Contact (x : State) (i : Int) : Prop :=
  x (i,.east) = true ∧ x (i,.west) = true

theorem contact (d i : Int) (b : Bool) :
    Contact (profile d b) i ↔ b = true ∧ d = 0 ∧ i = 0 := by
  cases b <;> simp [Contact,profile] <;> omega

open Classical in
noncomputable def kick (x : State) : Bool :=
  if ∃ i, Contact x i then true else false

theorem kick_profile (d : Int) (b : Bool) :
    kick (profile d b) = (b && decide (d = 0)) := by
  unfold kick
  split
  · rename_i h
    obtain ⟨i,h⟩ := h
    obtain ⟨rfl,rfl,_⟩ := (contact d i b).mp h
    simp
  · rename_i none
    symm
    cases b with
    | false => rfl
    | true =>
      have ne : d ≠ 0 := fun h => none ⟨0,(contact d 0 true).mpr ⟨rfl,h,rfl⟩⟩
      simp [ne]

noncomputable def scatter (x : State) : Nat → Bool
  | 0 => false
  | t+1 => scatter x t ^^ kick (run (t+1) x)

theorem switched (d : Nat) (hd : 0 < d) (b : Bool) (t : Nat) :
    scatter (profile d b) t = (b && decide (d ≤ t)) := by
  induction t with
  | zero => simp [scatter, Nat.not_le.mpr hd]
  | succ t ih =>
    rw [scatter,ih,trajectory,kick_profile]
    by_cases prev : d ≤ t
    · have now : d ≤ t+1 := by omega
      have ne : (d : Int) - (↑t+1) ≠ 0 := by omega
      simp [prev,now,ne]
    · by_cases now : d ≤ t+1
      · have eq : (d : Int) - (↑t+1) = 0 := by omega
        simp [prev,now,eq]
      · have ne : (d : Int) - (↑t+1) ≠ 0 := by omega
        simp [prev,now,ne]

noncomputable def output (coupled : Bool) (d t : Nat) (a : Int → Prop) :=
  let e := fun b => scatter (profile d b) t
  let sign := if coupled && (e false ^^ e true) then Sign.minus else Sign.plus
  doubled (observe a) (run t (profile d false)) (run t (profile d true)) sign

theorem detect (d : Nat) (hd : 0 < d) (t r : Nat) :
    let a := fun i : Int => -(r : Int) ≤ i ∧ i ≤ (r : Int)
    output false d t a ≠ output true d t a ↔ d ≤ t ∧ t ≤ d+r := by
  dsimp [output]
  simp only [switched d hd false, switched d hd true]
  by_cases past : d ≤ t
  · have win := window d t r
    unfold phase at win
    simpa [past, show d ≤ t+r by omega] using win
  · simp [past]

/-- A spectator holding the branch label outside the observed register
destroys the distinction for every choice of sites and every date. -/
def spectator (x : State) (b : Bool) : Option Cell → Bool
  | none => b
  | some c => x c

def inside (a : Int → Prop) : Option Cell → Prop
  | none => False
  | some c => a c.1

theorem omitted_copy (x y : State) (a : Int → Prop) :
    doubled (inside a) (spectator x false) (spectator y true) .plus =
    doubled (inside a) (spectator x false) (spectator y true) .minus :=
  (untouched_record (i := none) (fun h => h) (by intro h; change false = true at h; contradiction)).1

/-- Adding the two equally weighted signs cancels both cross terms.
The left side is four times the mixed state. -/
theorem mixture (x y : State) (a : Int → Prop) (u v : Basis (observe a)) :
    doubled (observe a) x y .plus u v + doubled (observe a) x y .minus u v =
    2 * (branch (observe a) x u v + branch (observe a) y u v) := by
  simp only [doubled, branch]
  omega

end Collision.Wave
