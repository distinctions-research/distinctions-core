module

public import Distinctions.Observer.RenewalWindow

@[expose] public section

/-!
# A layout that can change between successive encounters

The prefix has gaps 5 and 4. Each following motif has gaps
3,4,4,4 or 4,3,4,4. Its mobile mark can sit at either end of
a pair. The left ends are all multiples of three.
-/

namespace Distinctions.Observer.Renewal.Sweep

def anchor (i : ℤ) : Bool :=
  decide (i%69 ∈ ([0,5,9,16,20,24,31,35,39,46,50,54,61,65] : List ℤ))

def pivot (i : ℤ) : Bool :=
  decide (i%69 ∈ ([12,27,42,57] : List ℤ))

def bit (i : ℤ) (b : Bool) : Bool :=
  anchor i || (pivot i && b) || (pivot (i-1) && !b)

def stable (x : Tape) : Tape := fun i => bit i (x (i/3))

set_option maxHeartbeats 1800000 in
theorem layout : ∀ r : Fin 69,
    (∃ j : Fin 5, anchor (r.val+j.val : ℤ) = true) ∨
    (∃ j : Fin 4, pivot (r.val+j.val : ℤ) = true) := by decide

set_option maxHeartbeats 1800000 in
theorem vacancy : ∀ r : Fin 69,
    ∃ j : Fin 5, ∀ b : Bool, bit (r.val+j.val : ℤ) b = false := by decide

set_option maxHeartbeats 1800000 in
theorem spacing : ∀ r : Fin 69, ∀ a b : Bool, ∀ d : Fin 2,
    bit r.val a = true → bit (r.val+(d.val:ℤ)+1) b = true →
    pivot r.val = true ∧ d.val = 0 ∧ a ≠ b := by decide

theorem phase : ∀ r : Fin 69, pivot r.val = true → (r.val:ℤ)%3 = 0 := by decide

def residue (i : ℤ) : Fin 69 := ⟨(i%69).toNat,by omega⟩

theorem align (i : ℤ) : ((residue i).val:ℤ) = i%69 := by
  dsimp [residue]
  omega

theorem rotate (i j : ℤ) (b : Bool) :
    bit (i%69+j) b = bit (i+j) b := by
  have h : (i%69+j)%69 = (i+j)%69 := by omega
  have g : (i%69+j-1)%69 = (i+j-1)%69 := by omega
  simp only [bit,anchor,pivot,h,g]

theorem clock {i : ℤ} (h : pivot i = true) : i%3 = 0 := by
  have hp := phase (residue i)
  rw [align] at hp
  have := hp (by simpa [pivot] using h)
  omega

theorem cover (i : ℤ) :
    (∃ j : Fin 5, anchor (i+j.val) = true) ∨ (∃ j : Fin 4, pivot (i+j.val) = true) := by
  rcases layout (residue i) with ⟨j,h⟩|⟨j,h⟩
  · left
    refine ⟨j,?_⟩
    rwa [align,anchor,show (i%69+j.val)%69 = (i+j.val)%69 by omega] at h
  · right
    refine ⟨j,?_⟩
    rwa [align,pivot,show (i%69+j.val)%69 = (i+j.val)%69 by omega] at h

theorem blank (i : ℤ) : ∃ j : Fin 5, ∀ b, bit (i+j.val) b = false := by
  obtain ⟨j,h⟩ := vacancy (residue i)
  refine ⟨j,fun b => ?_⟩
  rw [← rotate i _ b,← align]
  exact h b

end Distinctions.Observer.Renewal.Sweep
