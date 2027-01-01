module

public import Std

@[expose] public section

/-!
# A translated fourfold box packet

The third backward difference is exactly four disjoint constant blocks.
This controls dispersion near the two inflection points of the cycle.
-/
namespace Packet

def rect (w : Nat) (k : Int) : Int := if 0 ≤ k ∧ k < w then 1 else 0
def spread (f : Int → Int) (k : Int) : Nat → Int
  | 0 => 0
  | n+1 => spread f k n + f (k-n)
def smooth (w : Nat) (f : Int → Int) (k : Int) := spread f k w
def shape (w : Nat) := smooth w (smooth w (smooth w (rect w)))
def diff (f : Int → Int) (k : Int) := f k - f (k-1)

theorem telescope (w : Nat) (f : Int → Int) (k : Int) :
    diff (smooth w f) k = f k - f (k-w) := by
  unfold diff smooth
  induction w with
  | zero => simp [spread]
  | succ w ih =>
    rw [spread,spread,Int.natCast_succ,show k-1-w=k-((w:Int)+1) by omega]
    omega

theorem second (w : Nat) (f : Int → Int) (k : Int) :
    diff (diff (smooth w (smooth w f))) k =
      f k - 2*f (k-w) + f (k-2*w) := by
  rw [diff,telescope,telescope,show k-1-w=k-w-1 by omega]
  have a := telescope w f k
  have b := telescope w f (k-w)
  unfold diff at a b
  rw [show k-w-w=k-2*w by omega] at b
  omega

theorem third (w : Nat) (k : Int) :
    diff (diff (diff (shape w))) k =
      rect w k - 3*rect w (k-w) + 3*rect w (k-2*w) - rect w (k-3*w) := by
  rw [shape,diff,second,second,show k-1-w=k-w-1 by omega,show k-1-2*w=k-2*w-1 by omega]
  have a := telescope w (rect w) k
  have b := telescope w (rect w) (k-w)
  have c := telescope w (rect w) (k-2*w)
  unfold diff at a b c
  rw [show k-w-w=k-2*w by omega] at b
  rw [show k-2*w-w=k-3*w by omega] at c
  omega


def vanishes (f : Int → Int) (r : Int) := ∀ k, k < 0 ∨ r ≤ k → f k = 0

theorem outside (w : Nat) (f : Int → Int) {r : Int} (hf : vanishes f r) :
    vanishes (smooth w f) (r+w) := by
  intro k t
  unfold smooth
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [spread,hf (k-w) (by omega),ih (by omega)];rfl

theorem support (w : Nat) : vanishes (shape w) (4*w) := by
  have h : vanishes (rect w) w := by
    intro k d;unfold rect;split <;> omega
  rw [show 4*(w:Int)=(w:Int)+w+w+w by omega]
  exact outside w _ (outside w _ (outside w _ h))

def energy (w : Nat) (k : Int) :=
  let v := diff (diff (diff (shape w))) k
  v*v

theorem blocks (w : Nat) (k : Int) :
    energy w k = rect w k + 9*rect w (k-w) + 9*rect w (k-2*w) + rect w (k-3*w) := by
  unfold energy
  rw [third]
  simp only [rect]
  repeat' first | omega | split

def total (f : Int → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n + f n

def cut (w : Nat) (x : Int) := min (max x 0) (w:Int)

theorem piece (w : Nat) (x : Int) :
    cut w (x+1) = cut w x + rect w x := by
  unfold cut rect; split <;> omega

theorem block_sum (w n : Nat) :
    total (energy w) n =
      cut w n + 9*cut w (n-w) + 9*cut w (n-2*w) + cut w (n-3*w) := by
  induction n with
  | zero =>
    rw [total]
    have z (x : Int) (h : x ≤ 0) : cut w x = 0 := by unfold cut;omega
    rw [z _ (by omega),z _ (by omega),z _ (by omega),z _ (by omega)];rfl
  | succ n ih =>
    rw [total,blocks,ih,Int.natCast_succ,
        show (n:Int)+1-w=n-w+1 by omega,
        show (n:Int)+1-2*w=n-2*w+1 by omega,
        show (n:Int)+1-3*w=n-3*w+1 by omega,
        piece,piece,piece,piece]
    omega

theorem norm_squared (w : Nat) : total (energy w) (4*w) = 20*w := by
  rw [block_sum]
  have top (x : Int) (h : (w:Int) ≤ x) : cut w x = w := by unfold cut; omega
  rw [top _ (by omega),top _ (by omega),top _ (by omega),top _ (by omega)]
  omega

end Packet
