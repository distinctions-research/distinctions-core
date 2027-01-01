module

public import Distinctions.Observer.RenewalCode

@[expose] public section

/-!
# A rule on the marks and the resident ports

The update sees the current lower color at the beginning of the
block. It never reads the crossing date. A candidate can be found
by searching left at most 68 sites. The rule below is specified on
the prepared rows. Its inverse on these rows uses the same switch
in reverse order. Other inputs carry no promise.
-/

noncomputable section
namespace Distinctions.Observer.Renewal.Sweep
open Classical

def row (v : ℤ → Cell) : Line :=
  (stable (encode v),fun i => if i%69 = 0 then (v (i/69)).1 else false)

def loadCell (x : Line) (k : ℤ) : Cell := (x.2 k,sample x.1 k)

theorem read_row (v : ℤ → Cell) (n : ℤ) : loadCell (row v) (69*n) = v n := by
  unfold loadCell row
  simp only [show 69*n%69 = 0 by omega,if_true,show 69*n/69 = n by omega,read_pair]

def covers (t : Tape) (i k : ℤ) := start t k ∧ k ≤ i ∧ i < k+69

theorem locate (v : ℤ → Cell) (i k : ℤ) :
    covers (row v).1 i k ↔ k = 69*(i/69) := by
  unfold covers row
  simp only [inferred]
  omega

def applyAt (f : Law) (x : Line) (i : ℤ) : Bool × Bool :=
  if h : ∃ k, covers x.1 i k then
    let k := h.choose
    let c := f k (loadCell x k)
    (word c.2 (i-k), if i = k then c.1 else x.2 i)
  else (x.1 i,x.2 i)

def update (f : Law) (x : Line) : Line :=
  (fun i => (applyAt f x i).1,fun i => (applyAt f x i).2)

theorem update_row (v : ℤ → Cell) (f : Law) :
    update f (row v) = row (fun n => f (69*n) (v n)) := by
  let w := fun n => f (69*n) (v n)
  have eq (i : ℤ) : applyAt f (row v) i = ((row w).1 i,(row w).2 i) := by
    have h : ∃ k, covers (row v).1 i k := ⟨_,(locate v i _).mpr rfl⟩
    have hk := (locate v i _).mp h.choose_spec
    rw [applyAt,dif_pos h]
    simp only [hk,read_row]
    apply Prod.ext
    · have ht := read_site w (i/69) (i-69*(i/69)) (by omega) (by omega)
      rw [show 69*(i/69)+(i-69*(i/69)) = i by omega] at ht
      exact ht.symm
    · simp only [row,show i = 69*(i/69) ↔ i%69 = 0 by omega]
      split <;> rfl
  exact Prod.ext (funext fun i => congrArg Prod.fst (eq i))
    (funext fun i => congrArg Prod.snd (eq i))

/-- The second input is a tape of local encounter colors, the third
a field of whole-packet switches supplied by the experiment. -/
def event (colors switches : Tape) : Law :=
  fun k c => if colors k then c else tick (switches k) c

def undo (colors switches : Tape) : Law :=
  fun k c => if colors k then c else pulse (trade (switches k) c)

theorem undo_row (u s : Tape) (v : ℤ → Cell) :
    update (undo u s) (update (event u s) (row v)) = row v ∧
    update (event u s) (update (undo u s) (row v)) = row v := by
  simp only [update_row]
  constructor <;> apply congrArg row <;> funext n <;>
    simp only [event,undo,tick] <;> split
  · rfl
  · rw [trade_twice _ _,pulse_twice _]
  · rfl
  · rw [pulse_twice _,trade_twice _ _]

end Distinctions.Observer.Renewal.Sweep
