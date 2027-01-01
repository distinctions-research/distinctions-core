module

public import Distinctions.Observer.RenewalLocal
public import Distinctions.Observer.RenewalWindow

@[expose] public section

/-!
# A positive density of exact returns on prepared stock

One cell every 25 sites. Neither phase nor trit needs to be the same
in two different cells. The gate reads the marks rather than an origin.
The rate counts local services per site and completed two-layer cycle.
-/

noncomputable section
namespace Distinctions.Observer.Renewal

def train (v : ℤ → Cell) : Line :=
  (fun i => glyph (v (i / 25)).2 (i % 25).toNat,
   fun i => if i % 25 = 0 then (v (i / 25)).1 else false)

theorem train_reads (v : ℤ → Cell) (n : ℤ) : Reads (train v) (25*n) (v n) := by
  constructor
  · simp only [train]
    rw [show 25*n % 25 = 0 by omega,show 25*n / 25 = n by omega,if_pos rfl]
  intro j hj
  simp only [train]
  by_cases h : j < 25
  · rw [show (25*n+j)/25 = n by omega,show (25*n+j)%25 = j by omega,Int.toNat_natCast]
  · rw [show (25*n+j)%25 = 0 by omega,show j = 25 by omega]
    rfl

theorem start_iff (v : ℤ → Cell) (i : ℤ) : Active (train v).1 i ↔ i % 25 = 0 := by
  have h := train_reads v (i/25)
  constructor
  · intro g
    have hh : Covers (train v).1 i i := ⟨g,le_rfl,by omega⟩
    have := hh.unique (k := i) (l := 25*(i/25)) ⟨h.active,by omega,by omega⟩
    omega
  · intro hi
    exact (show 25*(i/25) = i by omega) ▸ h.active

theorem legal_train (v : ℤ → Cell) : Legal (train v).1 := by
  intro i
  exact (train_reads v (i/25)).2.window (by omega) (by omega)

theorem density (v : ℤ → Cell) (i : ℤ) :
    ∃! k, i ≤ k ∧ k < i+25 ∧ Active (train v).1 k := by
  simp_rw [start_iff]
  refine ⟨25*((i+24)/25),⟨by omega,by omega,by omega⟩,?_⟩
  intro k hk
  omega

theorem layer (v : ℤ → Cell) (f : Law) :
    step f (train v) = train (fun n => f (25*n) (v n)) := by
  let w := fun n => f (25*n) (v n)
  have hit (i : ℤ) : Inside (train v) i (25*(i/25),v (i/25)) :=
    ⟨train_reads _ _,by simp only; omega,by simp only; omega⟩
  apply Prod.ext
  · funext i
    change (put _ _ _).1 = _
    rw [(hit i).put_eq]
    simp only [train,show i-25*(i/25) = i%25 by omega]
  · funext i
    change (put _ _ _).2 = _
    rw [(hit i).put_eq]
    simp only [train,show i = 25*(i/25) ↔ i%25 = 0 by omega]
    split <;> rfl

def drive (s : Tape) := step (fun k => tick (s k))

theorem parallel (b s t : Tape) (v : ℤ → Trit) :
    drive t (drive s (train (fun n => rest (b n) (v n)))) =
      train (fun n => rest (b n ^^ s (25*n)) (v n)) := by
  simp only [drive,layer,two_ticks]

theorem propagate (s : Tape) (v : ℤ → Cell) :
    Legal (drive s (train v)).1 ∧ ∀ i, Active (drive s (train v)).1 i ↔ i % 25 = 0 :=
  ⟨legal_step _ _ (legal_train v),fun i => (locate _ _ i).trans (start_iff v i)⟩

end Distinctions.Observer.Renewal
