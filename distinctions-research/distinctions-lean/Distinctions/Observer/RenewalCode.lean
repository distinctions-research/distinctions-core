module

public import Distinctions.Observer.RenewalDeadline

@[expose] public section

/-!
# Reading the trits in a moving row

A cell has a nine-site prefix and two thirty-site packets. Each
packet has two mobile marks. Exactly three of the four positional
choices are used. Fourteen fixed marks and four mobile marks occupy
the 69 sites, independently of the codeword.
-/

namespace Distinctions.Observer.Renewal.Sweep

def choose (p : Pair) (r : ℤ) : Bool :=
  if r = 4 then decide (p.1 = 0)
  else if r = 9 then decide (p.1 = 1)
  else if r = 14 then decide (p.2 = 0)
  else if r = 19 then decide (p.2 = 1) else false

def word (p : Pair) (i : ℤ) := bit i (choose p (i/3))
def encode (v : ℤ → Cell) : Tape := fun k => choose (v (k/23)).2 (k%23)

theorem read_site (v : ℤ → Cell) (n i : ℤ) (lo : 0 ≤ i) (hi : i < 69) :
    stable (encode v) (69*n+i) = word (v n).2 i := by
  have h : ((69*n+i)/3)/23 = n := by omega
  have g : ((69*n+i)/3)%23 = i/3 := by omega
  have w : (69*n)%69 = 0 := by omega
  unfold stable encode word
  rw [h,g,← rotate (69*n) i,w,zero_add]

def trit (a b : Bool) : Trit := if a then 0 else if b then 1 else 2
def sample (t : Tape) (k : ℤ) : Pair :=
  (trit (t (k+12)) (t (k+27)),trit (t (k+42)) (t (k+57)))

theorem sample_word : ∀ a b : Trit, sample (word (a,b)) 0 = (a,b) := by decide

theorem read_pair (v : ℤ → Cell) (n : ℤ) :
    sample (stable (encode v)) (69*n) = (v n).2 := by
  have e := sample_word (v n).2.1 (v n).2.2
  simp only [sample,zero_add] at e
  unfold sample
  rw [read_site v n 12 (by decide) (by decide),read_site v n 27 (by decide) (by decide),
    read_site v n 42 (by decide) (by decide),read_site v n 57 (by decide) (by decide)]
  exact e

set_option maxHeartbeats 1900000 in
theorem conserved : ∀ a b : Trit, (∑ i : Fin 69, (word (a,b) i.val).toNat) = 18 := by decide

def start (t : Tape) (k : ℤ) : Prop :=
  t k = true ∧ ∀ j : Fin 4, t (k + (j.val+1 : ℕ)) = false

set_option maxHeartbeats 2400000 in
theorem boundary : ∀ a b : Trit, ∀ r : Fin 69,
    (word (a,b) r.val = true ∧
     ∀ j : Fin 4, r.val + (j.val+1) < 69 →
        word (a,b) (r.val+((j.val+1 : ℕ):ℤ)) = false) →
      r.val = 0 ∨ 65 ≤ r.val := by decide

theorem origin (v : ℤ → Cell) (n : ℤ) : start (stable (encode v)) (69*n) := by
  have e := read_site v n 0 (by decide) (by decide)
  rw [add_zero] at e
  refine ⟨e.trans rfl,?_⟩
  intro j
  rw [read_site _ _ _ (by omega) (by omega)]
  fin_cases j <;> rfl

theorem inferred (v : ℤ → Cell) (k : ℤ) :
    start (stable (encode v)) k ↔ k%69 = 0 := by
  let n := k/69
  let r := residue k
  have hk : k = 69*n + r.val := by unfold r n; rw [align]; omega
  constructor
  · rintro ⟨h,g⟩
    have hb := boundary (v n).2.1 (v n).2.2 r
    have he : stable (encode v) k = word (v n).2 r.val := by
      exact hk.symm ▸ read_site v n r.val (by omega) (by omega)
    have h0 := he.symm.trans h
    have hu : ∀ j : Fin 4, r.val + (j.val+1) < 69 →
        word (v n).2 (r.val+((j.val+1 : ℕ):ℤ)) = false := by
      intro j hj
      rw [← read_site v n _ (by omega) (by omega),← add_assoc,← hk]
      exact g j
    rcases hb ⟨h0,hu⟩ with hd|hd
    · omega
    · let j : Fin 4 := ⟨68-r.val,by omega⟩
      have hh := g j
      rw [show k+((j.val+1 : ℕ):ℤ) = 69*(n+1) by dsimp [j]; omega,(origin v _).1] at hh
      contradiction
  · intro h
    exact (show 69*n = k by unfold n; omega) ▸ origin v n

end Distinctions.Observer.Renewal.Sweep
