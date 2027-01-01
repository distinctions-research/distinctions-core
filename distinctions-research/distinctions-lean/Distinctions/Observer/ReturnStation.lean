module

public import Distinctions.Observer.ReturnInfo
public import Distinctions.Observer.ReturnArrow

@[expose] public section

/-!
# One experiment, two launch references

A station records M, its disagreement with the left answer. Its
disagreement with the right answer is M xor D. Thus a single frequency
table supplies both cost bounds. The path distribution and the two
launch references can be different.
-/

noncomputable section
namespace Distinctions.Observer.ReturnArrow
open ReturnPath Finset

variable {I Ω : Type*} [Fintype I] [Fintype Ω] {p : Ω → ℝ}
  {D M N : I → Ω → Bool} {u e v f : ℝ}

def opposite (D M : I → Ω → Bool) (i : I) (x : Ω) := M i x ^^ D i x

theorem Frequencies.reverse (h : Frequencies p D M u e) :
    Frequencies p D (opposite D M) (1/2-u) e := by
  intro g
  unfold opposite
  rw [h (fun d m => g d (m ^^ d))]
  congr 1
  simp [table, Fintype.sum_bool, cell]
  ring

def diff (a b : Bool) : ℝ := if a = b then 0 else 1
def voted (d m : Bool) : ℝ := if d && m then 1 else 0

theorem votes (h : Frequencies p D M u e) :
    ∑ x, p x * ∑ i, voted (D i x) (M i x) = Fintype.card I * u := by
  rw [h voted]
  simp [table,Fintype.sum_bool,cell,voted]

/-- Disagreement with a common answer differs exactly when the reports
differ. Restricting attention to conflicts can only reduce that count. -/
theorem edge_count (hp : ∀ x, 0 ≤ p x) (a : Frequencies p D M u e)
    (b : Frequencies p D N v f) :
    Fintype.card I * (u - v) ≤ ∑ x, p x * ∑ i, diff (M i x) (N i x) := by
  rw [mul_sub, ← votes a, ← votes b, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sub, ← sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (hp x)
  apply sum_le_sum
  intro i _
  cases D i x <;> cases M i x <;> cases N i x <;> norm_num [diff, voted]

theorem neighboring (hk : 0 < Fintype.card I) (hp : ∀ x, 0 ≤ p x)
    (a : Frequencies p D M u e) (b : Frequencies p D N v f) {δ : ℝ}
    (budget : ∑ x, p x * ∑ i, diff (M i x) (N i x) ≤ Fintype.card I * δ) :
    |u-v| ≤ δ := by
  have pos : 0 < (Fintype.card I : ℝ) := by exact_mod_cast hk
  have flip (m n : Bool) : diff m n = diff n m := by simp [diff, eq_comm]
  have rev := edge_count hp b a
  simp_rw [fun i x => flip (N i x) (M i x)] at rev
  have h := le_of_mul_le_mul_left (rev.trans budget) pos
  exact abs_le.mpr ⟨by linarith, le_of_mul_le_mul_left ((edge_count hp a b).trans budget) pos⟩

variable [LinearOrder I]

/-- The input to the connected-population theorem, constructed from
finite classical histories. The two alternate pairings may be unrelated. -/
def from_scans {l r : Ω → ℝ} (hk : 0 < Fintype.card I)
    (hp : ∀ x, 0 ≤ p x) (mp : ∑ x, p x = 1)
    (hl : ∀ x, 0 < l x) (ml : ∑ x, l x = 1)
    (hr : ∀ x, 0 < r x) (mr : ∑ x, r x = 1)
    (forward : Scan l D M) (backward : Scan (I := Iᵒᵈ) r D (opposite D M))
    (hu : u ∈ Set.Icc (0:ℝ) (1/2)) (he : e ∈ Set.Icc (0:ℝ) (1/2))
    (freq : Frequencies p D M u e) : Station where
  u := u
  e := e
  left := cost p l / Fintype.card I
  right := cost p r / Fintype.card I
  lo := hu.1
  hi := hu.2
  nonneg := he.1
  forward := by
    apply (le_div_iff₀ (show 0 < (Fintype.card I : ℝ) by exact_mod_cast hk)).mpr
    rw [mul_comm]
    exact endpoint forward hp hl mp ml hu he freq
  backward := by
    apply (le_div_iff₀ (show 0 < (Fintype.card I : ℝ) by exact_mod_cast hk)).mpr
    rw [mul_comm]
    exact endpoint (I := Iᵒᵈ) backward hp hr mp mr
      ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩ he freq.reverse

end Distinctions.Observer.ReturnArrow
