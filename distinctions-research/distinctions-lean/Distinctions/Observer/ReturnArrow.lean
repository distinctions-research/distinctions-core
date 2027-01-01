module

public import Distinctions.Observer.ReturnGap
public import Distinctions.Observer.ReturnSigns

@[expose] public section

/-!
# From a local information bound to a common direction

Costs are measured in bits per test. A positive sign selects the left
endpoint. Interchanging the endpoints complements the preference within
the half of all tests where the two acceptable answers differ.
-/

noncomputable section
namespace Distinctions.Observer.ReturnArrow
open Set

structure Station where
  u : ℝ
  e : ℝ
  left : ℝ
  right : ℝ
  lo : 0 ≤ u
  hi : u ≤ 1/2
  nonneg : 0 ≤ e
  forward : price u e ≤ left
  backward : price (1/2-u) e ≤ right

def Station.reverse (s : Station) : Station where
  u := 1/2 - s.u
  e := s.e
  left := s.right
  right := s.left
  lo := sub_nonneg.mpr s.hi
  hi := sub_le_self _ s.lo
  nonneg := s.nonneg
  forward := s.backward
  backward := by simpa using s.forward

def Station.orient (s : Station) (side : Bool) := if side then s else s.reverse

/-- The chosen end also determines a quantitative lower bound on the
change in cost. Turning this into heat requires a separate balance law. -/
def Direction (s : Station) (b ε c : ℝ) : Prop :=
  s.left ≤ c ∧ s.u ≤ b ∧
  price (1/2-b) ε - c ≤ s.right - s.left ∧ c < s.right

variable {b ε c δ : ℝ}

theorem margin (he : 0 ≤ ε) (hb : ε ≤ b) (half : b < 1/4) (eq : price b ε = c) :
    0 < price (1/2-b) ε - c := by
  rw [← eq]
  exact sub_pos.mpr (rising he hb (by linarith) (by linarith))

theorem one_end (s : Station) (err : s.e ≤ ε) (hb : ε ≤ b)
    (half : b < 1/4) (eq : price b ε = c) (low : s.left ≤ c) : Direction s b ε c := by
  have he := s.nonneg.trans err
  have pref : s.u ≤ b := by
    by_contra! lt
    have strict := rising he hb lt s.hi
    have big := envelope s.nonneg err (hb.trans lt.le) le_rfl s.hi
    exact (not_le.mpr strict) (big.trans (s.forward.trans (low.trans_eq eq.symm)))
  have gap := (envelope s.nonneg err (show ε ≤ 1/2-b by linarith)
    (sub_le_sub_left pref (1/2)) (sub_le_self _ s.lo)).trans s.backward
  exact ⟨low, pref, sub_le_sub gap low, (sub_pos.mp (margin he hb half eq)).trans_le gap⟩

/-- Below threshold, edge disagreement cannot bridge the two preference
intervals. Propagating along any chain chooses one direction globally. -/
theorem alignment {V : Type*} (s : V → Station) (link : V → V → Prop)
    (connected : ∀ i j, ReturnSigns.Chain link i j)
    (edge : ∀ i j, link i j → |(s i).u - (s j).u| ≤ δ)
    (hd : 0 ≤ δ) (he : 0 ≤ ε) (ha : ε < 1/4 - δ/2)
    (hc : 0 ≤ c) (cut : c < price (1/4 - δ/2) ε)
    (error : ∀ i, (s i).e ≤ ε) (budget : ∀ i, min (s i).left (s i).right ≤ c)
    (base : V) :
    ∃ b side, b ∈ Ico ε (1/4 - δ/2) ∧ price b ε = c ∧
      0 < price (1/2-b) ε - c ∧ ∀ i, Direction ((s i).orient side) b ε c := by
  obtain ⟨b,⟨⟨h₁,h₂⟩,eq⟩,_⟩ := threshold he ha (by linarith) hc cut
  have half : b < 1/4 := by linarith
  let pick := fun i => decide ((s i).left ≤ c)
  have win (i) : Direction ((s i).orient (pick i)) b ε c := by
    apply one_end _ _ h₁ half eq
    · unfold Station.orient pick
      by_cases h : (s i).left ≤ c
      · simp [h]
      · have t := (min_le_iff.mp (budget i)).resolve_left h
        simpa [h,Station.reverse] using t
    · unfold Station.orient
      split <;> exact error i
  have fit (i j) (ij : link i j) : pick i = pick j := by
    have hi := (win i).2.1
    have hj := (win j).2.1
    obtain ⟨up,down⟩ := abs_le.mp (edge i j ij)
    cases ei : pick i <;> cases ej : pick j <;> try rfl
    all_goals
      simp only [ei,ej,Station.orient,Station.reverse,Bool.false_eq_true,if_false,if_true] at hi hj
      linarith
  refine ⟨b,pick base,⟨h₁,h₂⟩,eq,margin he h₁ half eq,fun i => ?_⟩
  rw [ReturnSigns.alignment pick fit connected base i]
  exact win i

/-- A donor with a bounded budget limits the test count even at one
station. The costs here are totals after rescaling by the test count. -/
theorem finite_donor (s : Station) (he : s.e ≤ ε) (ha : ε ≤ 1/4)
    (K C E : ℝ) (hk : 0 ≤ K) (budget : K * min s.left s.right ≤ C)
    (energy : K * |s.left - s.right| ≤ E) :
    K * price (1/4) ε ≤ C + E := by
  have big : price (1/4) ε ≤ max s.left s.right := by
    rcases le_total (1/4) s.u with h|h
    · exact le_max_of_le_left ((envelope s.nonneg he ha h s.hi).trans s.forward)
    · exact le_max_of_le_right ((envelope s.nonneg he ha (by linarith)
        (sub_le_self (1/2) s.lo)).trans s.backward)
  have eq : max s.left s.right = min s.left s.right + |s.left - s.right| := by
    rcases le_total s.left s.right with h|h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [eq] at big
  exact (mul_le_mul_of_nonneg_left big hk).trans (by rw [mul_add]; exact add_le_add budget energy)

end Distinctions.Observer.ReturnArrow
