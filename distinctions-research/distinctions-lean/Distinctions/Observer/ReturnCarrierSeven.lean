module

public import Distinctions.Observer.ReturnCarrierReadout
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-!
# Seven offsets suffice

There are six possible ordered transfers. If a transfer succeeds at
each of seven distinct placements, one transfer repeats. The short
outer contact ensures the sine of the offset difference cannot vanish.
-/

noncomputable section
namespace Distinctions.Observer.ReturnCarrier
open Complex Real Port

deriving instance Fintype for Port

abbrev Directed := {p : Port × Port // p.1 ≠ p.2}

theorem repeated_pair (p : Fin 7 → Directed) :
    ∃ m n : Fin 7, m ≠ n ∧ p m = p n := by
  apply Fintype.exists_ne_map_eq_of_card_lt
  rw [Fintype.card_fin]
  decide

theorem separated {a b t : ℝ} (ht : t < π/2) (ha : a ∈ Set.Icc 0 t) (hb : b ∈ Set.Icc 0 t)
    (hne : a ≠ b) : Real.sin (b-a) ≠ 0 := by
  rcases lt_or_gt_of_ne hne with left | right
  · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith)
      (by linarith [hb.2, ha.1, Real.pi_pos])).ne'
  · rw [show b-a = -(a-b) by ring, Real.sin_neg]
    exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith)
      (by linarith [ha.2, hb.1, Real.pi_pos])).ne'

/-- At each of seven placements, some source and some *different*
destination pass a single binary test. No ordered pair needs to be named
in advance. Every placement then implements the same full-state swap. -/
theorem seven {t h x y : ℝ} (p : Fin 7 → ℝ)
    (inside : 0 ≤ h) (direct : 0 < t+h ∧ t+h < π/2) (leg : 0 ≤ x)
    (placements : ∀ k, p k ∈ Set.Icc 0 t) (distinct : Function.Injective p)
    (success : ∀ k, ∃ i j : Port, i ≠ j ∧ Lit (contact (p k) h (t - p k) x y i.light) j) :
    x = y ∧ t+h = π/6 ∧ (∃ n : ℕ, x = 2*π/3 + n*(2*π)) ∧
    ∀ a : ℝ, contact a h (t-a) x y = I • A := by
  have choices (k : Fin 7) :
      ∃ q : Directed, Lit (contact (p k) h (t - p k) x y q.val.1.light) q.val.2 := by
    obtain ⟨i,j,diff,lit⟩ := success k
    exact ⟨⟨(i,j),diff⟩,lit⟩
  let q := fun k => (choices k).choose
  obtain ⟨m,n,ne,pair⟩ := repeated_pair q
  have test (k : Fin 7) : Lit (contact (p k) h (t - p k) x y (q k).val.1.light)
      (q k).val.2 := (choices k).choose_spec
  have other := test n
  rw [← pair] at other
  obtain ⟨z,hz,one⟩ := column _ _ _ _ _ _ _ (test m)
  obtain ⟨w,_,two⟩ := column _ _ _ _ _ _ _ other
  let d := p n - p m
  have gap : Real.sin d ≠ 0 :=
    separated (by linarith [direct.2] : t < π/2) (placements m) (placements n)
      (fun e => ne (distinct e))
  have short : 0 ≤ p m + (t-p m) := by linarith [(placements m).1, (placements m).2]
  have sum : p m + h + (t-p m) = t+h := by ring
  have range : 0 < p m + h + (t-p m) ∧ p m + h + (t-p m) < π/2 := sum.symm ▸ direct
  have again : contact (p m+d) h (t-p m-d) x y (q m).val.1.light =
      w • (q m).val.2.light := by
    rw [show p m + d = p n by unfold d; ring, show t-p m-d = t-p n by unfold d; ring]
    exact two
  obtain ⟨_,xy,a,⟨j,b⟩,_⟩ := rigidity _ _ (q m).property gap hz short inside range leg one again
  rw [sum] at a
  refine ⟨xy,a,⟨j,b⟩,?_⟩
  intro k
  unfold contact
  rw [← xy, b]
  exact prescribed _ _ _ _ (by linarith)

end Distinctions.Observer.ReturnCarrier
