module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Distinctions.Core.FiniteProbInfo

@[expose] public section

/-!
# Compatibility and the maintenance threshold (Before Observers, §20)

Motzkin–Straus by a finite sequence of mass transfers. The graph statistic
counts both orientations. These are deterministic extrema, separate from
the stochastic lifetime estimates.
-/

noncomputable section
namespace Distinctions.BeforeObservers.Maintenance
open Finset FiniteProbInfo
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

def adj (x y : V) : ℝ := if G.Adj x y then 1 else 0

def row (p : V → ℝ) (x : V) := ∑ y, p y * adj G x y

def form (p q : V → ℝ) := ∑ x, p x * row G q x

def support (P : Law V) := univ.filter fun i => P.mass i ≠ 0

def Clique (s : Finset V) := ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y

def transfer (p : V → ℝ) (x y z : V) :=
  p z + (if z = y then p x else 0) - (if z = x then p x else 0)

theorem transfer_sum (p f : V → ℝ) (x y : V) :
    ∑ z, transfer p x y z * f z = (∑ z, p z * f z) + p x * (f y - f x) := by
  simp only [transfer, sub_mul, add_mul, ite_mul, zero_mul, sum_sub_distrib,
    sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  ring

def move (P : Law V) (x y : V) : Law V where
  mass := transfer P.mass x y
  nonneg z := by
    unfold transfer
    split <;> split <;> first | subst z; linarith [P.nonneg x] | linarith [P.nonneg x, P.nonneg z]
  total := by simpa [P.total] using transfer_sum P.mass (fun _ => 1) x y

theorem form_symm (p q : V → ℝ) : form G p q = form G q p := by
  unfold form row
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  have he : G.Adj x y ↔ G.Adj y x := ⟨fun h => h.symm, fun h => h.symm⟩
  rw [adj, adj, if_congr he rfl rfl]
  ring

theorem move_le (P : Law V) (x y : V) (hn : ¬G.Adj x y)
    (hle : row G P.mass x ≤ row G P.mass y) :
    form G P.mass P.mass ≤ form G (move P x y).mass (move P x y).mass := by
  have hny : ¬G.Adj y x := fun h => hn h.symm
  have hx : row G (move P x y).mass x = row G P.mass x := by
    unfold row
    change (∑ z, transfer P.mass x y z * adj G x z) = _
    rw [transfer_sum P.mass (adj G x)]
    simp [adj, hn]
  have hy : row G (move P x y).mass y = row G P.mass y := by
    unfold row
    change (∑ z, transfer P.mass x y z * adj G y z) = _
    rw [transfer_sum P.mass (adj G y)]
    simp [adj, hny]
  have hM (q : V → ℝ) : form G (move P x y).mass q =
      form G P.mass q + P.mass x * (row G q y - row G q x) :=
    transfer_sum _ _ _ _
  rw [hM, form_symm G P.mass (move P x y).mass, hM, hx, hy]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (P.nonneg x) (sub_nonneg.mpr hle)))
    (le_add_of_nonneg_right (mul_nonneg (P.nonneg x) (sub_nonneg.mpr hle)))

theorem shrink (P : Law V) {x y : V} (hx : x ∈ support P) (hy : y ∈ support P)
    (hne : x ≠ y) : (support (move P x y)).card < (support P).card := by
  refine card_lt_card ⟨?_, fun sub => ?_⟩
  · intro z hz
    by_cases he : z = y
    · exact he.symm ▸ hy
    by_cases h : z = x
    · simp [support, move, transfer, h, hne] at hz
    simpa [support, move, transfer, he, h] using hz
  · have := sub hx
    simp [support, move, transfer, hne] at this

theorem reduce (P : Law V) :
    ∃ Q : Law V, Clique G (support Q) ∧ form G P.mass P.mass ≤ form G Q.mass Q.mass := by
  induction h : (support P).card using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases hcl : Clique G (support P)
    · exact ⟨P, hcl, le_rfl⟩
    unfold Clique at hcl
    push_neg at hcl
    obtain ⟨x, hx, y, hy, hne, hn⟩ := hcl
    rcases le_total (row G P.mass x) (row G P.mass y) with hle | hle
    · obtain ⟨Q, hq, hu⟩ := ih _ ((shrink P hx hy hne).trans_eq h) _ rfl
      exact ⟨Q, hq, (move_le G P x y hn hle).trans hu⟩
    · obtain ⟨Q, hq, hu⟩ := ih _ ((shrink P hy hx hne.symm).trans_eq h) _ rfl
      exact ⟨Q, hq, (move_le G P y x (fun h => hn h.symm) hle).trans hu⟩

theorem clique_value (P : Law V) (h : Clique G (support P)) :
    form G P.mass P.mass = 1 - ∑ i ∈ support P, P.mass i ^ 2 := by
  have hrow (i : V) (hi : i ∈ support P) : row G P.mass i = 1 - P.mass i := by
    calc
      _ = ∑ j, (P.mass j - if i = j then P.mass i else 0) := by
        refine sum_congr rfl fun j _ => ?_
        by_cases he : i = j
        · subst j; simp [adj]
        by_cases hj : P.mass j = 0
        · simp [hj, he]
        simp [adj, he, h i hi j (by simp [support, hj]) he]
      _ = _ := by simp [sum_sub_distrib, P.total]
  have hs : ∑ i ∈ support P, P.mass i = 1 :=
    (sum_filter_of_ne (fun _ _ h => h)).trans P.total
  calc
    _ = ∑ i ∈ support P, (P.mass i - P.mass i^2) := by
      unfold form
      rw [← sum_filter_of_ne (p := fun i => P.mass i ≠ 0) (fun _ _ h => left_ne_zero_of_mul h)]
      exact sum_congr rfl fun i hi => by rw [hrow i hi]; ring
    _ = _ := by rw [sum_sub_distrib, hs]

def uniform (s : Finset V) (hs : s.Nonempty) : Law V where
  mass i := if i ∈ s then (s.card:ℝ)⁻¹ else 0
  nonneg i := by split <;> positivity
  total := by
    have hp : (s.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
    rw [← sum_filter, show univ.filter (· ∈ s) = s by ext; simp, sum_const,
      nsmul_eq_mul, mul_inv_cancel₀ hp]

theorem motzkin_straus {s : Finset V} (hs : s.Nonempty) (hcl : Clique G s)
    (hmax : ∀ t, Clique G t → t.card ≤ s.card) :
    IsGreatest {x | ∃ P : Law V, form G P.mass P.mass = x} (1 - 1 / (s.card:ℝ)) := by
  constructor
  · let P := uniform s hs
    have hp : (s.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
    have he : support P = s := by ext i; by_cases hi : i ∈ s <;> simp [P, support, uniform, hi, hp]
    refine ⟨P, ?_⟩
    rw [clique_value G P (he.symm ▸ hcl), he]
    have hc : ∑ i ∈ s, P.mass i ^ 2 = ∑ _ ∈ s, ((s.card:ℝ)⁻¹)^2 :=
      sum_congr rfl fun i hi => by simp [P, uniform, hi]
    rw [hc, sum_const, nsmul_eq_mul]
    field_simp
    ring
  · rintro _ ⟨P, rfl⟩
    obtain ⟨Q, hq, hle⟩ := reduce G P
    refine hle.trans ?_
    rw [clique_value G Q hq]
    have hsum : ∑ i ∈ support Q, Q.mass i = 1 :=
      (sum_filter_of_ne (fun _ _ h => h)).trans Q.total
    have hc := sum_mul_sq_le_sq_mul_sq (support Q) (fun _ => (1:ℝ)) Q.mass
    simp only [one_mul, hsum, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
    have hcard : ((support Q).card:ℝ) ≤ s.card := by exact_mod_cast hmax _ hq
    have hpos : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
    have hbo := hc.trans (mul_le_mul_of_nonneg_right hcard (sum_nonneg fun _ _ => sq_nonneg _))
    exact sub_le_sub le_rfl ((div_le_iff₀ hpos).mpr (by rw [mul_comm]; exact hbo))


/-- The largest possible total birth-to-death ratio in the continuous
frequency relaxation. It reaches 1 exactly at β(1−1/ω) = 4. -/
theorem maintenance_peak {s : Finset V} (hs : s.Nonempty) (hcl : Clique G s)
    (hmax : ∀ t, Clique G t → t.card ≤ s.card) {β : ℝ} (hb : 0 ≤ β) :
    IsGreatest {r | ∃ P : Law V, ∃ x ∈ Set.Icc (0:ℝ) 1,
        β * (x * (1-x)) * form G P.mass P.mass = r} (β * (1 - 1/(s.card:ℝ)) / 4) := by
  obtain ⟨⟨Q, hq⟩, hu⟩ := motzkin_straus G hs hcl hmax
  constructor
  · refine ⟨Q, 1/2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [hq]
    ring
  rintro _ ⟨P,x,⟨hx,hx'⟩,rfl⟩
  have h₁ : (1:ℝ) ≤ s.card := by exact_mod_cast card_pos.mpr hs
  have hf : 0 ≤ 1 - 1 / (s.card:ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0:ℝ) < s.card)).mpr (by linarith))
  calc
    _ ≤ β * (x * (1-x)) * (1 - 1/(s.card:ℝ)) :=
      mul_le_mul_of_nonneg_left (hu ⟨P, rfl⟩) (mul_nonneg hb (mul_nonneg hx (sub_nonneg.mpr hx')))
    _ ≤ β * (1/4) * (1 - 1/(s.card:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (x - 1/2)]) hb) hf
    _ = _ := by ring

end Distinctions.BeforeObservers.Maintenance
