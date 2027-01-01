module

public import Distinctions.Probe.Insertions

@[expose] public section

/-! # The fourth-difference condition from rank alone

One Local Probe, Theorem 4, forward reduction. For any fourth difference
the bound is uniform even over unbounded surrounding histories.
-/
noncomputable section
namespace Distinctions.Probe
open Modes Filter Topology

variable {G B : Type*} [Group G]
variable {Q : B → G → ℝ} {R : G} {b : B} {u v t : ℝ} {j : ℤ}

theorem coord_change (h : Coord t j u v) (hr : ∀ x, Rec t (array R Q x)) (c : B) :
    Change R (Q c) j u v := by
  intro a d
  have he := h.2 _ (hr (c,a,d)) 0
  norm_num [array,delta] at he
  simpa only [zpow_one] using he

theorem rate_eq (h : Coord t j u v) (hr : ∀ x, Rec t (array R Q x)) (hd : Q b 1 = 0) :
    rate R (Q b) j = (u^2+t*u*v+v^2) * rate R (Q b) 1 := by
  have hh := h.symmetric_eq (hr (b,1,1))
  simpa [rate,symmetric,array,hd] using hh

theorem rate_nonneg (hb : ∀ b w, Q b w ∈ Set.Icc (0:ℝ) 1) (j : ℤ) :
    0 ≤ rate R (Q b) j := div_nonneg (add_nonneg (hb _ _).1 (hb _ _).1) (by norm_num)

/-- A single context-independent constant works at every even power. -/
theorem rank_four_bound (h : RankFour (array R Q))
    (hb : ∀ b w, Q b w ∈ Set.Icc (0:ℝ) 1) (hd : Q b 1 = 0) (hp : ∃ j, 0 < rate R (Q b) j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℤ) (c : B) (xs : List (G × ℤ × G)) (w : G),
      Menu j xs → xs.length = 4 → |mixed R (Q c) xs w| ≤ C * rate R (Q b) j ^ 2 := by
  obtain ⟨t,ht,hr⟩ := array_frequency h hb hd hp
  have ha : 0 < rate R (Q b) 1 := by
    apply lt_of_le_of_ne (rate_nonneg hb _)
    intro he
    obtain ⟨k,hk⟩ := hp
    obtain ⟨u,v,hk'⟩ := coordinates t k
    rw [rate_eq hk' hr hd, ← he, mul_zero] at hk
    exact lt_irrefl _ hk
  let M := 16 / ((4-t^2)*rate R (Q b) 1)
  have ht' := sub_pos.mpr ht
  have hM : 0 < M := by unfold M; positivity
  refine ⟨16*M^2,by positivity,?_⟩
  intro j c xs w hm hlen
  let q := rate R (Q b) j
  have hq : 0 ≤ q := rate_nonneg hb _
  have hL : 0 ≤ M*q := by positivity
  have hc (k : ℤ) (hk : k = j ∨ k = -j) :
      ∃ u v, Change R (Q c) k u v ∧ |u|+|v| ≤ Real.sqrt (M*q) := by
    obtain ⟨u,v,hu⟩ := coordinates t k
    refine ⟨u,v,coord_change hu hr c,?_⟩
    have hh : q = rate R (Q b) k := by
      rcases hk with rfl|rfl
      · rfl
      · simp [q,rate,mul_neg,add_comm]
    apply (Real.le_sqrt (by positivity) hL).mpr
    rw [hh,rate_eq hu hr hd]
    unfold M
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos ht' ha)]
    linarith only [mul_le_mul_of_nonneg_right (Modes.size (u := u) (v := v) ht) ha.le]
  have hu (z) : |Q c z| ≤ 1 := by rw [abs_of_nonneg (hb _ _).1]; exact (hb _ _).2
  refine (mixed_bound hu (Real.sqrt_nonneg _) hc hm w).trans_eq ?_
  rw [hlen,mul_pow,show (4:ℕ) = 2*2 from rfl,pow_mul (Real.sqrt _),Real.sq_sqrt hL]
  unfold q
  ring

/-- The frames, orientations, histories and output labels can all vary
with the scale. Every choice has normalized fourth difference tending to zero. -/
theorem rank_four_weak (h : RankFour (array R Q))
    (hb : ∀ b w, Q b w ∈ Set.Icc (0:ℝ) 1) (hd : Q b 1 = 0)
    (k : ℕ → ℤ) (hp : ∀ n, 0 < rate R (Q b) (k n))
    (hq : Tendsto (fun n => rate R (Q b) (k n)) atTop (𝓝 0))
    (c : ℕ → B) (xs : ℕ → List (G × ℤ × G)) (w : ℕ → G)
    (hm : ∀ n, Menu (k n) (xs n)) (hl : ∀ n, (xs n).length = 4) :
    Tendsto (fun n => |mixed R (Q (c n)) (xs n) (w n)| / rate R (Q b) (k n)) atTop (𝓝 0) := by
  obtain ⟨C,_,hu⟩ := rank_four_bound h hb hd ⟨_,hp 0⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => C * rate R (Q b) (k n)) atTop (𝓝 0) from
      by simpa using hq.const_mul C) (fun n => div_nonneg (abs_nonneg _) (hp n).le) ?_
  intro n
  exact (div_le_iff₀ (hp n)).mpr (by simpa [pow_two,mul_assoc] using hu _ _ _ (w n) (hm n) (hl n))

end Distinctions.Probe
