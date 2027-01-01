module

public import Distinctions.Probe.EvenPowers

@[expose] public section

/-! # All-context insertion bounds, One Local Probe §§22B–C

The distinguished coordinate is the total click probability. It may be
adjoined as a linear combination of the resolved coordinates.
-/
noncomputable section
namespace Distinctions.Probe
open Modes Filter Topology
variable {G B : Type*} [Group G]

def array (R : G) (Q : B → G → ℝ) (x : B × G × G) (j : ℤ) :=
  Q x.1 (x.2.1 * R^j * x.2.2)

def rate (R : G) (P : G → ℝ) (j : ℤ) := (P (R^(2*j)) + P (R^(-(2*j)))) / 2

/-- A switch contains two fixed contexts and an optional even power.
Taking the contexts to be g and its inverse gives a framed pulse. -/
def mixed (R : G) (P : G → ℝ) : List (G × ℤ × G) → G → ℝ
  | [], w => P w
  | (a,j,b)::xs, w =>
    mixed R P xs (w * (a * R^(2*j) * b)) - mixed R P xs (w * (a*b))

def Change (R : G) (P : G → ℝ) (j : ℤ) (u v : ℝ) :=
  ∀ a b : G, P (a * R^(2*j) * b) - P (a*b) =
    u*(P (a * R^(2:ℤ) * b)-P (a*b)) + v*(P (a * R^(3:ℤ) * b)-P (a * R^(1:ℤ) * b))

variable {P : G → ℝ} {R : G} {j : ℤ} {u v : ℝ}

theorem Change.mixed_change (h : Change R P j u v) (xs : List (G × ℤ × G)) :
    Change R (mixed R P xs) j u v := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    rcases x with ⟨c,k,d⟩
    intro a b
    simp only [mixed, mul_assoc]
    have h₁ := ih a (b * (c * R^(2*k) * d))
    have h₂ := ih a (b * (c*d))
    simp only [mul_assoc] at h₁ h₂
    linear_combination h₁ - h₂

def Menu (j : ℤ) (xs : List (G × ℤ × G)) := ∀ x ∈ xs, x.2.1 = j ∨ x.2.1 = -j

theorem mixed_bound (hb : ∀ w, |P w| ≤ 1) {L : ℝ} (hl : 0 ≤ L)
    (hc : ∀ k, k = j ∨ k = -j → ∃ u v, Change R P k u v ∧ |u|+|v| ≤ L)
    {xs : List (G × ℤ × G)} (hm : Menu j xs) (w : G) :
    |mixed R P xs w| ≤ (2*L)^xs.length := by
  induction xs generalizing w with
  | nil => simpa [mixed] using hb w
  | cons x xs ih =>
    rcases x with ⟨a,k,b⟩
    obtain ⟨u,v,hc',hu⟩ := hc k (hm _ (List.mem_cons_self ..))
    have hxs : Menu j xs := fun z hz => hm _ (List.mem_cons_of_mem _ hz)
    let M := (2*L)^xs.length
    have hd (a b : G) : |mixed R P xs a - mixed R P xs b| ≤ M+M :=
      (abs_sub _ _).trans (add_le_add (ih hxs _) (ih hxs _))
    rw [mixed, ← mul_assoc w, ← mul_assoc w a b, ← mul_assoc w a (R^(2*k)), hc'.mixed_change xs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,List.length_cons,pow_succ]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hd _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hd _ _) (abs_nonneg _))).trans ?_
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_right hu (show 0 ≤ M+M by unfold M; positivity)).trans_eq
      (by unfold M; ring)

theorem array_shift (R : G) (Q : B → G → ℝ) (j : ℤ) (x : B × G × G) :
    ∃ y, ∀ k, array R Q x (j+k) = array R Q y k :=
  ⟨(x.1,x.2.1 * R^j,x.2.2),fun k => by simp [array,zpow_add,mul_assoc]⟩

theorem even_constant {f : Seq} (h : ∀ i, delta f i = 0) (j : ℤ) :
    f (2*j) = f 0 := by
  have hs (k : ℤ) : f (k+2) = f k := sub_eq_zero.mp (h k)
  induction j using Int.induction_on with
  | hz => simp
  | hp n ih => rw [show 2*((n:ℤ)+1)=2*n+2 by ring,hs,ih]
  | hn n ih =>
    have ht := hs (2*(-(n:ℤ)-1))
    rw [show 2*(-(n:ℤ)-1)+2=2*(-(n:ℤ)) by ring,ih] at ht
    exact ht.symm

variable {Q : B → G → ℝ} {b : B}

theorem array_frequency (h : RankFour (array R Q))
    (hb : ∀ b w, Q b w ∈ Set.Icc (0:ℝ) 1) (hd : Q b 1 = 0)
    (hp : ∃ j, 0 < rate R (Q b) j) :
    ∃ t : ℝ, t^2 < 4 ∧ ∀ x, Rec t (array R Q x) := by
  let x := (b, (1:G), (1:G))
  have hx (k : ℤ) : array R Q x k = Q b (R^k) := by simp [x,array]
  have hn (k) : 0 ≤ array R Q x k := (hb _ _).1
  have hu (z) : Bounded (array R Q z) := by
    refine ⟨1,fun k => ?_⟩
    unfold array
    rw [abs_of_nonneg (hb _ _).1]
    exact (hb _ _).2
  obtain ⟨j,hj⟩ := hp
  unfold rate at hj
  have hne : ∃ i, delta (array R Q x) i ≠ 0 := by
    by_contra! h0
    have hj' := even_constant h0 j
    have hk := even_constant h0 (-j)
    simp only [hx,zpow_zero,hd,mul_neg] at hj' hk
    linarith
  obtain ⟨i,hi⟩ := hne
  apply one_frequency hu (h.relation (array_shift R Q)) hn _ hi
  by_contra! hh
  have h1 := hh (2*j)
  have h2 := hh (-(2*j))
  rw [hx] at h1 h2
  linarith

end Distinctions.Probe
