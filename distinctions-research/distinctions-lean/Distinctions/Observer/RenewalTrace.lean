module

public import Distinctions.Observer.RenewalCycle

@[expose] public section

/-!
# Five old cores in a row

Use incoming ranks. At (i,j) the upper job sits at j−i−1 and the
lower job at j−i. Turning preserves rank. Passing straight adds one
on the upper stream or subtracts one on the lower. After the crossing
we even allow a further relocation of upper jobs. The argument uses
only that this leaves the two flanking shells alone.

An upper mark moves right after meeting a lower zero. That lower
shell sees two successive ones. A zero job is trapped on the lower
stream for three contacts before turning back.
-/

namespace Distinctions.Observer.Renewal.Sweep

inductive Place where
  | up (i : ℤ)
  | down (j : ℤ)
open Place

def rank (t : ℤ) : Place → ℤ
  | up i => t-i-i-1
  | down j => j-(t-j)

open Classical in
noncomputable def follow (g : ℤ → ℤ → Prop) (move : ℤ → ℤ → ℤ) (t : ℤ) : Place → Place
  | up i => if g i (t-i) then down (t-i) else up (move t i)
  | down j => if g (t-j) j then up (move t (t-j)) else down j

/-- The five final arrivals all duplicate one of the first three.
This violates freshness even if the job had no earlier history. -/
def Repeats (g : ℤ → ℤ → Prop) (move : ℤ → ℤ → ℤ) (t : ℤ) : Prop :=
  ∃ w : ℤ → Place,
    (∀ n : ℤ, -3 ≤ n → n < 4 → follow g move (t+n) (w n) = w (n+1)) ∧
    ∀ k : ℤ, 0 ≤ k → k < 5 → ∃ m : ℤ, -3 ≤ m ∧ m < 0 ∧
      rank (t+k) (w k) = rank (t+m) (w m)

def detour (p j n : ℤ) : Place :=
  if n < 0 then up (p-1) else if n < 3 then down j else up (p+2)

theorem revisits (p j : ℤ) (k : ℤ) (lo : 0 ≤ k) (hi : k < 5) :
    ∃ m : ℤ, -3 ≤ m ∧ m < 0 ∧
      rank (p+j+k) (detour p j k) = rank (p+j+m) (detour p j m) := by
  refine ⟨if k < 3 then -1-k else k-6,by split <;> omega,by split <;> omega,?_⟩
  unfold detour
  split_ifs <;> simp only [rank] <;> omega

variable {src : ℤ → Tape} {g : ℤ → ℤ → Prop} {p j : ℤ}

/-- There is only one compatible date in this upper window. -/
theorem only_trade (h : Timely src lower g) (hj : j%3=0) {i : ℤ}
    (hi : ∀ t, src t i = false) :
    ∀ d : ℤ, -2 ≤ d → d ≤ 2 → (g i (j+d) ↔ d = 0) := by
  have only (k : ℤ) (hg : g i k) : k%3=0 := by
    have e := h.compatible _ _ hg
    rw [hi] at e
    simpa [lower] using e.symm
  obtain ⟨k,hk,hu,hg⟩ := h.up i (j-2)
  have := only k hg
  intro d hd he
  constructor
  · intro a
    have := only _ a
    omega
  · intro a
    rwa [show j+d=k by omega]

theorem obstruction (h : Timely src lower g) (hj : j%3=0)
    (left : ∀ t, src t (p-1) = false) (right : ∀ t, src t (p+2) = false)
    (before : src (p+j) p = true) (after : src (p+j+1) (p+1) = true)
    (move : ℤ → ℤ → ℤ) (fixL : ∀ t, move t (p-1) = p-1) (fixR : ∀ t, move t (p+2) = p+2) :
    Repeats g move (p+j) := by
  have first := only_trade h hj left
  have last := only_trade h hj right
  have a : ¬g p j := by
    intro hg
    have e := h.compatible _ _ hg
    simp [before,lower,hj] at e
  have b : ¬g (p+1) j := by
    intro hg
    have e := h.compatible _ _ hg
    rw [show p+1+j=p+j+1 by omega,after] at e
    simp [lower,hj] at e
  refine ⟨detour p j,?_,revisits p j⟩
  intro n hn hu
  by_cases he : n < 0
  · have hit := first (n+1) (by omega) (by omega)
    rw [detour,if_pos he,follow,show p+j+n-(p-1)=j+(n+1) by omega,fixL,detour]
    by_cases h0 : n+1=0
    · rw [if_pos (hit.mpr h0),if_neg (by omega),if_pos (by omega),h0,add_zero]
    · rw [if_neg (mt hit.mp h0),if_pos (by omega)]
  by_cases hk : n < 3
  · rw [detour,if_neg he,if_pos hk,follow,show p+j+n-j=p+n by omega]
    have hit := (last 0 (by decide) (by decide)).mpr rfl
    rw [add_zero] at hit
    rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl <;>
      simp [detour,a,b,hit,fixR]
  · have hit := last (n-2) (by omega) (by omega)
    have miss := mt hit.mp (by omega)
    rw [detour,if_neg he,if_neg hk,follow,show p+j+n-(p+2)=j+(n-2) by omega,if_neg miss,fixR]
    rw [detour,if_neg (by omega),if_neg (by omega)]

end Distinctions.Observer.Renewal.Sweep
