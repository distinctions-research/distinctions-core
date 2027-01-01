module

public import Distinctions.Observer.RenewalLine

@[expose] public section

/-!
# A parallel layer can be undone without a marker track

A changed position must be strictly inside a recognized block.
Consequently no new candidate can appear. The inverse sees the
same starts without being told where the first layer acted.
-/

noncomputable section
namespace Distinctions.Observer.Renewal
open Classical

variable {x : Line} {k i : ℤ} {f : Law}

theorem changed (h : (step f x).1 i ≠ x.1 i) :
    ∃ k c, Reads x k c ∧ k+5 ≤ i ∧ i ≤ k+22 := by
  by_cases ha : ∃ w, Inside x i w
  · obtain ⟨⟨l,c⟩,g⟩ := ha
    have hg : Reads x l c ∧ l ≤ i ∧ i < l+25 := g
    refine ⟨l,c,hg.1,?_⟩
    by_contra hn
    let j : Fin 26 := ⟨(i-l).toNat,by omega⟩
    have ht (p : Pair) : glyph p j.val = glyph (0,0) j.val :=
      fringe j (by dsimp [j]; omega) p.1 p.2
    have he : l + (j.val:ℤ) = i := by dsimp [j]; omega
    have old := hg.1.2 j.val (by omega)
    have new := (hg.1.after f).2 j.val (by omega)
    rw [he,ht] at old new
    exact h (new.trans old.symm)
  · exact False.elim (h (outside f ha).1)

theorem locate (f : Law) (x : Line) (k : ℤ) :
    Active (step f x).1 k ↔ Active x.1 k := by
  refine ⟨?_,fun h => Active.after (r := x.2) h f⟩
  rintro ⟨p,hp⟩
  by_contra old
  apply old
  refine ⟨p,?_⟩
  intro j hj
  have eq : (step f x).1 (k+j) = x.1 (k+j) := by
    by_contra hn
    obtain ⟨l,c,g,hl,hu⟩ := changed hn
    rcases lt_trichotomy l k with h|h|h
    · have := (g.after f).2.separated hp h
      omega
    · exact old (h ▸ g.active)
    · have := hp.separated (g.after f).2 h
      omega
  exact eq.symm.trans (hp j hj)

theorem retreat (f g : Law) (h : ∀ k c, g k (f k c) = c) (x : Line) :
    step g (step f x) = x := by
  have both (i : ℤ) : (step g (step f x)).1 i = x.1 i ∧ (step g (step f x)).2 i = x.2 i := by
    by_cases ha : ∃ w, Inside x i w
    · obtain ⟨⟨k,c⟩,p⟩ := ha
      have hh : Reads x k c ∧ k ≤ i ∧ i < k+25 := p
      have hr := (hh.1.after f).after g
      rw [h] at hr
      constructor
      · have ht := (hr.2 (i-k).toNat (by omega)).trans (hh.1.2 _ (by omega)).symm
        rwa [show k + ((i-k).toNat:ℤ) = i by omega] at ht
      by_cases he : i = k
      · exact he.symm ▸ hr.1.trans hh.1.1.symm
      have q : Inside (step f x) i (k,f k c) := ⟨hh.1.after f,hh.2⟩
      change (put g (step f x) i).2 = _
      rw [q.put_eq]
      simp only [if_neg he]
      change (put f x i).2 = _
      rw [p.put_eq]
      simp [he]
    · have hb : ¬ ∃ w, Inside (step f x) i w := by
        rintro ⟨⟨k,c⟩,p⟩
        have hh : Reads (step f x) k c ∧ k ≤ i ∧ i < k+25 := p
        obtain ⟨q,hq⟩ := (locate f x k).mp hh.1.active
        exact ha ⟨(k,x.2 k,q),⟨rfl,hq⟩,hh.2⟩
      exact ⟨(outside g hb).1.trans (outside f ha).1,(outside g hb).2.trans (outside f ha).2⟩
  exact Prod.ext (funext fun i => (both i).1) (funext fun i => (both i).2)

end Distinctions.Observer.Renewal
