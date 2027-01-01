module

public import Distinctions.Observer.RenewalReverse
public import Distinctions.Observer.MotionRankGate

@[expose] public section

/-!
# The five-contact condition across every boundary

Every snapshot is a legal shell stream. These are spatial windows.
Reading a window while it changes would require a timing argument.
-/

noncomputable section
namespace Distinctions.Observer.Renewal

variable {t : Tape} {k i : ℤ} {p : Pair}

theorem Fits.window (h : Fits t k p) (hi : k ≤ i) (hi' : i < k+25) :
    Window t i := by
  let j := (i-k).toNat
  have he (d : ℕ) (hd : j+d ≤ 25) : t (i+d) = glyph p (j+d) := by
    have := h _ hd
    rwa [show k+((j+d : ℕ):ℤ) = i+d by dsimp [j]; omega] at this
  have hj : j < 25 := by dsimp [j]; omega
  constructor
  · intro ht
    have ht' : glyph p j = true := by simpa [ht] using (he 0 (by omega)).symm
    by_cases ha : j < 23
    · have hf := checks p.1 p.2 ⟨j,ha⟩ ht'
      exact ⟨(he 1 (by omega)).trans hf.1,(he 2 (by omega)).trans hf.2⟩
    · have hz : glyph p j = false := by
        rw [show glyph p j = glyph (0,0) j from
          fringe ⟨j,by omega⟩ (Or.inr (by dsimp; omega)) p.1 p.2]
        rcases (show j = 23 ∨ j = 24 by omega) with a|a <;> rw [a] <;> rfl
      exact False.elim (by simp [hz] at ht')
  · by_cases ha : j < 22
    · obtain ⟨d,hd⟩ := meets p.1 p.2 ⟨j,ha⟩
      exact ⟨d,(he d.val (by omega)).trans hd⟩
    · exact ⟨⟨25-j,by omega⟩,(he (25-j) (by omega)).trans
        (by rw [show j+(25-j) = 25 by omega]; exact (endpoints _).2)⟩

theorem legal_step (f : Law) (x : Line) (h : Legal x.1) : Legal (step f x).1 := by
  intro i
  by_cases g : ∀ j : Fin 5, (step f x).1 (i+j.val) = x.1 (i+j.val)
  · obtain ⟨sp,d,hd⟩ := h i
    have h0 : (step f x).1 i = x.1 i := by simpa using g 0
    have h1 : (step f x).1 (i+1) = x.1 (i+1) := g 1
    have h2 : (step f x).1 (i+2) = x.1 (i+2) := g 2
    exact ⟨fun hi => by rw [h1,h2]; exact sp (h0.symm.trans hi),
      d,(g d).trans hd⟩
  · obtain ⟨d,hd⟩ := not_forall.mp g
    obtain ⟨l,c,hg,_,_⟩ := changed hd
    exact (hg.after f).2.window (by omega) (by omega)

theorem Legal.stock (h : Legal t) : MotionRank.Stock t true := by
  refine ⟨fun i hi => ?_,fun i => ?_⟩
  · have hh := (h i).1 hi
    simp [hh.1,hh.2]
  · obtain ⟨d,hd⟩ := (h i).2
    exact ⟨_,by omega,by omega,hd⟩

theorem service (f : Law) (x : Line) (y : Tape)
    (h : Legal x.1) (hy : MotionRank.Stock y false) :
    MotionRank.Service (step f x).1 y (MotionRank.gate (step f x).1 y) :=
  (MotionRank.operates _ _).mpr ⟨true,(legal_step f x h).stock,hy⟩

end Distinctions.Observer.Renewal
