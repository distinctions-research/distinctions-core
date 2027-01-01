module

public import Distinctions.Observer.LearnerLines

@[expose] public section

/-!
# The reset support of a deterministic learner

A replacement channel has two hidden Kraus labels. On a basis word
the label equal to the removed bit contributes the new word, and the
other label contributes zero. Taking their joint span therefore gives
one line without letting the learner observe the label.
-/

namespace Distinctions.Observer.LearnerBlocks

open LearnerGate Scheduled

variable {n : ℕ} {ds : Program} {C : CollisionCut.Collision (PrivateTape n)}
  {p : Word} {a t : Address n} {y : Bool} {W : Equiv.Perm (Wires n)}

private def survives (p : Word) (i : Bool) : QuantumDate.Exposure → Prop
  | .clean => True
  | .left => i = p.1
  | .right => i = p.2

private theorem survivor (p : Word) (e : QuantumDate.Exposure) : ∃ i, survives p i e := by
  cases e
  · exact ⟨false,trivial⟩
  · exact ⟨p.1,rfl⟩
  · exact ⟨p.2,rfl⟩

open Classical in
private theorem hit_basis (p : Word) (t : Address n) (b i : Bool)
    (e : QuantumDate.Exposure) (z : ℂ) :
    PerfectVisit.hit b (QuantumDate.component e i) (z • basis p t) =
      if survives p i e then z • basis (expose b p (fault e)) t else 0 := by
  funext q
  obtain ⟨u,v⟩ := p
  obtain ⟨r,s⟩ := q
  cases e <;> simp [QuantumDate.component,PerfectVisit.hit,survives,fault,expose,basis]
  all_goals split_ifs <;> simp_all [basis]

private theorem emits_basis (hw : Implements W C) (he : Emits W ds p a y t) (x : Bool) :
    C.U x y (basis p a) = basis (send ds t x).1 t := by
  rw [hw,he,if_pos rfl]
  rfl

/-- The complete public history determines a single input line after
the channel, including both unobserved replacement components. -/
theorem after_line (hw : Implements W C) (he : Emits W ds p a y t)
    (b x : Bool) (e : QuantumDate.Exposure) :
    CollisionCut.after C b (line p a) y x e =
      line (expose b (send ds t x).1 (fault e)) t := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,i,rfl⟩
    obtain ⟨z,rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_smul,emits_basis hw he,hit_basis]
    split
    · exact Submodule.mem_span_singleton.mpr ⟨z,rfl⟩
    · exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ (rfl : _ = _)
    obtain ⟨i,hi⟩ := survivor (send ds t x).1 e
    refine Submodule.subset_span ⟨basis p a,Submodule.subset_span (Set.mem_singleton _),i,?_⟩
    rw [emits_basis hw he]
    simpa only [if_pos hi,one_smul] using (hit_basis (send ds t x).1 t b i e 1).symm

/-- A word is possible for the extracted quantum writer precisely
when it is the word emitted by the gate. -/
theorem shows_line (hw : Implements W C) (he : Emits W ds p a y t)
    (hc : CollisionCut.Clean C (line p a)) (x : Bool) (q : Word) :
    QuantumDate.Shows (CollisionCut.day C) (CollisionCut.slice C (line p a) y) x q ↔
      (send ds t x).1 = q := by
  rw [CollisionCut.shows_iff hc]
  constructor
  · rintro ⟨u,hu,hn⟩
    obtain ⟨z,rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_smul,emits_basis hw he,Pi.smul_apply] at hn
    by_contra h
    exact hn (by simp [basis,Ne.symm h])
  · rintro rfl
    refine ⟨basis p a,Submodule.subset_span (Set.mem_singleton _),?_⟩
    rw [emits_basis hw he]
    exact live _ _

end Distinctions.Observer.LearnerBlocks
