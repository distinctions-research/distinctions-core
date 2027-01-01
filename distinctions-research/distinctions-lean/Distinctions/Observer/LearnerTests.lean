module

public import Distinctions.Observer.LearnerLines

@[expose] public section

/-!
# Clean recovery and erasure on each occupied line

Given an emission, a second use of the same gate recovers either input
with the same private remainder. The erasure test retains both copies of
the old answer and allows independent complex coefficients on the line.
The two public words need only be distinct for this test.
-/

noncomputable section
namespace Distinctions.Observer.LearnerBlocks

open LearnerGate Scheduled
open scoped InnerProductSpace

variable {n : ℕ} {ds : Program} {C : CollisionCut.Collision (PrivateTape n)}
    {p : Word} {a t : Address n} {y : Bool} {W : Equiv.Perm (Wires n)}

theorem emitted_block (hw : Implements W C) (he : Emits W ds p a y t) (x i : Bool) :
    C.U x i (basis p a) = if i = y then basis (send ds t x).1 t else 0 := by
  rw [hw,he]
  rfl

theorem recovered_block {hs : Systematic ds} (hw : Implements (gate hs n) C)
    (hc : Scheduled.Clean ds) (hr : room t) (x j : Bool) :
    C.U false j (basis (send ds t x).1 t) =
      if j = x then basis (send ds (save t hr t.1 none) false).1 (save t hr t.1 none)
      else 0 := by
  have step : gate hs n (false,(send ds t x).1,t) =
      (x,send ds (save t hr t.1 none) false) := LearnerGate.clean hs hc t hr x false
  rw [hw,step]
  rfl

theorem clean_line {hs : Systematic ds} (hw : Implements (gate hs n) C)
    (hc : Scheduled.Clean ds) (he : Emits (gate hs n) ds p a y t) (hr : room t) :
    CollisionCut.Clean C (line p a) where
  wrong u hu x i := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
    by_cases hi : i = y <;>
      simp [emitted_block hw he,hi,recovered_block hw hc hr]
  plus u hu i := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
    by_cases hi : i = y <;>
      simp [emitted_block hw he,hi,recovered_block hw hc hr]

/-- Tracing out the exposed word keeps just the matching blocks. -/
theorem mix_basis (p q : Word) (a : Address n) (c d : ℂ) (x : PrivateTape n) :
    PerfectVisit.mix (c • basis p a) (d • basis q a) x =
      if p = q then ⟪c • basis p a p, x⟫_ℂ • (d • basis q a q) else 0 := by
  classical
  rw [PerfectVisit.mix, Finset.sum_eq_single p]
  · by_cases h : p = q <;> simp [basis,h]
  · intro r _ hr
    simp [basis,hr]
  · simp


theorem erased_of_distinct (hw : Implements W C) (he : Emits W ds p a y t)
    (hd : (send ds t false).1 ≠ (send ds t true).1) :
    CollisionCut.Erased C (line p a) where
  equal u hu v hv i j x := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hv
    by_cases hi : i = y <;> by_cases hj : j = y <;>
      simp [emitted_block hw he,hi,hj,mix_basis] <;>
      simp [PerfectVisit.mix,basis]
  cross u hu v hv i j x := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hv
    by_cases hi : i = y <;> by_cases hj : j = y <;>
      simp [emitted_block hw he,hi,hj,mix_basis,hd] <;>
      simp [PerfectVisit.mix]

theorem erase_line (hw : Implements W C) (hs : Systematic ds) (hp : Parity ds)
    (he : Emits W ds p a y t) : CollisionCut.Erased C (line p a) := by
  apply erased_of_distinct hw he
  rw [opposite hp]
  intro h
  have h₁ := congrArg Prod.fst h
  simp [LearnerGate.flip,first hs] at h₁

end Distinctions.Observer.LearnerBlocks

