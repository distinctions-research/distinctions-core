module

public import Distinctions.Observer.WitnessMergePhases

@[expose] public section

/-!
# Isolated failures cannot leave their sites in the compiled law

A quiet output block has an explicit globally quiet extension. The
same inverse therefore gives a quiet center on every occurrence.
That is enough to follow one launch at every date, without a counting
argument or a hypothesis about the rest of the system.
-/

namespace Distinctions.Observer.WitnessMerge.Shield

open Seven
variable {I : Type} {b : Nat} (G : Gates (I × Fin b)) (R : Readback G)

theorem quiet_extension (z : Block b) (h : clear z) (i : I) :
    quiet (R.read i z) := by
  have fill : ∀ a : Color, ∀ h : Letter, a = 0 ∧ delta h = 0 →
      (0,dormant (raw h)) = (a,h) := by decide
  have clean : ∀ r : Color, delta (dormant r) = 0 := by decide
  let r : Colors (I × Fin b) := fun p => raw (z p.2).2
  let x := blocks (encode (reflect r) off off)
  have h₀ := binary_triple G (reflect r) off (off_allowed _)
  have step : tick G (encode (reflect r) off off) = encode r off off := by
    rw [tick_encoded G _ _ _ (off_allowed _) (off_allowed _),reflect_twice,h₀.1]
  have out : (compiler G R).step x i = z := by
    change blocks (tick G (encode (reflect r) off off)) i = z
    rw [step]
    funext j
    exact fill _ _ (h j)
  have pre : R.read i z = x i R.center := by
    rw [← out]
    exact (compiler G R).recover x i
  rw [pre]
  exact ⟨rfl,clean (reflect r (i,R.center))⟩

theorem pinned (x : I → Input b) (i : I)
    (hit : x i R.center ≠ 0) (alone : ∀ j, j ≠ R.center → x i j = 0) (t : Nat) :
    ¬quiet (run (compiler G R) t x i R.center) := by
  induction t with
  | zero => exact fun h => hit h.1
  | succ t ih =>
    intro h
    let L := compiler G R
    have all : clear (run L (t+1) x i) := by
      intro j
      by_cases e : j = R.center
      · exact e.symm ▸ h
      exact idle L t x i j (protects G R t x i j (alone j e))
        (protects G R (t+1) x i j (alone j e))
    have q : quiet (L.back i (run L (t+1) x i)) := quiet_extension G R _ all _
    have earlier : L.back i (run L (t+1) x i) = run L t x i R.center :=
      L.recover (run L t x) i
    rw [earlier] at q
    exact ih q

/-- Every binary update keeps this center active. This uses only the
readback assumption and the code, with unrestricted gates elsewhere. -/
theorem fixed (x : I → Input b) (i : I)
    (hit : x i R.center ≠ 0) (alone : ∀ j, j ≠ R.center → x i j = 0) (n : Nat) :
    masks G (colorsOf x) n (i,R.center) = true := by
  cases n with
  | zero => exact decide_eq_true hit
  | succ n =>
    have h := pulse G (colorsOf x) n (i,R.center)
    apply h.2.1.mp
    intro absent
    apply pinned G R x i hit alone (3*n+2)
    apply idle (compiler G R) (3*n+1)
    · rw [bridge]
      exact h.1
    · rw [bridge]
      exact absent

end Distinctions.Observer.WitnessMerge.Shield
