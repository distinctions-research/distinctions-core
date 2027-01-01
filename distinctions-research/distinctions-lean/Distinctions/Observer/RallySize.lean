module

public import Distinctions.Observer.RallyMidpoint
public import Distinctions.Observer.RallyOddSharp

@[expose] public section

/-!
# Exact ring sizes for a finite diary

The line and the ring run the same protocol. The ring may choose its
launch separately for each line and each horizon. We count spatial sites.
The diary includes the controller state and the entire observed window
at dates zero through T inclusive.
-/
namespace Distinctions.Observer.RallyTwin

variable {w r T n : Nat}

/-- Ring placement and contents are existential, after the line is fixed. -/
def Represents {A Q : Type} (p : Protocol A Q r w) (T n : Nat) : Prop :=
  ∀ (q : Q) (f : Int → A), ∃ (pos : 0 < n) (m : Nat) (z : Fin n → A),
    p.diary (q,f) T = p.ringDiary pos m (q,z) T

def Covers (w r T n : Nat) : Prop :=
  ∀ (A Q : Type) (p : Protocol A Q r w), Represents p T n

def CoversBothWays (w r T n : Nat) : Prop :=
  ∀ (A Q : Type) (p : Protocol A Q r w), LocalInverse p r → Represents p T n

theorem ordinary (hw : 0 < w) : Covers w r T n ↔ w + 2*(T*r) ≤ n := by
  constructor
  · intro all
    obtain ⟨pos,m,z,same⟩ := all _ _ (Sweep.readAll r w) none (Sweep.pulse r T)
    exact Sweep.sharp hw T pos m none z same
  · intro room A Q p q f
    have pos : 0 < n := by omega
    let z : Fin n → A := copy (T*r) f
    refine ⟨pos,T*r,z,?_⟩
    rw [unroll]
    have match0 : Midpoint.Same w (T*r) f (liftRing pos (T*r) z) := by
      intro x lo hi
      exact (matching _ _ _ x lo (by omega)).symm
    funext t
    have h := Midpoint.forward (p := p) T (q,f) (q,liftRing pos (T*r) z)
      0 rfl match0 t.val (by omega)
    rw [Nat.zero_add] at h
    exact Prod.ext h.1 (Midpoint.observe h.2)

theorem reversible (hw : 0 < w) :
    CoversBothWays w r T n ↔ w + 2*(((T+1)/2)*r) ≤ n := by
  constructor
  · intro all
    obtain ⟨pos,m,z,same⟩ := all _ _ _ (Odd.inverse r w ((T-1)/2))
      0 (Odd.launch r ((T-1)/2))
    exact Odd.lower hw r T pos m 0 z same
  · intro room A Q p inv q f
    have h := Midpoint.twin inv hw (T/2) ((T+1)/2) q f (((T+1)/2)*r)
      (Nat.mul_le_mul_right r (by omega)) (Nat.le_refl _) room
    rw [show T/2+(T+1)/2 = T by omega] at h
    obtain ⟨z,yes⟩ := h
    exact ⟨by omega, _, z, yes⟩

/-- Allow one more date of service. The first additional step after
an even deadline costs two radii, the next one is free. -/
theorem paired (hw : 0 < w) (k : Nat) :
    CoversBothWays w r (2*k+1) n ↔ CoversBothWays w r (2*k+2) n := by
  rw [reversible hw, reversible hw, show (2*k+1+1)/2 = (2*k+2+1)/2 by omega]

end Distinctions.Observer.RallyTwin
