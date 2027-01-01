module

public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Reversible replacement and an intervention on one source cell

One auxiliary cell consists of the two edge draws and the vertex draw.
The local alphabet X contains the relative letters, not the source
payloads. The source tape shifts independently. Its reflection center
differs by half a cell from the center of the auxiliary tape.
-/

namespace Distinctions.Observer.MemorySwitch

variable {X A : Type}

/-- An auxiliary index grouped into blocks as (block, offset).
Swap the old index with the offset and leave the block intact. -/
def exchange (p : X × A × X) : X × A × X := (p.2.2,p.2.1,p.1)

theorem exchange_twice : Function.Involutive (exchange (X := X) (A := A)) :=
  fun _ => rfl

theorem uniform [Fintype X] [DecidableEq X] (A : Type) [Fintype A] (old new : X) :
    ∑ u : A × X, (if (exchange (old,u)).1 = new then 1 else 0 : ℕ) =
      Fintype.card A := by
  simp [exchange,Fintype.sum_prod_type]

/-- The middle map exchanges its input only when all latches rest. -/
def hold (released : Bool) (p : Bool × Bool) : Bool × Bool :=
  if released then p.swap else p

theorem hold_twice (released : Bool) : Function.Involutive (hold released) := by
  intro p
  cases released <;> rfl

/-- In relative coordinates reflection exchanges the two edge operations.
The vertex operation goes into its own inverse. -/
theorem three_pass (e v f J : X → X) (hj : Function.Involutive J)
    (he : ∀ z, J (f (J (e z))) = z)
    (hv : ∀ z, J (v (J (v z))) = z)
    (hf : ∀ z, J (e (J (f z))) = z) :
    ∀ z, J ((f ∘ v ∘ e) (J ((f ∘ v ∘ e) z))) = z := by
  intro z
  have cancel (a b : X → X) (h : ∀ x, J (a (J (b x))) = x) (x) :
      a (J (b x)) = J x := by
    exact hj.injective ((h x).trans (hj x).symm)
  simp only [Function.comp_apply, cancel e f hf, cancel v v hv, he]

structure World (X A : Type) where
  state : X
  aux : ℤ → A
  source : ℤ → Bool

def tick (G : X × A → X × A) (w : World X A) : World X A :=
  let pair := G (w.state,w.aux 0)
  ⟨pair.1, fun i => if i = -1 then pair.2 else w.aux (i+1), fun i => w.source (i+1)⟩

def reflect (J : X → X) (T : A → A) (w : World X A) : World X A :=
  ⟨J w.state, fun i => T (w.aux (-1-i)),fun i => w.source (-i)⟩

variable {G : X × A → X × A} {J : X → X} {T : A → A}

theorem mirror (hj : Function.Involutive J) (ht : Function.Involutive T) :
    Function.Involutive (reflect J T) := by
  rintro ⟨x,u,b⟩
  simp [reflect,hj _,ht _,sub_sub_cancel]

/-- Reversibility on every tape, including cells used earlier. -/
theorem reversal (ht : Function.Involutive T)
    (h : ∀ z, Prod.map J T (G (Prod.map J T (G z))) = z) (w : World X A) :
    reflect J T (tick G (reflect J T (tick G w))) = w := by
  cases w with
  | mk x u b =>
    have hx := congrArg Prod.fst (h (x,u 0))
    have hu := congrArg Prod.snd (h (x,u 0))
    simp only [Prod.map] at hx hu
    simp only [tick,reflect,sub_zero,ite_true,hx,neg_add_rev,neg_neg]
    congr 1
    · funext i
      by_cases hi : i = 0
      · subst i
        simpa using hu
      · simp [show -1-i ≠ -1 by omega,show -1-(-1-i+1) ≠ -1 by omega,
          show -1-(-1-i+1)+1 = i by omega, ht _]
    · funext i
      congr 1
      omega

def lag (d : Bool) : ℤ := if d then 1 else -1

def payload (b : ℤ → Bool) (d r : ℤ → Bool) (t : ℤ) := b (t-lag (d t)) ^^ r t

def pulse (b : ℤ → Bool) (i : ℤ) := if i = 0 then !b i else b i

/-- The source-independent relative marks and errors may vary arbitrarily. -/
theorem changes (b d r : ℤ → Bool) (t : ℤ) :
    payload (pulse b) d r t ≠ payload b d r t ↔ t = lag (d t) := by
  unfold payload pulse
  by_cases he : t - lag (d t) = 0
  · rw [he, if_pos rfl]
    exact iff_of_true (by cases b 0 <;> cases r t <;> decide) (sub_eq_zero.mp he)
  · rw [if_neg he]
    simp [show t ≠ lag (d t) from sub_ne_zero.mp he]

end Distinctions.Observer.MemorySwitch
