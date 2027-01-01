module

public import Distinctions.Observer.WitnessStates

@[expose] public section

/-!
# A hidden bit or three axes

Every pair of distinct axes on each side supplies a joint involution.
When the joint list misses it, its two sectors give actual states on which
the list agrees, yet a fixed observable reads the bit with certainty.
-/
namespace Distinctions.Observer.Witness.Pair
open Matrix
noncomputable section
variable {n ι κ : Type} [Fintype n] [DecidableEq n]
variable (F : Pair ι κ n) {i a c : ι} {b j d : κ} {T : Channel n}

structure Keeps (T : Channel n) : Prop where
  left : ∀ i, T.Q (F.G i) = F.G i
  right : ∀ j, T.Q (F.L j) = F.L j

theorem sharp_cross (i : ι) (b : κ) : Sharp (F.G i * F.L b) :=
  (F.g i).product (F.l b) (F.gl i b)

theorem cross (k : F.Keeps T) (i : ι) (b : κ) :
    T.Q (F.G i * F.L b) = F.G i * F.L b :=
  T.preserve (F.g i) (F.l b) (F.gl i b) (k.left i) (k.right b)

theorem reorder (i a : ι) (b j : κ) :
    (F.G i * F.L b) * (F.G a * F.L j) = F.model.W i a b j := by
  change _ = (F.G i * F.G a) * (F.L b * F.L j)
  have e : F.G a * F.L b = F.L b * F.G a := F.gl _ _
  rw [mul_assoc, ← mul_assoc (F.L b), ← e, mul_assoc (F.G a), ← mul_assoc]

theorem crosses (p : i ≠ a) (q : b ≠ j) :
    (F.G i * F.L b) * (F.G a * F.L j) = (F.G a * F.L j) * (F.G i * F.L b) := by
  rw [F.reorder, F.reorder]
  change (F.G i * F.G a) * (F.L b * F.L j) = (F.G a * F.G i) * (F.L j * F.L b)
  rw [show F.G i * F.G a = -(F.G a * F.G i) from F.gg p,
      show F.L b * F.L j = -(F.L j * F.L b) from F.ll q, neg_mul, mul_neg, neg_neg]

theorem retain (k : F.Keeps T) (p : i ≠ a) (q : b ≠ j) :
    Sharp (F.model.W i a b j) ∧ T.Q (F.model.W i a b j) = F.model.W i a b j := by
  rw [← F.reorder]
  exact ⟨(F.sharp_cross i b).product (F.sharp_cross a j) (F.crosses p q),
    T.preserve (F.sharp_cross i b) (F.sharp_cross a j) (F.crosses p q)
      (F.cross k i b) (F.cross k a j)⟩

theorem listed (k : F.Keeps T) {Z : Mat n} (hz : F.model.Span Z) : T.Q Z = Z := by
  induction hz with
  | one => exact T.unit
  | g i => exact k.left i
  | l j => exact k.right j
  | gl i j => exact F.cross k i j
  | add _ _ hx hy => rw [map_add, hx, hy]
  | scale r _ hx => change T.Q (r • _) = r • _; rw [map_smul, hx]

variable [Nonempty n]

theorem hidden (k : F.Keeps T) (p : i ≠ a) (q : b ≠ j)
    (wrong : ¬ ExactlyThree ι ∨ ¬ ExactlyThree κ) : F.Hidden T := by
  obtain ⟨sharp,fixed⟩ := F.retain k p q
  apply F.from_empty sharp fixed
  intro Z hz
  rcases wrong with h|h
  · exact F.model.span_zero p b j h hz
  · rw [← F.model.swap_W]
    apply F.model.swap.span_zero q i a h
    clear sharp fixed
    induction hz with
    | one => exact .one
    | g t => exact .l t
    | l t => exact .g t
    | gl s t =>
      have e : F.model.G s * F.model.L t = F.model.L t * F.model.G s := F.gl s t
      rw [e]; exact .gl t s
    | add _ _ hx hy => exact .add hx hy
    | scale r _ hx => exact .scale r hx

theorem three (k : F.Keeps T) (p : i ≠ a) (q : b ≠ j) (closed : ¬ F.Hidden T) :
    ExactlyThree ι ∧ ExactlyThree κ := by
  exact ⟨Classical.byContradiction (fun h => closed (F.hidden k p q (.inl h))),
         Classical.byContradiction (fun h => closed (F.hidden k p q (.inr h)))⟩

end
end Distinctions.Observer.Witness.Pair
