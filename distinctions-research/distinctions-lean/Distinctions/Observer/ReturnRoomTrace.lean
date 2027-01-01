module

public import Distinctions.Observer.ReturnRoomOutlet
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Keep the incidences, recover the input

The schedule can have any length and need not repeat. Each step exposes
a gap, its two exterior signs and all remaining data. The packet list
includes empty slots. Reversal therefore knows where each packet belongs.
-/

namespace Distinctions.Observer.ReturnRoom.Outlet

variable {X Y : Type*}

/-- The visible state need only expose a reversible local decomposition.
The exterior bits can themselves be functions of the remaining material. -/
structure Site (X Y : Type*) where
  view : X ≃ Y × Gap
  left : Y → Bool
  right : Y → Bool
  live : Bool

def act (s : Site X Y) (z : X × Packet) : X × Packet :=
  let v := s.view z.1
  let g := gate s.live (s.left v.1) (s.right v.1) (v.2, z.2)
  (s.view.symm (v.1, g.1), g.2)

theorem undo (s : Site X Y) : Function.Involutive (act s) := by
  rintro ⟨x,p⟩
  simp only [act, Equiv.apply_symm_apply, Prod.mk.eta, reverses _ _ _ _,
    Equiv.symm_apply_apply]

/-- A forward encounter has a free outlet. -/
def run : List (Site X Y) → X → X × List Packet
  | [], x => (x, [])
  | s :: ss, x =>
    let z := act s (x, .empty)
    let w := run ss z.1
    (w.1, z.2 :: w.2)

def rewind : List (Site X Y) → X × List Packet → X
  | s :: ss, (x, p :: ps) => (act s (rewind ss (x, ps), p)).1
  | _, (x, _) => x

theorem recovers (ss : List (Site X Y)) (x : X) : rewind ss (run ss x) = x := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih =>
    simp only [run, rewind, Prod.mk.eta, ih, undo s _]

theorem faithful (ss : List (Site X Y)) : Function.Injective (run ss) :=
  Function.LeftInverse.injective (recovers ss)

/-- Any encoding of the returned records must distinguish all inputs
with the same visible result. This is a support bound, without a distribution. -/
theorem distinct_records (ss : List (Site X Y)) (x y : X)
    (eq : (run ss x).1 = (run ss y).1) (ne : x ≠ y) :
    (run ss x).2 ≠ (run ss y).2 :=
  fun h => ne (faithful ss (Prod.ext eq h))

/-- If the reachable final states have at most `card V` names and the
transcripts have at most `card E` names, their product must cover all
launches. The naming functions are only required to decode on that set. -/
theorem capacity {S V E : Type*} [Fintype S] [Fintype V] [Fintype E]
    (ss : List (Site X Y)) (launch : S → X) (unique : Function.Injective launch)
    (visible : S → V) (record : S → E) (arms : V → X) (packets : E → List Packet)
    (read : ∀ a, (arms (visible a), packets (record a)) = run ss (launch a)) :
    Fintype.card S ≤ Fintype.card V * Fintype.card E := by
  rw [← Fintype.card_prod]
  apply Fintype.card_le_of_injective (fun a => (visible a, record a))
  intro a b h
  apply unique
  apply faithful ss
  rw [← read, ← read, show visible a = visible b from congrArg Prod.fst h,
    show record a = record b from congrArg Prod.snd h]

end Distinctions.Observer.ReturnRoom.Outlet
