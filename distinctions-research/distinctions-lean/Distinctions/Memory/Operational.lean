module

public import Distinctions.Memory.Transitive
public import Distinctions.Memory.Ball
public import Distinctions.Memory.ClosedControlsChannels

@[expose] public section

/-!
# Operational registration with closed pair controls

The local motions can be obtained in the closure of compositions of
a specified family of circuits. An independently specified group of
reversible local operations is unnecessary.
-/
noncomputable section
namespace Distinctions.Memory
open Set Branch Module
variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H}

/-- The two-message capacity restriction and boundary registration are
in Access. Only the gates in the specified closed family are needed.
The blank, ready pointer value and retaining operation range over
countably many fixed choices, including the two-label case. -/
structure Registration (D : Pair K H) where
  compact : IsCompact K.K
  pairCompact : IsCompact H.K
  access : Access D
  two : access.Two
  controls : ClosedControls H
  wiring : Wiring D controls.allowed
  permitted : ∀ R, access.available R → controls.allowed R.gate
  residual : ∀ R, access.available R → ∀ z ∈ H.K, K.Positive ((D.left - R.retain) z)
  labels : Set (Reader D)
  small : labels.Countable
  template : ∀ R, access.available R → ∃ T ∈ labels, R.Same T

namespace Registration
variable (P : Registration D)

def registry : Registry P.access P.controls.controls where
  legal R hr := by rw [P.controls.range_controls]; exact P.permitted R hr
  residual := P.residual
  labels := P.labels
  small := P.small
  template := P.template

def wires : Wiring D (· ∈ range P.controls.controls.gate) where
  spans := P.wiring.spans
  use := P.wiring.use
  product := P.wiring.product
  legal C W r hC hW := by
    rw [P.controls.range_controls] at hC hW
    exact P.wiring.legal C W r hC hW

include P in
theorem ball : Nonempty (BallChart K) := by
  letI := P.controls.compact P.pairCompact
  exact P.registry.ball P.wires P.compact P.two

def steps : Set (Op V) :=
  {a | ∃ R, P.access.available R ∧ ∃ W, P.controls.allowed W ∧
    a = LinearMap.toContinuousLinearMap (R.circuit P.wiring W)}

/-- Exactly the finite words, including the empty circuit. The product
uses operator composition, with the rightmost step executed first. -/
def words : Submonoid (Op V) where
  carrier := {a | ∃ l : List (Op V), (∀ b ∈ l, b ∈ P.steps) ∧ l.prod = a}
  one_mem' := ⟨[],by simp, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨l,hl,rfl⟩ ⟨k,hk,rfl⟩
    refine ⟨l++k,fun b hb => ?_,List.prod_append⟩
    exact (List.mem_append.mp hb).elim (hl b) (hk b)

def limits : Set (Op V) := closure (P.words : Set (Op V))

theorem word_valid (a : Op V) (ha : a ∈ P.words) :
    ∀ x ∈ K.K, a x ∈ K.K := by
  obtain ⟨l,hl,rfl⟩ := ha
  induction l with
  | nil => exact fun _ h => h
  | cons b l ih =>
    obtain ⟨R,hR,W,hW,rfl⟩ := hl b (List.mem_cons_self ..)
    intro x hx
    exact R.circuit_mem P.wiring (P.permitted R hR) hW _
      (ih (fun _ h => hl _ (List.mem_cons_of_mem _ h)) x hx)

theorem channels : Channels K P.limits := by
  refine ⟨isClosed_closure, P.words.topologicalClosure.one_mem,
    fun _ h _ k => P.words.topologicalClosure.mul_mem h k,?_⟩
  intro a ha x hx
  have hc : IsClosed {b : Op V | b x ∈ K.K} :=
    P.compact.isClosed.preimage (continuous_id.clm_apply continuous_const)
  exact closure_minimal (fun b hb => P.word_valid b hb x hx) hc ha

theorem executes : Executes P.access P.controls.controls P.wires P.limits := by
  intro R hR W hW
  rw [P.controls.range_controls] at hW
  apply subset_closure
  refine ⟨[LinearMap.toContinuousLinearMap (R.circuit P.wiring W)],?_,List.prod_singleton⟩
  intro b hb
  rw [List.mem_singleton] at hb
  exact ⟨R,hR,W,hW,hb⟩

/-- In affine dimension at least two, one compact connected group in
the closure of these words is transitive on the operational boundary. -/
theorem connected (hd : 2 ≤ finrank ℝ K.Dir) :
    ∃ M : LocalGroup P.limits, ∀ x y, (x ∈ K.K ∧ ¬K.Full x) → (y ∈ K.K ∧ ¬K.Full y) →
      ∃ g, M.op g x = y := by
  letI := P.controls.compact P.pairCompact
  obtain ⟨m,hm⟩ := P.two.anchor.1
  exact P.registry.connected_action P.wires P.channels P.executes P.compact hm hd

end Registration
end Distinctions.Memory
