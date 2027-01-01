module

public import Distinctions.Memory.Circuit
public import Distinctions.Memory.Controls
public import Distinctions.Memory.Orbit
public import Distinctions.Memory.RoundBoundary

@[expose] public section

/-!
# Turning registration coverage into countably many critical values

A label fixes a blank, a reported pointer and a retaining operation.
Changing the gate does not change the ambient formula for this label.
The set of gates that work as readers may be quite irregular.
-/

noncomputable section
namespace Distinctions.Memory
open Set Branch
variable {V J G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ J] [Group G] [TopologicalSpace G]
  {K : Body V} {H : Body J} {D : Pair K H}

def Reader.Same (R T : Reader D) :=
  R.blank = T.blank ∧ R.r = T.r ∧ R.retain = T.retain

theorem Reader.same_formula {R T : Reader D} (h : R.Same T) (m : V) :
    R.ambient m = T.ambient m := by
  funext z
  simp only [Reader.ambient,Reader.matrix,h.1,h.2.1,h.2.2]

/-- The two named outcomes of one apparatus give at most two templates.
Even countably many are allowed. The residual branch hypothesis says
the unselected data, with its actual mass, is positive. -/
structure Registry (A : Access D) (U : Controls G H) where
  legal : ∀ R, A.available R → R.gate ∈ range U.gate
  residual : ∀ R, A.available R → ∀ z ∈ H.K, K.Positive ((D.left - R.retain) z)
  labels : Set (Reader D)
  small : labels.Countable
  template : ∀ R, A.available R → ∃ T ∈ labels, R.Same T

namespace Registry
variable {A : Access D} {U : Controls G H} (W : Registry A U)

def atLabel (T : Reader D) : Set (Op J × Op J) :=
  {z | ∃ R : Reader D, A.available R ∧ R.Same T ∧ z = Reader.point R.gate ∧
    ∃ x ∈ K.K, ∃ y ∈ K.K, R.pointer x = R.r ∧ R.pointer y = R.s}

/-- A scalar observable is stationary at every calibrated reader along
all allowed two-sided variations of the gate. -/
def Stationary (A : Access D) (U : Controls G H) (f : V → ℝ) :=
  ∀ R : Reader D, A.available R → ∀ x ∈ K.K, R.pointer x = R.r → (∃ y ∈ K.K, R.pointer y = R.s) →
    ∀ (C : ℝ → Gate H) (F B : Op J), C 0 = R.gate → (∀ t, C t ∈ range U.gate) →
    HasDerivAt (Reader.moving C) F 0 → HasDerivAt (Reader.undo C) B 0 →
    fderiv ℝ f x (R.velocity x B F) = 0

variable [CompactSpace G] [IsTopologicalGroup G]

include W in
theorem label_countable (hc : IsCompact K.K) {m : V} (hm : K.Full m)
    {f : V → ℝ} (ha : ∀ x, AnalyticAt ℝ f x) (h : Stationary A U f) (T : Reader D) :
    ((f ∘ T.ambient m) '' atLabel (A:=A) T).Countable := by
  obtain ⟨ι,g,hg,he⟩ := Orbit.zero_set U.pair U.right U.right_continuous U.right_pair U.right_mem
  apply Critical.countable_constrained g hg he
  · rintro _ ⟨R,hR,_,rfl,_⟩
    obtain ⟨a,ha⟩ := W.legal R hR
    exact ⟨a,congrArg Reader.point ha⟩
  · rintro _ ⟨R,hR,ht,rfl,x,hx,y,hy,hr,hs⟩
    rw [← Reader.same_formula ht]
    exact (ha _).comp (R.analytic_selector hx hr (A.filter_eq hc hR hx hy hr hs)
      (R.full_effect_pos hx hr hm).ne')
  · rintro _ ⟨R,hR,ht,rfl,x,hx,y,hy,hr,hs⟩ c h₀ hd hpath
    obtain ⟨C,F,B,heq,hc',hmat,hf,hb⟩ := U.lift h₀ hd hpath
    have hrank := A.filter_eq hc hR hx hy hr hs
    have hp := (R.full_effect_pos hx hr hm).ne'
    have hsel := R.selector_deriv (Body.separates hc ⟨x,hx⟩) hx hr heq hf hb
      (fun t => W.residual R hR _ ((C t).fwd (D.valid hx R.ready.1))) hrank hp
    have h₀' : R.selector m (C 0) = x := by rw [heq,R.selector_eq hx hr hrank hp]
    have diff := (ha x).differentiableAt.hasFDerivAt
    rw [← h₀'] at diff
    have hv := diff.comp_hasDerivAt 0 hsel
    rw [h₀',h R hR x hx hr ⟨y,hy,hs⟩ C F B heq hc' hf hb] at hv
    simp only [Function.comp_apply, ← Reader.same_formula ht,hmat,Reader.ambient_gate]
    exact hv

include W in
theorem boundary_countable (hc : IsCompact K.K) {m : V} (hm : K.Full m)
    {f : V → ℝ} (ha : ∀ x, AnalyticAt ℝ f x) (h : Stationary A U f) :
    (f '' {x | x ∈ K.K ∧ ¬K.Full x}).Countable := by
  refine (W.small.biUnion (fun T _ => W.label_countable hc hm ha h T)).mono ?_
  rintro _ ⟨x,⟨hx,hn⟩,rfl⟩
  obtain ⟨R,hR,hr,y,hy,hs⟩ := A.cover x hx hn
  obtain ⟨T,hT,ht⟩ := W.template R hR
  refine mem_biUnion hT ⟨Reader.point R.gate,⟨R,hR,ht,rfl,x,hx,y,hy,hr,hs⟩,?_⟩
  rw [Function.comp_apply,← Reader.same_formula ht,Reader.ambient_gate,
    R.selector_eq hx hr (A.filter_eq hc hR hx hy hr hs) (R.full_effect_pos hx hr hm).ne']

include W in
theorem boundary_constant (hc : IsCompact K.K) {m : V} (hm : K.Full m)
    (hd : 2 ≤ Module.finrank ℝ K.Dir) {f : V → ℝ} (ha : ∀ x, AnalyticAt ℝ f x)
    (h : Stationary A U f) {x y : V}
    (hx : x ∈ K.K ∧ ¬K.Full x) (hy : y ∈ K.K ∧ ¬K.Full y) : f x = f y :=
  countable_constant (Body.boundary_connected hc hm hd).isConnected.isPreconnected
    (continuous_iff_continuousAt.mpr (fun x => (ha x).continuousAt)).continuousOn
    (W.boundary_countable hc hm ha h) hx hy

end Registry
end Distinctions.Memory
