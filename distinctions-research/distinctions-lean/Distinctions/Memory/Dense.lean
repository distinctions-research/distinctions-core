module

public import Distinctions.Memory.Geometry

@[expose] public section

/-!
# Extending registration from dense tests

For a fixed blank and pointer convention, the input and the opposite
preparation may both move as the gate varies. All three range over compact
sets. Projecting the closed calibration equations onto the input therefore
preserves closedness. A finite set of conventions can be handled at once.
-/

noncomputable section
namespace Distinctions.Memory
open Set
variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H}

namespace Reader
variable (R : Reader D) (P : ClosedControls H)

/-- Retain the apparatus and replace only the reversible gate. -/
def withGate (g : Gate H) : Reader D := {R with gate := g}

def calibrated : Set V :=
  {x ∈ K.K | ∃ g, P.allowed g ∧ (R.withGate g).pointer x = R.r ∧
    ∃ y ∈ K.K, (R.withGate g).pointer y = R.s}

theorem continuous_pointer :
    Continuous (fun p : V × P.Carrier => (R.withGate p.2.val).pointer p.1) := by
  have h₁ : Continuous (fun p : V × P.Carrier => D.prod p.1 R.blank) :=
    (D.prod.flip R.blank).continuous_of_finiteDimensional.comp continuous_fst
  have h₂ : Continuous (fun p : V × P.Carrier => (P.point p.2).1) :=
    P.embedding.continuous.fst.comp continuous_snd
  exact D.right.continuous_of_finiteDimensional.comp (h₂.clm_apply h₁)

theorem compact_calibrated (hc : IsCompact K.K) (hp : IsCompact H.K) :
    IsCompact (R.calibrated P) := by
  letI := P.compact hp
  let T := V × V × P.Carrier
  let f : T → V := fun p => (R.withGate p.2.2.val).pointer p.1
  let h : T → V := fun p => (R.withGate p.2.2.val).pointer p.2.1
  have hf : Continuous f :=
    (R.continuous_pointer P).comp (continuous_fst.prodMk continuous_snd.snd)
  have hh : Continuous h := (R.continuous_pointer P).comp continuous_snd
  let S := (K.K ×ˢ K.K ×ˢ (univ : Set P.Carrier)) ∩
    {p : T | f p = R.r ∧ h p = R.s}
  have hs : IsCompact S := (hc.prod (hc.prod isCompact_univ)).inter_right
    ((isClosed_eq hf continuous_const).inter (isClosed_eq hh continuous_const))
  have he : R.calibrated P = Prod.fst '' S := by
    ext x
    constructor
    · rintro ⟨hx,g,hg,hr,y,hy,hs'⟩
      exact ⟨(x,y,⟨g,hg⟩),⟨⟨hx,hy,mem_univ _⟩,hr,hs'⟩,rfl⟩
    · rintro ⟨⟨x,y,g⟩,⟨⟨hx,hy,_⟩,hr,hs'⟩,rfl⟩
      exact ⟨hx,g.val,g.property,hr,y,hy,hs'⟩
  rw [he]
  exact hs.image continuous_fst

theorem closed_calibrated (hc : IsCompact K.K) (hp : IsCompact H.K) :
    IsClosed (R.calibrated P) :=
  (R.compact_calibrated P hc hp).isClosed

end Reader

namespace Dense
variable (P : ClosedControls H) {ι : Type} [Finite ι] (T : ι → Reader D)

/-- Take ι = Bool for the two orientations of a fixed pointer. A sequence
of exact readers converging on an input may switch labels arbitrarily. -/
theorem cover (hc : IsCompact K.K) (hp : IsCompact H.K)
    (available : Reader D → Prop)
    (happ : ∀ i g, P.allowed g → available ((T i).withGate g))
    (hd : {x ∈ K.K | ¬K.Full x} ⊆ closure (⋃ i, (T i).calibrated P)) :
    ∀ x ∈ K.K, ¬K.Full x → ∃ R, available R ∧ R.pointer x = R.r ∧
      ∃ y ∈ K.K, R.pointer y = R.s := by
  have hclosed := isClosed_iUnion_of_finite (fun i => (T i).closed_calibrated P hc hp)
  rw [hclosed.closure_eq] at hd
  intro x hx hn
  obtain ⟨i,_,g,hg,hr,y,hy,hs⟩ := mem_iUnion.mp (hd ⟨hx,hn⟩)
  exact ⟨(T i).withGate g,happ i g hg,hr,y,hy,hs⟩

/-- A compact image can also absorb errors in both pointer values.
The middle and last coordinates retain their vector residuals, avoiding
any preferred metric or scalar decoder. -/
def observations (R : Reader D) : Set (V × V × V) :=
  (fun p : V × V × P.Carrier =>
    (p.1, (R.withGate p.2.2.val).pointer p.1 - R.r,
      (R.withGate p.2.2.val).pointer p.2.1 - R.s)) ''
  (K.K ×ˢ K.K ×ˢ univ)

theorem compact_observations (R : Reader D) (hc : IsCompact K.K) (hp : IsCompact H.K) :
    IsCompact (observations P R) := by
  letI := P.compact hp
  have hf : Continuous (fun p : V × V × P.Carrier => (R.withGate p.2.2.val).pointer p.1) :=
    (R.continuous_pointer P).comp (continuous_fst.prodMk continuous_snd.snd)
  have hh : Continuous (fun p : V × V × P.Carrier => (R.withGate p.2.2.val).pointer p.2.1) :=
    (R.continuous_pointer P).comp continuous_snd
  exact (hc.prod (hc.prod isCompact_univ)).image
    (continuous_fst.prodMk ((hf.sub continuous_const).prodMk (hh.sub continuous_const)))

theorem approximate (hc : IsCompact K.K) (hp : IsCompact H.K) {x : V}
    (hx : (x,0,0) ∈ closure (⋃ i, observations P (T i))) :
    x ∈ ⋃ i, (T i).calibrated P := by
  have hclosed := isClosed_iUnion_of_finite
    (fun i => (compact_observations P (T i) hc hp).isClosed)
  rw [hclosed.closure_eq] at hx
  obtain ⟨i,⟨a,b,g⟩,⟨ha,hb,_⟩,he⟩ := mem_iUnion.mp hx
  simp only [Prod.mk.injEq,sub_eq_zero] at he
  obtain ⟨rfl,hr,hs⟩ := he
  exact mem_iUnion.mpr ⟨i,ha,g.val,g.property,hr,b,hb,hs⟩

/-- The tested inputs can be merely dense and the trials on each one
may only converge to exact calibration. The two limits need no common rate. -/
theorem dense_approximate (hc : IsCompact K.K) (hp : IsCompact H.K) {s : Set V}
    (hs : {x ∈ K.K | ¬K.Full x} ⊆ closure s)
    (ht : ∀ x ∈ s, (x,0,0) ∈ closure (⋃ i, observations P (T i))) :
    {x ∈ K.K | ¬K.Full x} ⊆ closure (⋃ i, (T i).calibrated P) :=
  hs.trans (closure_mono fun x hx => approximate P T hc hp (ht x hx))

/-- Use a finite family of apparatus conventions and all the allowed
gate substitutions to construct the registration hypothesis directly.
The decoding assumptions are evaluated in that same closed theory. -/
def registration (hc : IsCompact K.K) (hp : IsCompact H.K) (W : Wiring D P.allowed)
    (binary : (V →ₗ[ℝ] ℝ) → Prop) (ternary : (V → ℝ × ℝ × ℝ) → Prop)
    (two : ∃ x ∈ K.K, ∃ y ∈ K.K, ∃ e, binary e ∧ e x = 1 ∧ e y = 0)
    (canRead : ∀ i g, P.allowed g → binary ((T i).withGate g).effect)
    (sequential : ∀ i g e, P.allowed g → binary e → ternary (((T i).withGate g).decode e))
    (capacity : ∀ d, ternary d → ∀ x ∈ K.K, ∀ y ∈ K.K, ∀ z ∈ K.K,
      d x = (1,0,0) → d y = (0,1,0) → d z = (0,0,1) → False)
    (residual : ∀ i, ∀ z ∈ H.K, K.Positive ((D.left - (T i).retain) z))
    (hd : {x ∈ K.K | ¬K.Full x} ⊆ closure (⋃ i, (T i).calibrated P)) :
    Registration D := by
  let available (R : Reader D) := ∃ i g, P.allowed g ∧ R = (T i).withGate g
  let A : Access D :=
    { available := available
      binary := binary
      ternary := ternary
      can_read := by
        rintro _ ⟨i,g,hg,rfl⟩
        exact canRead i g hg
      sequential := by
        rintro _ e ⟨i,g,hg,rfl⟩
        exact sequential i g e hg
      capacity := capacity
      cover := cover P T hc hp available (fun i g hg => ⟨i,g,hg,rfl⟩) hd }
  refine ⟨hc,hp,A,two,P,W,?_,?_,range T,countable_range _,?_⟩
  · rintro _ ⟨i,g,hg,rfl⟩
    exact hg
  · rintro _ ⟨i,g,_,rfl⟩
    exact residual i
  · rintro _ ⟨i,g,_,rfl⟩
    exact ⟨T i,mem_range_self _,rfl,rfl,rfl⟩

end Dense
end Distinctions.Memory
