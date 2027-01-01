module

public import Distinctions.Observer.QuantumDate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-!
# Recovering the writer and reader from two uses of one collision

The material is a pair of exposed bits and an arbitrary private system.
A fixed next input gives a reader on that entire space. We represent the
intermediate memory by what remains after feeding the first basis letter.
The recovered writer is meaningful on the span of those occupied slices.
Its extension outside that span has no physical claim.
-/

noncomputable section
namespace Distinctions.Observer.CollisionCut

open PerfectVisit QuantumDate
open scoped InnerProductSpace

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

abbrev Material (K : Type*) := Word → K
abbrev Memory (K : Type*) := PiLp 2 (fun _ : Word => K)

def pack : Material K ≃ₗ[ℂ] Memory K := (WithLp.linearEquiv 2 ℂ _).symm

theorem pack_inner (u v : Material K) :
    ⟪pack u, pack v⟫_ℂ = ∑ p, ⟪u p, v p⟫_ℂ := by
  rw [PiLp.inner_apply]
  rfl

/-- Blocks of a fixed collision, indexed by the incoming and outgoing
public bits. The inner product identity is the column isometry condition. -/
structure Collision (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  U : Bool → Bool → Material K →ₗ[ℂ] Material K
  columns : ∀ x z u v,
    (∑ y, ∑ p, ⟪U x y u p, U z y v p⟫_ℂ) =
      if x = z then ∑ p, ⟪u p, v p⟫_ℂ else 0

variable (C : Collision K)

/-- Three clean tests. With the next input fixed at zero, opposite
answers vanish and a plus input has no minus component. -/
structure Clean (s : Submodule ℂ (Material K)) : Prop where
  wrong : ∀ u ∈ s, ∀ x y, C.U false (!x) (C.U x y u) = 0
  plus : ∀ u ∈ s, ∀ y,
    C.U false false (C.U false y u + C.U true y u) =
    C.U false true (C.U false y u + C.U true y u)

def reader (y : Bool) : Material K →ₗ[ℂ] Memory K :=
  pack.toLinearMap.comp (C.U false y)

theorem reader_split (u v : Material K) :
    ∑ p, ⟪u p, v p⟫_ℂ =
      ⟪reader C false u, reader C false v⟫_ℂ + ⟪reader C true u, reader C true v⟫_ℂ := by
  change _ = ⟪pack _, pack _⟫_ℂ + ⟪pack _, pack _⟫_ℂ
  rw [pack_inner, pack_inner]
  simpa [Fintype.sum_bool,add_comm] using (C.columns false false u v).symm

def R : Material K →ₗ[ℂ] Bool → Material K := LinearMap.pi (C.U false)

theorem reader_ker : LinearMap.ker (R C) = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  have hz (y) : C.U false y u = 0 := congrFun hu y
  have hp : pack u = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [pack_inner, reader_split C]
    simp [reader,hz]
  exact pack.injective (hp.trans (map_zero _).symm)

def restore : (Bool → Material K) →ₗ[ℂ] Material K :=
  Classical.choose ((R C).exists_leftInverse_of_injective (reader_ker C))

theorem restore_reader (u : Material K) : restore C (R C u) = u :=
  LinearMap.congr_fun (Classical.choose_spec
    ((R C).exists_leftInverse_of_injective (reader_ker C))) u

def writer (x : Bool) : Memory K →ₗ[ℂ] Material K :=
  (restore C).comp ((LinearMap.single ℂ (fun _ : Bool => Material K) x).comp
    ((C.U false false).comp pack.symm.toLinearMap))

/-- A reader and writer of the exact type used for the scheduling bound. -/
def day : Day (Memory K) K := ⟨writer C, reader C, reader_split C⟩

variable {C} {s : Submodule ℂ (Material K)}

theorem common_remainder (hc : Clean C s) (u : Material K) (hu : u ∈ s) (y : Bool) :
    C.U false false (C.U false y u) = C.U false true (C.U true y u) := by
  have hp := hc.plus u hu y
  have hf := hc.wrong u hu false y
  have ht := hc.wrong u hu true y
  simp only [Bool.not_false,Bool.not_true] at hf ht
  rwa [map_add,map_add,ht,hf,add_zero,zero_add] at hp

theorem insert (hc : Clean C s) (u : Material K) (hu : u ∈ s) (x y : Bool) :
    R C (C.U x y u) = Pi.single x (C.U false false (C.U false y u)) := by
  funext z
  change C.U false z (C.U x y u) = _
  rw [Pi.single_apply]
  by_cases hx : z = x
  · rw [if_pos hx,hx]
    cases x
    · rfl
    exact (common_remainder hc u hu y).symm
  rw [if_neg hx, Bool.eq_not_of_ne hx, hc.wrong u hu]

/-- Each slice of the physical collision factors through the same pair
of linear maps. No restriction is placed on the next output y. -/
theorem factor (hc : Clean C s) (u : Material K) (hu : u ∈ s) (x y : Bool) :
    (day C).write x ((day C).read y u) = C.U x y u := by
  change restore C (Pi.single x (C.U false false (pack.symm (pack (C.U false y u))))) = _
  rw [LinearEquiv.symm_apply_apply, ← insert hc u hu x y, restore_reader]

/-- The occupied memory at this cut. -/
def occupied (C : Collision K) (s : Submodule ℂ (Material K)) : Support (Memory K) :=
  Submodule.span ℂ {h | ∃ u ∈ s, ∃ y, h = (day C).read y u}

theorem read_mem (C : Collision K) {u : Material K} (hu : u ∈ s) (y : Bool) :
    (day C).read y u ∈ occupied C s :=
  Submodule.subset_span ⟨u,hu,y,rfl⟩

theorem read_write (hc : Clean C s) (x y : Bool) (h : Memory K) (hh : h ∈ occupied C s) :
    (day C).read y ((day C).write x h) =
    if y = x then (day C).read false (pack.symm h) else 0 := by
  induction hh using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨u,hu,i,rfl⟩ := hv
    rw [factor hc u hu]
    change pack (C.U false y (C.U x i u)) =
      if y = x then pack (C.U false false (pack.symm (pack (C.U false i u)))) else 0
    have hi := congrFun (insert hc u hu x i) y
    rw [Pi.single_apply] at hi
    change C.U false y (C.U x i u) = _ at hi
    rw [hi,LinearEquiv.symm_apply_apply]
    split <;> simp
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add,map_add,ha,hb,map_add,map_add]
    split <;> simp
  | smul a b _ hb =>
    rw [map_smul,map_smul,hb,map_smul,map_smul]
    split <;> simp

theorem base_write (hc : Clean C s) (h : Memory K) (hh : h ∈ occupied C s) :
    (day C).write false h = pack.symm h := by
  induction hh using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨u,hu,y,rfl⟩ := hv
    rw [factor hc u hu]
    exact (LinearEquiv.symm_apply_apply pack (C.U false y u)).symm
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,ha,hb,map_add]
  | smul a b _ hb => rw [map_smul,hb,map_smul]

theorem remainder_inner (hc : Clean C s) {h k : Memory K}
    (hh : h ∈ occupied C s) (hk : k ∈ occupied C s) :
    ⟪(day C).read false (pack.symm h), (day C).read false (pack.symm k)⟫_ℂ =
      ⟪h,k⟫_ℂ := by
  have hi := (day C).split ((day C).write false h) ((day C).write false k)
  simp only [read_write hc false _ h hh, read_write hc false _ k hk,
    if_true, Bool.true_eq_false, if_false, inner_zero_right, add_zero] at hi
  rw [← hi, base_write hc h hh, base_write hc k hk, ← pack_inner,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- All four blocks of the writer's inner product matrix on the occupied span. -/
theorem writer_inner (hc : Clean C s) (x z : Bool) {h k : Memory K}
    (hh : h ∈ occupied C s) (hk : k ∈ occupied C s) :
    (∑ p, ⟪(day C).write x h p, (day C).write z k p⟫_ℂ) =
      if x = z then ⟪h,k⟫_ℂ else 0 := by
  rw [(day C).split, read_write hc _ _ h hh, read_write hc _ _ k hk,
    read_write hc _ _ h hh, read_write hc _ _ k hk]
  cases x <;> cases z <;> simp [remainder_inner hc hh hk]

theorem writer_live (hc : Clean C s) {h : Memory K} (hh : h ∈ occupied C s)
    (hn : h ≠ 0) (x : Bool) : (day C).write x h ≠ 0 := by
  intro hz
  have hi := writer_inner hc x x hh hh
  rw [hz, if_pos rfl] at hi
  exact hn (inner_self_eq_zero.mp (by simpa only [Pi.zero_apply,inner_zero_right,Finset.sum_const_zero] using hi.symm))

/-- The old output and the purifying reference are retained in the
erasure test. The two old output coordinates and two incoming vectors
may therefore be chosen independently in each equality. -/
structure Erased (C : Collision K) (s : Submodule ℂ (Material K)) : Prop where
  equal : ∀ u ∈ s, ∀ v ∈ s, ∀ i j x,
    mix (C.U false i u) (C.U false j v) x =
    mix (C.U true i u) (C.U true j v) x
  cross : ∀ u ∈ s, ∀ v ∈ s, ∀ i j x,
    mix (C.U false i u) (C.U true j v) x = 0

private theorem mix_add_l (u v w : Material K) (x : K) :
    mix (u+v) w x = mix u w x + mix v w x := by
  simp only [mix, Pi.add_apply, inner_add_left, add_smul, Finset.sum_add_distrib]

private theorem mix_add_r (u v w : Material K) (x : K) :
    mix u (v+w) x = mix u v x + mix u w x := by
  simp only [mix, Pi.add_apply, smul_add, Finset.sum_add_distrib]

private theorem mix_mul_l (a : ℂ) (u v : Material K) (x : K) :
    mix (a • u) v x = (starRingEnd ℂ) a • mix u v x := by
  simp only [mix, Pi.smul_apply, inner_smul_left, mul_smul, Finset.smul_sum]

private theorem mix_mul_r (a : ℂ) (u v : Material K) (x : K) :
    mix u (a • v) x = a • mix u v x := by
  simp only [mix, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- Propagate the reference block identities to arbitrary coherent
superpositions of memory slices. -/
theorem erase_slices (hc : Clean C s) (he : Erased C s) {h k : Memory K}
    (hh : h ∈ occupied C s) (hk : k ∈ occupied C s) (x : K) :
    mix ((day C).write false h) ((day C).write false k) x =
      mix ((day C).write true h) ((day C).write true k) x ∧
    mix ((day C).write false h) ((day C).write true k) x = 0 := by
  induction hh using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨u,hu,i,rfl⟩ := hv
    induction hk using Submodule.span_induction with
    | mem _ hw =>
      obtain ⟨v,hw,j,rfl⟩ := hw
      simp only [factor hc u hu, factor hc v hw]
      exact ⟨he.equal u hu v hw i j x, he.cross u hu v hw i j x⟩
    | zero => simp [mix]
    | add _ _ _ _ ha hb =>
      simp only [map_add,mix_add_r,ha.1,hb.1,ha.2,hb.2,zero_add,and_self]
    | smul _ _ _ hb =>
      simp only [map_smul,mix_mul_r,hb.1,hb.2,smul_zero,and_self]
  | zero => simp [mix]
  | add _ _ _ _ ha hb =>
    simp only [map_add,mix_add_l,ha.1,hb.1,ha.2,hb.2,zero_add,and_self]
  | smul _ _ _ hb =>
    simp only [map_smul,mix_mul_l,hb.1,hb.2,smul_zero,and_self]

theorem valid (hc : Clean C s) (he : Erased C s)
    {t : Support (Memory K)} (ht : t ≤ occupied C s) : Valid (day C) t where
  privateOn _ hh := ⟨fun x => (erase_slices hc he (ht hh) (ht hh) x).1,
    fun x => (erase_slices hc he (ht hh) (ht hh) x).2⟩
  live _ hh hn := writer_live hc (ht hh) hn

/-- Memory after one specified old answer. -/
def slice (C : Collision K) (s : Submodule ℂ (Material K)) (y : Bool) : Support (Memory K) :=
  s.map ((day C).read y)

theorem slice_le (C : Collision K) (s : Submodule ℂ (Material K)) (y : Bool) :
    slice C s y ≤ occupied C s := by
  rintro _ ⟨u,hu,rfl⟩
  exact read_mem C hu y

theorem valid_slice (hc : Clean C s) (he : Erased C s) (y : Bool) :
    Valid (day C) (slice C s y) :=
  valid hc he (slice_le C s y)

theorem some_slice (C : Collision K) (hs : s ≠ ⊥) :
    ∃ y, slice C s y ≠ ⊥ := by
  obtain ⟨u,hu,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
  obtain ⟨y,hy⟩ := QuantumDate.reader_live (day C) u hn
  exact ⟨y,fun hz => hy ((Submodule.mem_bot ℂ).mp
    (hz ▸ (show (day C).read y u ∈ slice C s y from ⟨u,hu,rfl⟩)))⟩

theorem shows_iff (hc : Clean C s) (y x : Bool) (p : Word) :
    Shows (day C) (slice C s y) x p ↔ ∃ u ∈ s, C.U x y u p ≠ 0 := by
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,hn⟩
    exact ⟨u,hu,by rwa [← factor hc u hu]⟩
  · rintro ⟨u,hu,hn⟩
    exact ⟨_,⟨u,hu,rfl⟩,by rwa [factor hc u hu]⟩

/-- Support entering the next collision, computed directly on physical
material. y is the old answer and x the fresh input. -/
def after (C : Collision K) (b : Bool) (s : Submodule ℂ (Material K))
    (y x : Bool) (e : Exposure) : Submodule ℂ (Material K) :=
  Submodule.span ℂ {w | ∃ u ∈ s, ∃ i, w = hit b (component e i) (C.U x y u)}

/-- The conditional transition on the extracted memory agrees with
taking the next physical slice. The reset index remains unobserved. -/
theorem next_slice (hc : Clean C s) (b y x : Bool) (e : Exposure) (z : Bool) :
    nextState (day C) b (slice C s y) x e z = slice C (after C b s y x e) z := by
  rw [nextState, slice, slice, after, Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,i,rfl⟩
    rw [factor hc u hu]
    exact ⟨_,⟨u,hu,i,rfl⟩,rfl⟩
  · rintro ⟨_,⟨u,hu,i,rfl⟩,rfl⟩
    exact ⟨_,⟨u,hu,rfl⟩,i,by rw [factor hc u hu]⟩

theorem possible_iff (hc : Clean C s) (b y x : Bool) (e : Exposure) (z : Bool) :
    Possible (day C) b (slice C s y) x e z ↔
      ∃ u ∈ s, ∃ i, C.U false z (hit b (component e i) (C.U x y u)) ≠ 0 := by
  rw [← not_iff_not, impossible]
  push_neg
  constructor
  · intro h u hu i
    have hv := h _ (show (day C).read y u ∈ slice C s y from ⟨u,hu,rfl⟩) i
    rw [factor hc u hu] at hv
    exact pack.injective (hv.trans (map_zero _).symm)
  · rintro h _ ⟨u,hu,rfl⟩ i
    rw [factor hc u hu]
    change pack (C.U false z _) = 0
    rw [h u hu, map_zero]

end Distinctions.Observer.CollisionCut
