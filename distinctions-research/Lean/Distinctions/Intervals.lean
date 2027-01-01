module

public import Distinctions.Observers

@[expose] public section

/-!
Minimal change on legal Boolean spaces.  The hypotheses separate finite
enumeration, injectivity of coordinates, and surjectivity of the abstraction.
-/

namespace Distinctions.Intervals
open Distinctions.Observers

variable {X Y I J K : Type}

/-- On a Boolean chart c, t is between x and z when each of its coordinates
agrees with at least one endpoint. This is support inclusion from x. -/
def Between (c : X → I → Bool) (x z t : X) :=
  ∀ i, c t i = c x i ∨ c t i = c z i

def Before (c : X → I → Bool) (x t z : X) :=
  Between c x z t ∧ t ≠ z

variable {c : X → I → Bool} {d : Y → J → Bool} {p : X → Y}

theorem left (c : X → I → Bool) (x z : X) : Between c x z x :=
  fun _ => Or.inl rfl

theorem right (c : X → I → Bool) (x z : X) : Between c x z z :=
  fun _ => Or.inr rfl

theorem swap {x z t : X} (h : Between c x z t) : Between c z x t :=
  fun i => (h i).symm

theorem merge {x z u v t : X} (hu : Between c x z u)
    (hv : Between c x z v) (ht : Between c u v t) : Between c x z t := by
  intro i
  rcases ht i with a | b
  · rw [a]
    exact hu i
  · rw [b]
    exact hv i

theorem down {x z t u : X} (ht : Between c x z t) (hu : Between c x t u) :
    Between c x z u := merge (left c _ _) ht hu

theorem antisymm (hc : Function.Injective c) {x t z : X}
    (a : Between c x z t) (b : Between c x t z) : t = z := by
  apply hc
  funext i
  rcases a i with e | e
  · rcases b i with f | f
    · exact e.trans f.symm
    · exact f.symm
  · exact e

theorem before_strict (hc : Function.Injective c) (x : X) : Strict (Before c x) := by
  constructor
  · exact fun _ h => h.2 rfl
  · intro a b d hab hbd
    refine ⟨down hbd.1 hab.1, ?_⟩
    rintro rfl
    exact hab.2 (antisymm hc hab.1 hbd.1)

/-- Support definitions with a proper containment, checking the chart convention. -/
theorem support_iff (hc : Function.Injective c) (x t z : X) :
    Before c x t z ↔
    (∀ i, c x i ≠ c t i → c x i ≠ c z i) ∧
    (∃ j, c x j ≠ c z j ∧ c x j = c t j) := by
  classical
  constructor
  · rintro ⟨h,ne⟩
    constructor
    · intro i nf
      have b := (h i).resolve_left (Ne.symm nf)
      exact fun e => nf (e.trans b.symm)
    · apply Classical.byContradiction
      intro no
      apply ne
      apply hc
      funext i
      rcases h i with a | a
      · have b : c x i = c z i := Classical.byContradiction (fun q => no ⟨i,q,a.symm⟩)
        exact a.trans b
      · exact a
  · rintro ⟨le,⟨j,ne,eq⟩⟩
    constructor
    · intro i
      have h := le i
      exact (show ∀ a b c : Bool, (a ≠ b → a ≠ c) → b = a ∨ b = c from by decide) _ _ _ h
    · rintro rfl
      exact ne eq

def ExactEverywhere (c : X → I → Bool) (d : Y → J → Bool) (p : X → Y) :=
  ∀ x, Exact (Before c x) (Before d (p x)) p

def Pairs (c : X → I → Bool) (d : Y → J → Bool) (p : X → Y) :=
  ∀ x v w, v ≠ w → Agrees (Before c x) (Before d (p x)) p (fun y => y = v ∨ y = w)

def Coverage (c : X → I → Bool) (d : Y → J → Bool) (p : X → Y) :=
  ∀ x z w, Between d (p x) (p z) w → ∃ t, Between c x z t ∧ p t = w

def ConvexImages (c : X → I → Bool) (d : Y → J → Bool) (p : X → Y) :=
  ∀ x z u v w, Between c x z u → Between c x z v →
    Between d (p u) (p v) w → ∃ t, Between c x z t ∧ p t = w

theorem exact_pairs (h : ExactEverywhere c d p) : Pairs c d p :=
  fun x _ _ _ => h x _

theorem pair_coverage (fin : Listed X) (hc : Function.Injective c)
    (hd : Function.Injective d) (h : Pairs c d p) : Coverage c d p := by
  intro x z w hw
  by_cases e : w = p z
  · exact ⟨z,right _ _ _,e.symm⟩
  obtain ⟨t,m,et⟩ := pair_covers fin (before_strict hc x) (before_strict hd _)
    (h x) z w ⟨hw,e⟩
  exact ⟨t,m.1,et⟩

theorem coverage_strict (h : Coverage c d p) (x : X) :
    Covers (Before c x) (Before d (p x)) p := by
  intro z w hw
  obtain ⟨t,m,e⟩ := h x z w hw.1
  exact ⟨t,⟨m,fun he => hw.2 (e.symm.trans (congrArg p he))⟩,e⟩

theorem convex_iff_coverage : ConvexImages c d p ↔ Coverage c d p := by
  constructor
  · intro h x z w
    exact h x z x z w (left c _ _) (right c _ _)
  · intro h x z u v w hu hv hw
    obtain ⟨t,ht,e⟩ := h u v w hw
    exact ⟨t,merge hu hv ht,e⟩

/-- A minimal lift's interval image cannot contain a strict extension of its label. -/
theorem avoid_upper (hc : Function.Injective c) (h : Coverage c d p)
    {x z t : X} (mz : FiberMin (Before c x) p (p z) z) (ht : Between c x z t)
    (better : Before d (p x) (p z) (p t)) : False := by
  obtain ⟨u,hu,e⟩ := h x t (p z) better.1
  refine mz.2 u ⟨down ht hu, ?_⟩ e
  intro eq
  subst u
  exact better.2 (congrArg p (antisymm hc hu ht))

/-- Quantifies just the abstract geometry used by the proof. -/
def Corners (d : Y → J → Bool) :=
  ∀ a v b, ¬ Between d a v b →
    ∃ y, Between d b v y ∧ Before d a v y

theorem full_corners : Corners (fun x : J → Bool => x) := by
  classical
  intro a v b hb
  have h : ∃ i, b i ≠ a i ∧ b i ≠ v i := by
    apply Classical.byContradiction
    intro no
    apply hb
    intro i
    by_cases f : b i = a i
    · exact Or.inl f
    · exact Or.inr (Classical.byContradiction (fun ne => no ⟨i,f,ne⟩))
  obtain ⟨j,ba,bv⟩ := h
  have av : a j = v j := by
    exact (show ∀ a b c : Bool, b ≠ a → b ≠ c → a = c from by decide) _ _ _ ba bv
  let y : J → Bool := fun i => if i = j then b j else v i
  refine ⟨y,?_,?_,?_⟩
  · intro i
    by_cases e : i = j
    · exact Or.inl (by simp [y,e])
    · exact Or.inr (by simp [y,e])
  · intro i
    by_cases e : i = j
    · exact Or.inl (by simp [e,av])
    · exact Or.inr (by simp [y,e])
  · intro eq
    apply bv
    have h := congrFun eq j
    simpa [y] using h.symm

/-- Boolean intervals §2. Every minimal lift attains the correct interval,
even in a restricted abstract space satisfying the corner condition. -/
theorem minimal_attains (hc : Function.Injective c) (cov : Coverage c d p)
    (corner : Corners d) {x z : X} (m : FiberMin (Before c x) p (p z) z) :
    ∀ t, Between c x z t → Between d (p x) (p z) (p t) := by
  intro t ht
  apply Classical.byContradiction
  intro outside
  obtain ⟨y,hy,hv⟩ := corner _ _ _ outside
  obtain ⟨u,hu,rfl⟩ := convex_iff_coverage.mpr cov x z t z y ht (right _ _ _) hy
  exact avoid_upper hc cov m hu hv

/-- This sufficiency test will also be used for the two-row theorem. -/
theorem exact_from_minimal (fin : Listed X) (hc : Function.Injective c)
    (onto : Function.Surjective p) (cov : Coverage c d p)
    (contained : ∀ x z, FiberMin (Before c x) p (p z) z →
      ∀ t, Between c x z t → Between d (p x) (p z) (p t)) :
    ExactEverywhere c d p := by
  intro x g v
  refine ⟨covers_sound (coverage_strict cov x),?_⟩
  intro hv
  obtain ⟨z,rfl⟩ := onto v
  obtain ⟨u,_,mu⟩ := descend fin (before_strict hc x) (fun t => p t = p z) (z := z) rfl
  have e : p u = p z := mu.1
  rw [← e] at hv ⊢
  have h : FiberMin (Before c x) p (p u) u := by rw [e]; exact mu
  refine ⟨u,rfl,hv.1,?_⟩
  intro t lt
  exact hv.2 _ ⟨contained _ _ h t lt.1,h.2 t lt⟩

theorem coverage_exact (fin : Listed X) (hc : Function.Injective c)
    (onto : Function.Surjective p) (corner : Corners d) (cov : Coverage c d p) :
    ExactEverywhere c d p :=
  exact_from_minimal fin hc onto cov (fun _ _ => minimal_attains hc cov corner)

/-- Theorem 1. Two-element goals suffice at every start. -/
theorem pairs_iff_exact (fin : Listed X) (hc : Function.Injective c)
    (onto : Function.Surjective p) (hd : Function.Injective d) (corner : Corners d) :
    Pairs c d p ↔ ExactEverywhere c d p :=
  ⟨fun h => coverage_exact fin hc onto corner (pair_coverage fin hc hd h), exact_pairs⟩

theorem convex_iff_exact (fin : Listed X) (hc : Function.Injective c)
    (onto : Function.Surjective p) (hd : Function.Injective d) (corner : Corners d) :
    ConvexImages c d p ↔ ExactEverywhere c d p :=
  ⟨fun h => coverage_exact fin hc onto corner (convex_iff_coverage.mp h),
    fun h => convex_iff_coverage.mpr (pair_coverage fin hc hd (exact_pairs h))⟩


section CompletionRows

def joinBits (a : X → I → Bool) (b : X → J → Bool) (x : X) : Sum I J → Bool
  | .inl i => a x i
  | .inr j => b x j

theorem between_join (a : X → I → Bool) (b : X → J → Bool) (x z t : X) :
    Between (joinBits a b) x z t ↔ Between a x z t ∧ Between b x z t := by
  constructor
  · intro h
    exact ⟨fun i => h (.inl i),fun j => h (.inr j)⟩
  · rintro ⟨ha,hb⟩ (i | j)
    · exact ha i
    · exact hb j

def detailed (a : X → I → Bool) (b : Y → J → Bool) (p : X → Y) :=
  joinBits a (fun x => b (p x))

def compressed (label : Y → Bool) (b : Y → J → Bool) :=
  joinBits (fun y (_ : Unit) => label y) b

/-- T5, in chart form. The exterior b is retained, the row bit is a
function of the interior a, and the restoration hypothesis is the equal-row
property: each occurrence of the same label permits that same interior.
The case of a constant label is included. -/
theorem t5 (a : X → I → Bool) (b : Y → J → Bool) (label : Y → Bool)
    (fin : Listed X) (onto : Function.Surjective p)
    (inj : Function.Injective (detailed a b p))
    (row : ∀ x y, a x = a y → label (p x) = label (p y))
    (restore : ∀ x w, label (p x) = label w → ∃ y, p y = w ∧ a y = a x) :
    ExactEverywhere (detailed a b p) (compressed label b) p := by
  apply exact_from_minimal fin inj onto
  · intro x z w hw
    have pair := (between_join _ _ _ _ _).mp hw
    rcases pair.1 () with e | e
    · obtain ⟨t,et,ea⟩ := restore x w e.symm
      refine ⟨t,(between_join _ _ _ _ _).mpr ⟨?_,?_⟩,et⟩
      · exact fun i => Or.inl (congrFun ea i)
      · change Between b (p x) (p z) (p t)
        rw [et]
        exact pair.2
    · obtain ⟨t,et,ea⟩ := restore z w e.symm
      refine ⟨t,(between_join _ _ _ _ _).mpr ⟨?_,?_⟩,et⟩
      · exact fun i => Or.inr (congrFun ea i)
      · change Between b (p x) (p z) (p t)
        rw [et]
        exact pair.2
  · intro x z m t ht
    obtain ⟨ha,hb⟩ := (between_join _ _ _ _ _).mp ht
    refine (between_join _ _ _ _ _).mpr ⟨?_,hb⟩
    intro j
    change label (p t) = label (p x) ∨ label (p t) = label (p z)
    by_cases f : label (p x) = label (p z)
    · obtain ⟨u,eu,au⟩ := restore x (p z) f
      have eq : u = z := by
        apply Classical.byContradiction
        intro ne
        refine m.2 u ⟨(between_join _ _ _ _ _).mpr ⟨?_,?_⟩,ne⟩ eu
        · exact fun i => Or.inl (congrFun au i)
        · exact fun i => Or.inr (congrFun (congrArg b eu) i)
      subst u
      apply Or.inl
      apply row
      funext i
      exact (ha i).elim (fun e => e) (fun e => e.trans (congrFun au i))
    · exact (show ∀ a b c : Bool, a ≠ b → c = a ∨ c = b from by decide) _ _ _ f

end CompletionRows


/-- For the full cube use the identity chart. -/
abbrev Cube (I : Type) := I → Bool

section Sensitivity

variable [DecidableEq I]

def flip (i : I) (x : Cube I) : Cube I :=
  fun j => if j = i then !(x i) else x j

@[simp] theorem flip_eq (i : I) (x : Cube I) : flip i x i = !(x i) := by simp [flip]

theorem flip_ne {i j : I} (h : j ≠ i) (x : Cube I) : flip i x j = x j := ite_eq_right h

@[simp] theorem flip_twice (i : I) (x : Cube I) : flip i (flip i x) = x := by
  funext j
  by_cases e : j = i
  · simp [e]
  · simp [flip,e]

theorem commute {i j : I} (e : i ≠ j) (x : Cube I) :
    flip i (flip j x) = flip j (flip i x) := by
  funext k
  by_cases a : k = i
  · simp [a, flip_ne e]
  by_cases b : k = j
  · simp [b,flip_ne (Ne.symm e)]
  simp [flip,a,b]

abbrev Face (I : Type) := Cube I → Bool

def Closed (F : Face I) :=
  ∀ x z t, F x = true → F z = true → Between id x z t → F t = true

def Varies (F : Face I) (i : I) :=
  ∃ x, F x = true ∧ F (flip i x) = true

def Active (F : Face I) (f : Cube I → Bool) (i : I) :=
  ∃ x, F x = true ∧ F (flip i x) = true ∧ f x ≠ f (flip i x)

def Shared (F : Face I) (f g : Cube I → Bool) :=
  ∃ i, Active F f i ∧ Active F g i

theorem flip_closed {F : Face I} (hf : Closed F) {i : I} (vi : Varies F i)
    {x : Cube I} (hx : F x = true) : F (flip i x) = true := by
  obtain ⟨y,hy,hy'⟩ := vi
  have e : ∃ z, F z = true ∧ z i = !(x i) := by
    by_cases h : y i = x i
    · exact ⟨_,hy',by simp [h]⟩
    · exact ⟨_,hy,(show ∀ a b : Bool, a ≠ b → a = !b from by decide) _ _ h⟩
  obtain ⟨z,hz,ez⟩ := e
  apply hf _ _ _ hx hz
  intro j
  by_cases h : j = i
  · exact Or.inr (by simp [h,ez])
  · exact Or.inl (flip_ne h x)

/-- If two points in a face have different outputs, some differing input
has a witnessing edge entirely within that face. -/
theorem active_of_change (hi : Listed I) {F : Face I} (hf : Closed F)
    (f : Cube I → Bool) (x z : Cube I) (hx : F x = true) (hz : F z = true)
    (ne : f x ≠ f z) : ∃ i, x i ≠ z i ∧ Active F f i := by
  classical
  obtain ⟨l,hl⟩ := hi
  have hs : ∀ i, x i ≠ z i → i ∈ l := fun i _ => hl i
  clear hl
  induction l generalizing x with
  | nil =>
    exfalso
    apply ne
    apply congrArg f
    funext i
    exact Classical.byContradiction (fun e => List.not_mem_nil (hs i e))
  | cons i l ih =>
    by_cases e : x i = z i
    · exact ih x hx ne (fun j h => (List.mem_cons.mp (hs j h)).resolve_left
        (fun eq => h (by rw [eq];exact e)))
    have ei : flip i x i = z i := by
      rw [flip_eq]
      exact (show ∀ a b : Bool, a ≠ b → (!a) = b from by decide) _ _ e
    have hflip : F (flip i x) = true := by
      apply hf _ _ _ hx hz
      intro j
      by_cases b : j = i
      · subst j
        exact Or.inr ei
      · exact Or.inl (flip_ne b x)
    by_cases v : f x = f (flip i x)
    · have diff : f (flip i x) ≠ f z := fun g => ne (v.trans g)
      have prev : ∀ j, flip i x j ≠ z j → j ≠ i ∧ x j ≠ z j := by
        intro j h
        have n : j ≠ i := by rintro rfl; exact h ei
        exact ⟨n,by rwa [flip_ne n] at h⟩
      obtain ⟨j,hj,a⟩ := ih _ hflip diff (fun j h =>
        (List.mem_cons.mp (hs j (prev j h).2)).resolve_left (prev j h).1)
      exact ⟨j,(prev j hj).2,a⟩
    · exact ⟨i,e,x,hx,hflip,v⟩

def DisjointInputs (P : Cube I → Cube J) :=
  ∀ j k, j ≠ k → ¬ Shared (fun _ => true) (fun u => P u j) (fun u => P u k)

omit [DecidableEq I] in
theorem all_closed : Closed (fun _ : Cube I => true) := fun _ _ _ _ _ _ => rfl

theorem disjoint_coverage (hi : Listed I) {P : Cube I → Cube J}
    (h : DisjointInputs P) : Coverage id id P := by
  classical
  intro x z w hw
  let useZ := fun i => ∃ j, w j = P z j ∧
    Active (fun _ => true) (fun t => P t j) i
  let t := fun i => if useZ i then z i else x i
  refine ⟨t,?_,?_⟩
  · intro i
    by_cases b : useZ i <;> simp [t,b]
  funext j
  by_cases want : w j = P z j
  · rw [want]
    apply Classical.byContradiction
    intro diff
    obtain ⟨i,e,a⟩ := active_of_change hi all_closed (fun u => P u j) t z rfl rfl diff
    exact e (ite_eq_left (show useZ i from ⟨j,want,a⟩))
  · rw [show w j = P x j from (hw j).resolve_right want]
    apply Classical.byContradiction
    intro diff
    obtain ⟨i,e,a⟩ := active_of_change hi all_closed (fun u => P u j) t x rfl rfl diff
    have takeZ : useZ i := Classical.byContradiction (fun n => e (ite_eq_right n))
    obtain ⟨k,hk,b⟩ := takeZ
    exact h j k (fun eq => want (by rw [eq];exact hk)) ⟨i,a,b⟩

theorem disjoint_exact (hi : Listed I) {P : Cube I → Cube J}
    (onto : Function.Surjective P) (h : DisjointInputs P) :
    ExactEverywhere id id P :=
  coverage_exact (listed_bits hi) (fun _ _ e => e) onto full_corners (disjoint_coverage hi h)

def Shrinks (A B : Face I) := (∀ x, A x = true → B x = true) ∧ A ≠ B

omit [DecidableEq I] in
theorem shrink_strict : Strict (@Shrinks I) := by
  constructor
  · exact fun _ h => h.2 rfl
  · intro a b c h k
    refine ⟨fun x e => k.1 x (h.1 x e), ?_⟩
    rintro rfl
    apply h.2
    funext x
    have u := h.1 x
    have v := k.1 x
    exact (show ∀ a b : Bool, (a = true → b = true) → (b = true → a = true) → a = b
      from by decide) _ _ u v

def slice (F : Face I) (i : I) (b : Bool) : Face I :=
  fun x => F x && (x i == b)

omit [DecidableEq I] in
@[simp] theorem slice_mem (F : Face I) (i : I) (b : Bool) (x : Cube I) :
    slice F i b x = true ↔ F x = true ∧ x i = b := by simp [slice]

omit [DecidableEq I] in
theorem slice_closed {F : Face I} (hf : Closed F) (i : I) (b : Bool) :
    Closed (slice F i b) := by
  intro x z t hx hz ht
  rw [slice_mem] at hx hz ⊢
  exact ⟨hf _ _ _ hx.1 hz.1 ht, (ht i).elim (fun e => e.trans hx.2) (fun e => e.trans hz.2)⟩

theorem slice_shrinks {F : Face I} {i : I} (v : Varies F i) (b : Bool) :
    Shrinks (slice F i b) F := by
  refine ⟨fun x h => ((slice_mem _ _ _ _).mp h).1, ?_⟩
  intro e
  obtain ⟨x,hx,hy⟩ := v
  have h := ((slice_mem _ _ _ _).mp (e.symm ▸ hx)).2
  have k : slice F i b (flip i x) = true := by rw [e];exact hy
  have k' := ((slice_mem _ _ _ _).mp k).2
  change x i = b at h
  simp [h] at k'


section Obstruction

variable {F : Face I} {f g : Cube I → Bool} {i : I} {x y : Cube I}

/-- On a smallest shared-input face, both functions cannot change along that
same input on two edges whose indices agree at another variable coordinate. -/
theorem opposite (hf : Closed F)
    (small : ∀ B : Face I, Shrinks B F → Closed B → ¬Shared B f g)
    (vi : Varies F i)
    (hx : F x = true) (hy : F y = true)
    (fx : f x ≠ f (flip i x)) (gy : g y ≠ g (flip i y))
    (j : I) (v : Varies F j) (n : j ≠ i) : x j ≠ y j := by
  intro e
  apply small _ (slice_shrinks v (x j)) (slice_closed hf _ _)
  refine ⟨i,⟨x,?_,?_,fx⟩,y,?_,?_,gy⟩
  · exact (slice_mem _ _ _ _).mpr ⟨hx,rfl⟩
  · exact (slice_mem _ _ _ _).mpr ⟨flip_closed hf vi hx,flip_ne n x⟩
  · exact (slice_mem _ _ _ _).mpr ⟨hy,e.symm⟩
  · exact (slice_mem _ _ _ _).mpr ⟨flip_closed hf vi hy,(flip_ne n y).trans e.symm⟩

theorem unique_edge (hf : Closed F)
    (small : ∀ B : Face I, Shrinks B F → Closed B → ¬Shared B f g)
    (vi : Varies F i)
    (hx : F x = true) (hy : F y = true)
    (fx : f x ≠ f (flip i x)) (gy : g y ≠ g (flip i y))
    {z : Cube I} (hz : F z = true) (gz : g z ≠ g (flip i z))
    {j : I} (n : j ≠ i) : y j = z j := by
  apply Classical.byContradiction
  intro diff
  have v : Varies F j := by
    refine ⟨y,hy,hf _ _ _ hy hz ?_⟩
    intro k
    by_cases e : k = j
    · subst k
      apply Or.inr
      change flip j y j = z j
      rw [flip_eq]
      exact (show ∀ a b : Bool, a ≠ b → (!a) = b from by decide) _ _ diff
    · exact Or.inl (flip_ne e y)
  have a := opposite hf small vi hx hy fx gy j v n
  have b := opposite hf small vi hx hz fx gz j v n
  exact diff ((show ∀ a b c : Bool, a ≠ b → a ≠ c → b = c from by decide) _ _ _ a b)

/-- If g varies in slice b, some coordinate of the face is ignored by f there. -/
theorem ignored_in_slice (hi : Listed I) (hf : Closed F)
    (small : ∀ B : Face I, Shrinks B F → Closed B → ¬Shared B f g)
    (vi : Varies F i) (b : Bool)
    (varies : ∃ x y, slice F i b x = true ∧ slice F i b y = true ∧ g x ≠ g y) :
    ∃ k, k ≠ i ∧ Varies F k ∧
      ∀ z, F z = true → z i = b → f z = f (flip k z) := by
  obtain ⟨u,v,hu,hv,diff⟩ := varies
  obtain ⟨k,dk,x,hx,hx',ne⟩ := active_of_change hi (slice_closed hf i b) g u v hu hv diff
  have n : k ≠ i := by
    rintro rfl
    exact dk (((slice_mem _ _ _ _).mp hu).2.trans ((slice_mem _ _ _ _).mp hv).2.symm)
  have vk : Varies F k :=
    ⟨_,((slice_mem _ _ _ _).mp hx).1,((slice_mem _ _ _ _).mp hx').1⟩
  refine ⟨k,n,vk,?_⟩
  intro z hz zi
  apply Classical.byContradiction
  intro notEq
  apply small _ (slice_shrinks vi b) (slice_closed hf _ _)
  exact ⟨k,⟨z,(slice_mem _ _ _ _).mpr ⟨hz,zi⟩,
    (slice_mem _ _ _ _).mpr ⟨flip_closed hf vk hz,(flip_ne (Ne.symm n) z).trans zi⟩,
    notEq⟩,x,hx,hx',ne⟩

/-- The two slices of f differ on one edge. If each ignored a coordinate,
a square (or a single edge) would transport f unchanged across that edge. -/
theorem constant_slice (hi : Listed I) (hf : Closed F)
    (small : ∀ B : Face I, Shrinks B F → Closed B → ¬Shared B f g)
    (vi : Varies F i) (hx : F x = true) (fx : f x ≠ f (flip i x))
    (hy : F y = true) (gy : g y ≠ g (flip i y)) :
    ∃ b, ∀ u v, slice F i b u = true → slice F i b v = true → g u = g v := by
  classical
  apply Classical.byContradiction
  intro nc
  have ch : ∀ b, ∃ u v, slice F i b u = true ∧ slice F i b v = true ∧ g u ≠ g v := by
    intro b
    apply Classical.byContradiction
    intro none
    exact nc ⟨b, fun u v a c => Classical.byContradiction (fun e => none ⟨u,v,a,c,e⟩)⟩
  obtain ⟨j,nj,vj,igj⟩ := ignored_in_slice hi hf small vi _ (ch (x i))
  obtain ⟨k,nk,vk,igk⟩ := ignored_in_slice hi hf small vi _ (ch (!(x i)))
  have eq : ∀ t, F t = true → ∀ l, l ≠ i → x l ≠ t l → f t = f (flip i t) := by
    intro t ht l n diff
    apply Classical.byContradiction
    intro ne
    have small' : ∀ B : Face I, Shrinks B F → Closed B → ¬Shared B g f :=
      fun B shr cl ⟨u,ag,af⟩ => small B shr cl ⟨u,af,ag⟩
    exact diff (unique_edge hf small' vi hy hx gy fx ht ne n)
  have hxk := flip_closed hf vk hx
  have hxj := flip_closed hf vj hx
  have h1 := igj x hx rfl
  have h2 := igk (flip i x) (flip_closed hf vi hx) (flip_eq _ _)
  rw [commute nk] at h2
  have h3 := eq (flip j x) hxj j nj (by simp)
  apply fx
  rw [h1,h2]
  by_cases e : j = k
  · subst k
    exact h3
  have h4 := eq (flip k x) hxk k nk (by simp)
  have h5 := igj (flip k x) hxk (flip_ne (Ne.symm nk) x)
  have h6 := igk (flip i (flip j x)) (flip_closed hf vi hxj) (by
    rw [flip_eq,flip_ne (Ne.symm nj)])
  rw [commute nk,commute (Ne.symm e)] at h6
  have h7 := eq (flip j (flip k x)) (flip_closed hf vj hxk) j nj
    (by rw [flip_eq,flip_ne e]; simp)
  exact h3.trans (h6.trans (h7.symm.trans (h5.symm.trans h4)))

end Obstruction


/-- A shared input gives a face where a requested output has a unique
satisfying vertex, and the other output is not constant. No probabilities
or real-valued approximations are required for this obstruction. -/
theorem singleton_obstruction (hi : Listed I) {f g : Cube I → Bool}
    (h : Shared (fun _ => true) f g) :
    ∃ (F : Face I) (u v : Cube I), Closed F ∧ F u = true ∧ F v = true ∧
      f u ≠ f v ∧ ∀ z, F z = true → g z = g v → z = v := by
  classical
  obtain ⟨F,_,⟨hf,⟨i,⟨x,hx,hx',fx⟩,y,hy,hy',gy⟩⟩,mini⟩ :=
    descend (listed_bits (listed_bits hi)) shrink_strict
      (fun F => Closed F ∧ Shared F f g) (z := fun _ => true) ⟨all_closed,h⟩
  have small : ∀ B : Face I, Shrinks B F → Closed B → ¬Shared B f g :=
    fun B s cl sh => mini B s ⟨cl,sh⟩
  have vi : Varies F i := ⟨x,hx,hx'⟩
  obtain ⟨b,konst⟩ := constant_slice hi hf small vi hx fx hy gy
  have pick : ∃ v, F v = true ∧ flip i v i = b ∧ g v ≠ g (flip i v) := by
    by_cases e : y i = b
    · exact ⟨_,hy',by rw [flip_twice,e],by rw [flip_twice];exact Ne.symm gy⟩
    · exact ⟨y,hy, by rw [flip_eq]; exact
        (show ∀ a b : Bool, a ≠ b → (!a) = b from by decide) _ _ e,gy⟩
  obtain ⟨v,hv,bi,gv⟩ := pick
  have pickU : ∃ u, F u = true ∧ f u ≠ f v := by
    by_cases d : f x = f v
    · exact ⟨_,hx',fun k => fx (d.trans k.symm)⟩
    · exact ⟨_,hx,d⟩
  obtain ⟨u,hu,fu⟩ := pickU
  refine ⟨F,u,v,hf,hu,hv,fu,?_⟩
  intro z hz gz
  have common : ∀ t, F t = true → t i = b → g t = g (flip i v) :=
    fun t ht eq => konst t _ ((slice_mem _ _ _ _).mpr ⟨ht,eq⟩)
      ((slice_mem _ _ _ _).mpr ⟨flip_closed hf vi hv,bi⟩)
  have nz : z i ≠ b := fun e => gv (gz.symm.trans (common _ hz e))
  have nv : v i ≠ b := fun e => gv (common _ hv e)
  have zi : z i = v i :=
    (show ∀ a b c : Bool, a ≠ c → b ≠ c → a = b from by decide) _ _ _ nz nv
  have gd : g z ≠ g (flip i z) := by
    intro e
    apply gv
    refine gz.symm.trans (e.trans (common _ (flip_closed hf vi hz) ?_))
    rw [flip_eq,zi,← flip_eq]
    exact bi
  funext j
  by_cases eq : j = i
  · subst j
    exact zi
  exact unique_edge hf small vi hx hz fx gd hv gv eq

/-- Product support for every two output bits on every face. -/
def Rectangular (P : Cube I → Cube J) :=
  ∀ j k, j ≠ k → ∀ F : Face I, Closed F →
    ∀ x z, F x = true → F z = true →
    ∃ t, F t = true ∧ P t j = P x j ∧ P t k = P z k

omit [DecidableEq I] in
theorem coverage_rectangular {P : Cube I → Cube J} (cov : Coverage id id P) :
    Rectangular P := by
  classical
  intro j k ne F hf x z hx hz
  let w := fun l => if l = j then P x l else P z l
  have m : Between id (P x) (P z) w := by
    intro l
    by_cases e : l = j <;> simp [e,w]
  obtain ⟨t,ht,e⟩ := cov _ _ _ m
  exact ⟨t,hf _ _ _ hx hz ht,by simp [e,w],by simp [e,w,Ne.symm ne]⟩

theorem rectangular_disjoint (hi : Listed I) {P : Cube I → Cube J} (h : Rectangular P) :
    DisjointInputs P := by
  intro j k ne sh
  obtain ⟨F,u,v,cl,hu,hv,d,unique⟩ := singleton_obstruction hi sh
  obtain ⟨t,ht,ej,ek⟩ := h j k ne F cl u v hu hv
  have et := unique t ht ek
  subst t
  exact d ej.symm

/-- The functional equivalence in Boolean intervals, Theorem 2. -/
theorem disjoint_iff_exact (hi : Listed I) {P : Cube I → Cube J}
    (onto : Function.Surjective P) :
    DisjointInputs P ↔ ExactEverywhere id id P := by
  refine ⟨disjoint_exact hi onto,?_⟩
  intro h
  exact rectangular_disjoint hi (coverage_rectangular
    (pair_coverage (listed_bits hi) (fun _ _ e => e) (fun _ _ e => e) (exact_pairs h)))

theorem rectangular_iff_exact (hi : Listed I) {P : Cube I → Cube J}
    (onto : Function.Surjective P) :
    Rectangular P ↔ ExactEverywhere id id P := by
  exact ⟨fun h => disjoint_exact hi onto (rectangular_disjoint hi h),
    fun h => coverage_rectangular (pair_coverage (listed_bits hi)
      (fun _ _ e => e) (fun _ _ e => e) (exact_pairs h))⟩

/-- Boolean intervals, Theorem 2a, sufficiency. The tested coordinates meet
every pair. Both polarities are tested on each such coordinate. -/
theorem literals_suffice (hi : Listed I) {P : Cube I → Cube J}
    (onto : Function.Surjective P) (tested : J → Prop)
    (hit : ∀ j k, j ≠ k → tested j ∨ tested k)
    (tests : ∀ x j, tested j → ∀ b : Bool,
      Agrees (Before id x) (Before id (P x)) P (fun y => y j = b)) :
    ExactEverywhere id id P := by
  classical
  have separate : ∀ j k, j ≠ k → tested k →
      ¬Shared (fun _ => true) (fun x => P x j) (fun x => P x k) := by
    intro j k ne tk sh
    obtain ⟨F,u,v,hf,hu,hv,diff,unique⟩ := singleton_obstruction hi sh
    have goal : Survives (Before id u) P (fun y => y k = P v k) (P v) := by
      refine ⟨v,rfl,rfl,?_⟩
      intro t ht gt
      exact ht.2 (unique t (hf _ _ _ hu hv ht.1) gt)
    have m := (tests u k tk _ _).mp goal
    let w := fun l => if l = j then P u l else P v l
    have bw : Between id (P u) (P v) w := by
      intro l
      by_cases e : l = j <;> simp [w,e]
    have nw : w ≠ P v := by
      intro e
      apply diff
      have f := congrFun e j
      simpa [w] using f
    exact m.2 w ⟨bw,nw⟩ (ite_eq_right (Ne.symm ne))
  apply disjoint_exact hi onto
  intro j k ne sh
  rcases hit j k ne with a | b
  · obtain ⟨i,aj,ak⟩ := sh
    exact separate k j (Ne.symm ne) a ⟨i,ak,aj⟩
  · exact separate j k ne b sh

end Sensitivity


/-! A combinatorial version of the statistical equivalence in Theorem 2.
For a product law one may swap a fixed subset of coordinates between two
independent samples without changing their joint mass. The following
factorization is valid for arbitrary weights in a commutative semiring.
The denominator is cleared, so no normalization or division is needed. -/

section FiniteMass

variable {R : Type} [Zero R] [Add R] [Mul R]

structure MassRules (R : Type) [Zero R] [Add R] [Mul R] : Prop where
  az : ∀ a : R, 0 + a = a
  ac : ∀ a b : R, a + b = b + a
  aa : ∀ a b c : R, (a+b)+c = a+(b+c)
  mz : ∀ a : R, 0 * a = 0
  zm : ∀ a : R, a * 0 = 0
  md : ∀ a b c : R, (a+b)*c = a*c+b*c
  dm : ∀ a b c : R, a*(b+c) = a*b+a*c
  regroup : ∀ a b c d : R, (a*b)*(c*d) = (a*c)*(b*d)
  mc : ∀ a b : R, a * b = b * a

def mass (f : X → R) : List X → R
  | [] => 0
  | x::xs => f x + mass f xs

def cross (xs : List X) (ys : List Y) := xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem cross_mem (x : X) (y : Y) (xs : List X) (ys : List Y) :
    (x,y) ∈ cross xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [cross]

theorem cross_nd {xs : List X} {ys : List Y} (nx : xs.Nodup) (ny : ys.Nodup) :
    (cross xs ys).Nodup := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nx
    rw [cross,List.flatMap_cons]
    apply List.nodup_append.mpr
    refine ⟨mapped_nodup ny _ (fun _ _ _ _ e => congrArg Prod.snd e),ih nd,?_⟩
    rintro a ha b hb rfl
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
    exact no ((cross_mem _ _ _ _).mp hb).1

theorem perm_complete {xs ys : List X} (nx : xs.Nodup) (ny : ys.Nodup)
    (e : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  classical
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons y ys => have h := e y; simp at h
  | cons a xs ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp nx
    have m := (e a).mp (by simp)
    apply List.Perm.trans _ (List.perm_cons_erase m).symm
    apply List.Perm.cons
    apply ih nd (ny.erase a)
    intro b
    by_cases k : b = a
    · subst b
      exact iff_of_false na ny.not_mem_erase
    rw [List.mem_erase_of_ne k,← e,List.mem_cons]
    simp [k]

variable (laws : MassRules R)
include laws

theorem mass_perm (f : X → R) {l l' : List X} (p : l.Perm l') : mass f l = mass f l' := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [mass,ih]
  | swap x y l => simp only [mass,← laws.aa,laws.ac (f y) (f x)]
  | trans _ _ ih ik => exact ih.trans ik

theorem mass_append (f : X → R) (xs ys : List X) :
    mass f (xs++ys) = mass f xs + mass f ys := by
  induction xs with
  | nil => simp [mass,laws.az]
  | cons x xs ih => simp [mass,ih,laws.aa]

theorem mass_mul (f : X → R) (g : Y → R) (xs : List X) (ys : List Y) :
    mass f xs * mass g ys = mass (fun p => f p.1 * g p.2) (cross xs ys) := by
  induction xs with
  | nil => simp [cross,mass,laws.mz]
  | cons x xs ih =>
    have h : f x * mass g ys =
        mass (fun p : X × Y => f p.1 * g p.2) (ys.map (fun y => (x,y))) := by
      clear ih
      induction ys with
      | nil => simp [mass,laws.zm]
      | cons y ys hh => simp [mass,laws.dm,hh]
    rw [mass,laws.md,ih,h,cross,cross,List.flatMap_cons,mass_append laws]

omit laws [Mul R] in
theorem mass_map (f : Y → R) (u : X → Y) (l : List X) :
    mass f (l.map u) = mass (fun x => f (u x)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [mass,ih]

theorem involution_sum (f : X → R) (T : X → X) (inv : ∀ x, T (T x) = x)
    (l : List X) (nl : l.Nodup) (keep : ∀ x, x ∈ l → T x ∈ l) :
    mass f l = mass (fun x => f (T x)) l := by
  rw [← mass_map f T]
  apply mass_perm laws
  have inj : ∀ x y, x ∈ l → y ∈ l → T x = T y → x = y := by
    intro x y _ _ e
    exact (inv x).symm.trans ((congrArg T e).trans (inv y))
  apply perm_complete nl (mapped_nodup nl _ inj)
  intro x
  rw [List.mem_map]
  exact ⟨fun h => ⟨T x, keep x h,inv x⟩,by rintro ⟨y,h,rfl⟩;exact keep y h⟩

def splice (a : I → Bool) (x y : Cube I) (i : I) := if a i then x i else y i

def exchange (a : I → Bool) (p : Cube I × Cube I) :=
  (splice a p.1 p.2,splice a p.2 p.1)

omit laws in
theorem exchange_inv (a : I → Bool) (p : Cube I × Cube I) :
    exchange a (exchange a p) = p := by
  apply Prod.ext <;> funext i <;> cases e : a i <;> simp [exchange,splice,e]

omit laws in
theorem splice_mem {F : Face I} (cl : Closed F) (a : I → Bool)
    {x y : Cube I} (hx : F x = true) (hy : F y = true) :
    F (splice a x y) = true := by
  apply cl _ _ _ hx hy
  intro i
  cases e : a i <;> simp [splice,e]

def productWeight (one : R) (w : I → Bool → R) (x : Cube I) : List I → R
  | [] => one
  | i::t => w i (x i) * productWeight one w x t

theorem product_exchange (one : R) (w : I → Bool → R) (a : I → Bool)
    (x y : Cube I) (l : List I) :
    productWeight one w (splice a x y) l * productWeight one w (splice a y x) l =
    productWeight one w x l * productWeight one w y l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [productWeight]
    rw [laws.regroup,ih,laws.regroup (w i (x i)) (productWeight one w x l)]
    cases e : a i
    · simp [splice,e,laws.mc (w i (y i)) (w i (x i))]
    · simp [splice,e]

def restricted (w : X → R) (E : X → Bool) (x : X) := if E x then w x else 0

def Independent (l : List X) (w : X → R) (E G : X → Bool) :=
  mass (restricted w E) l * mass (restricted w G) l =
  mass (restricted w (fun x => E x && G x)) l * mass w l

theorem splice_independent {F : Face I} (cl : Closed F)
    (xs : List (Cube I)) (nd : xs.Nodup) (full : ∀ x, x ∈ xs ↔ F x = true)
    (a : I → Bool) (E G : Cube I → Bool)
    (e : ∀ x y, E (splice a x y) = E x)
    (g : ∀ x y, G (splice a x y) = G y)
    (one : R) (w : I → Bool → R) (l : List I) :
    Independent xs (fun x => productWeight one w x l) E G := by
  let W := fun x => productWeight one w x l
  have keep : ∀ p, p ∈ cross xs xs → exchange a p ∈ cross xs xs := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := (cross_mem _ _ _ _).mp h
    apply (cross_mem _ _ _ _).mpr
    exact ⟨(full _).mpr (splice_mem cl a ((full _).mp hx) ((full _).mp hy)),
      (full _).mpr (splice_mem cl a ((full _).mp hy) ((full _).mp hx))⟩
  unfold Independent
  rw [mass_mul laws,mass_mul laws]
  let f := fun p : Cube I × Cube I =>
    restricted W (fun x => E x && G x) p.1 * W p.2
  refine Eq.trans ?_ (involution_sum laws f (exchange a) (exchange_inv a)
    (cross xs xs) (cross_nd nd nd) keep).symm
  apply congrArg (fun r => mass r (cross xs xs))
  funext p
  rcases p with ⟨x,y⟩
  cases he : E x <;> cases hg : G y <;>
    simp [f,W,restricted,exchange,e,g,he,hg,laws.mz,laws.zm,product_exchange laws]

end FiniteMass


/-- Arbitrary events depending on two disjoint blocks of outputs factor
under every product weighting of every face. -/
theorem disjoint_product {R : Type} [Zero R] [Add R] [Mul R] (laws : MassRules R)
    [DecidableEq I] (hi : Listed I) {P : Cube I → Cube J} (dis : DisjointInputs P)
    {F : Face I} (cl : Closed F) (xs : List (Cube I)) (nd : xs.Nodup)
    (full : ∀ x, x ∈ xs ↔ F x = true) (A : J → Prop) (E G : Cube J → Bool)
    (hE : ∀ u v, (∀ j, A j → u j=v j) → E u=E v)
    (hG : ∀ u v, (∀ j, ¬ A j → u j=v j) → G u=G v)
    (one : R) (w : I → Bool → R) (l : List I) :
    Independent xs (fun x => productWeight one w x l) (fun x => E (P x)) (fun x => G (P x)) := by
  classical
  let sel := fun i => ∃ j, A j ∧ Active (fun _ => true) (fun x => P x j) i
  let a : I → Bool := fun i => decide (sel i)
  apply splice_independent laws cl xs nd full a
  · intro x y
    apply hE
    intro j hj
    apply Classical.byContradiction
    intro diff
    obtain ⟨i,e,h⟩ := active_of_change hi all_closed (fun z => P z j) (splice a x y) x rfl rfl diff
    have ha : a i = true := decide_eq_true (show sel i from ⟨j,hj,h⟩)
    exact e (ite_eq_left ha)
  · intro x y
    apply hG
    intro j hj
    apply Classical.byContradiction
    intro diff
    obtain ⟨i,e,h⟩ := active_of_change hi all_closed (fun z => P z j) (splice a x y) y rfl rfl diff
    have n : a i ≠ true := by
      intro ha
      obtain ⟨k,hk,hk'⟩ := show sel i from of_decide_eq_true ha
      exact dis j k (fun eq => hj (eq.symm ▸ hk)) ⟨i,h,hk'⟩
    exact e (ite_eq_right n)


/-- Exact pairwise independence for the uniform measure on every face. -/
def UniformFacePairs (P : Cube I → Cube J) :=
  ∀ F : Face I, Closed F → ∀ xs : List (Cube I), xs.Nodup →
    (∀ x, x ∈ xs ↔ F x = true) → ∀ j k, j ≠ k → ∀ a b : Bool,
    Independent xs (fun _ => (1 : Nat)) (fun x => P x j == a) (fun x => P x k == b)

theorem nat_rules : MassRules Nat :=
  ⟨Nat.zero_add,Nat.add_comm,Nat.add_assoc,Nat.zero_mul,Nat.mul_zero,
    Nat.add_mul,Nat.mul_add,by intros; ac_rfl,Nat.mul_comm⟩

theorem disjoint_uniform [DecidableEq I] (hi : Listed I) {P : Cube I → Cube J}
    (d : DisjointInputs P) : UniformFacePairs P := by
  intro F cl xs nd full j k ne a b
  exact disjoint_product nat_rules hi d cl xs nd full (fun r => r = j)
    (fun y => y j == a) (fun y => y k == b)
    (by intro u v h; simp only [h j rfl]) (by intro u v h; simp only [h k (Ne.symm ne)])
    1 (fun _ _ => 1) []

theorem dedup_list (l : List X) : ∃ t : List X, t.Nodup ∧ ∀ x, x ∈ t ↔ x ∈ l := by
  classical
  induction l with
  | nil => exact ⟨[],.nil,fun _ => Iff.rfl⟩
  | cons x l ih =>
    obtain ⟨t,nd,mem⟩ := ih
    by_cases h : x ∈ t
    · refine ⟨t,nd,?_⟩
      intro y
      rw [List.mem_cons,←mem]
      exact ⟨Or.inr,by rintro (rfl|e) <;> assumption⟩
    · exact ⟨x::t,List.nodup_cons.mpr ⟨h,nd⟩,fun y => by simp only [List.mem_cons,mem]⟩

theorem mass_pos (f : X → Nat) {l : List X} {x : X} (m : x ∈ l) (h : f x > 0) :
    mass f l > 0 := by
  induction l with
  | nil => contradiction
  | cons y ys ih =>
    rw [mass]
    rcases List.mem_cons.mp m with rfl|e
    · omega
    · have := ih e
      omega

theorem mass_zero (f : X → Nat) (l : List X) (h : ∀ x, x ∈ l → f x = 0) :
    mass f l = 0 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    rw [mass,h y (by simp),ih (fun x m => h x (List.mem_cons_of_mem _ m)),Nat.zero_add]

theorem uniform_rectangular (hi : Listed I) {P : Cube I → Cube J}
    (unif : UniformFacePairs P) : Rectangular P := by
  intro j k ne F cl x z hx hz
  obtain ⟨l,all⟩ := listed_bits hi
  obtain ⟨t,nd,mem⟩ := dedup_list l
  let xs := t.filter F
  have nx : xs.Nodup := List.Pairwise.filter _ nd
  have full (r) : r ∈ xs ↔ F r = true := by simp [xs,mem,all]
  let E := fun u => P u j == P x j
  let G := fun u => P u k == P z k
  let w := fun _ : Cube I => (1 : Nat)
  have h : Independent xs w E G := unif F cl xs nx full j k ne (P x j) (P z k)
  have e := mass_pos (restricted w E) ((full x).mpr hx) (by simp [E,w,restricted])
  have g := mass_pos (restricted w G) ((full z).mpr hz) (by simp [G,w,restricted])
  apply Classical.byContradiction
  intro no
  have h0 : mass (restricted w (fun r => E r && G r)) xs = 0 := by
    apply mass_zero
    intro r hr
    have n : ¬(P r j = P x j ∧ P r k = P z k) := fun eq => no ⟨r,(full r).mp hr,eq⟩
    simp [restricted,E,G,n]
  have pos := Nat.mul_pos e g
  unfold Independent at h
  rw [h,h0,Nat.zero_mul] at pos
  exact Nat.lt_irrefl 0 pos

/-- T2, probabilistic formulation with every uniform face tested. -/
theorem uniform_iff_exact [DecidableEq I] (hi : Listed I) {P : Cube I → Cube J}
    (onto : Function.Surjective P) :
    UniformFacePairs P ↔ ExactEverywhere id id P := by
  exact ⟨fun h => (rectangular_iff_exact hi onto).mp (uniform_rectangular hi h),
    fun e => disjoint_uniform hi ((disjoint_iff_exact hi onto).mpr e)⟩
end Distinctions.Intervals

