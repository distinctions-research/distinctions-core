module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# Exact adaptive audits reduce to elimination orders

*What rank misses about the cost of a test*, §1. Sites are labelled by
their old profiles. An unknown permutation of the active sites assigns the
new profiles. Each probe may inspect just one site's current profile. The
next probe and the stopping rule can depend on every answer seen so far.

First follow a decision tree on the unchanged table. A permutation passing
every probe in this trace reaches the same leaf. Conversely the trace
itself suffices as a fixed test list. Second, the trace identifies the old
table exactly iff the sites have an elimination order. All results allow
arbitrary Boolean instruments and any finite set of active sites.
-/

namespace Distinctions.Fifty.Adaptive

variable {α β : Type*}

/-- The ambient type need not be finite. Permutations fix inactive sites. -/
def Supported (D : Finset α) (π : Equiv.Perm α) : Prop :=
  ∀ i, i ∉ D → π i = i

abbrev Trace (α β : Type*) := List (α × β)

def Agrees (read : β → α → Bool) (π : Equiv.Perm α) (q : Trace α β) : Prop :=
  ∀ e ∈ q, read e.2 (π e.1) = read e.2 e.1

def Identifies (D : Finset α) (read : β → α → Bool) (q : Trace α β) : Prop :=
  ∀ π : Equiv.Perm α, Supported D π → Agrees read π q → π = 1

def Legal (D : Finset α) (allowed : α → β → Prop) (q : Trace α β) : Prop :=
  ∀ e ∈ q, e.1 ∈ D ∧ allowed e.1 e.2

/-- A true leaf certifies that the table is unchanged. -/
inductive Tree (α β : Type*) where
  | done : Bool → Tree α β
  | ask : α → β → (Bool → Tree α β) → Tree α β

namespace Tree

variable (read : β → α → Bool)

/-- The actual query list on a given permutation. -/
def path (π : Equiv.Perm α) : Tree α β → Trace α β
  | .done _ => []
  | .ask i t next => (i,t) :: path π (next (read t (π i)))

def answer (π : Equiv.Perm α) : Tree α β → Bool
  | .done b => b
  | .ask i t next => answer π (next (read t (π i)))

def Permitted (D : Finset α) (allowed : α → β → Prop) : Tree α β → Prop
  | .done _ => True
  | .ask i t next => i ∈ D ∧ allowed i t ∧ ∀ b, Permitted D allowed (next b)

def Correct (D : Finset α) (T : Tree α β) : Prop :=
  ∀ π, Supported D π → (answer read π T = true ↔ π = 1)

variable {read} {D : Finset α} {allowed : α → β → Prop} {T : Tree α β}

theorem legal_path (hp : Permitted D allowed T) (read : β → α → Bool) (π : Equiv.Perm α) :
    Legal D allowed (path read π T) := by
  induction T with
  | done b => simp [Legal,path]
  | ask i t next ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨hp.1,hp.2.1⟩
    · exact ih _ (hp.2.2 _) e he

theorem replay {π : Equiv.Perm α} (h : Agrees read π (path read 1 T)) :
    answer read π T = answer read 1 T := by
  induction T with
  | done => rfl
  | ask i t next ih =>
    have he : read t (π i) = read t i := h _ (List.mem_cons_self ..)
    simp only [answer, he, Equiv.Perm.one_apply]
    exact ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem identifies_path (h : Correct read D T) : Identifies D read (path read 1 T) := by
  intro π hπ ha
  apply (h π hπ).mp
  rw [replay ha]
  exact (h 1 (fun _ _ => rfl)).mpr rfl

/-- Use the prescribed probes until the first disagreement. -/
def fixed (read : β → α → Bool) : Trace α β → Tree α β
  | [] => .done true
  | (i,t)::q => .ask i t (fun b => if b = read t i then fixed read q else .done false)

theorem fixed_permitted {q : Trace α β} (h : Legal D allowed q) (read : β → α → Bool) :
    Permitted D allowed (fixed read q) := by
  induction q with
  | nil => trivial
  | cons e q ih =>
    obtain ⟨i,t⟩ := e
    have he := h _ (List.mem_cons_self ..)
    refine ⟨he.1,he.2,fun b => ?_⟩
    dsimp only
    split
    · exact ih (fun e' h' => h e' (List.mem_cons_of_mem _ h'))
    · trivial

theorem fixed_answer (π : Equiv.Perm α) (q : Trace α β) :
    answer read π (fixed read q) = true ↔ Agrees read π q := by
  induction q with
  | nil => simp [answer,fixed,Agrees]
  | cons e q ih =>
    obtain ⟨i,t⟩ := e
    simp only [fixed,answer]
    by_cases h : read t (π i) = read t i
    · rw [if_pos h, ih]
      simp [Agrees,h]
    · simp [answer,h,Agrees]

theorem fixed_correct {q : Trace α β} (h : Identifies D read q) :
    Correct read D (fixed read q) := by
  intro π hπ
  rw [fixed_answer]
  exact ⟨h π hπ,by rintro rfl; exact fun _ _ => rfl⟩

theorem fixed_length (read : β → α → Bool) (π : Equiv.Perm α) (q : Trace α β) :
    (path read π (fixed read q)).length ≤ q.length := by
  induction q with
  | nil => exact le_rfl
  | cons e q ih =>
    obtain ⟨i,t⟩ := e
    simp only [fixed,path,List.length_cons]
    split
    · exact Nat.succ_le_succ ih
    · simp [path]

end Tree

/-- Budgets are worst-case numbers of probes over actual permutations. -/
def Budgets (D : Finset α) (allowed : α → β → Prop) (read : β → α → Bool) : Set ℕ :=
  {k | ∃ T, Tree.Permitted D allowed T ∧ Tree.Correct read D T ∧
    ∀ π, Supported D π → (Tree.path read π T).length ≤ k}

variable {D : Finset α} {allowed : α → β → Prop} {read : β → α → Bool}
  {q : Trace α β} {k : ℕ}

theorem budget_iff_trace :
    k ∈ Budgets D allowed read ↔
      ∃ q, Legal D allowed q ∧ Identifies D read q ∧ q.length ≤ k := by
  constructor
  · rintro ⟨T,hp,hc,hk⟩
    exact ⟨_, Tree.legal_path hp read 1, Tree.identifies_path hc, hk 1 (fun _ _ => rfl)⟩
  · rintro ⟨q,hp,hc,hk⟩
    exact ⟨_, Tree.fixed_permitted hp read, Tree.fixed_correct hc,
      fun π _ => (Tree.fixed_length read π q).trans hk⟩

def Separates (read : β → α → Bool) (q : Trace α β) (i j : α) : Prop :=
  ∃ t, (i,t) ∈ q ∧ read t i ≠ read t j

/-- A self-map has a nonempty invariant subset on which it acts as a
permutation. This extracts a cycle without needing an ordering on sites. -/
private theorem invariant_subset (s : Finset α) (hs : s.Nonempty)
    (f : α → α) (hf : ∀ i ∈ s, f i ∈ s) :
    ∃ t ⊆ s, t.Nonempty ∧ ∃ π : Equiv.Perm α,
      (∀ i ∈ t, π i = f i) ∧ Supported t π := by
  classical
  let family := s.powerset.filter fun t => t.Nonempty ∧ ∀ i ∈ t, f i ∈ t
  obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image family Finset.card
    ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ h => h),hs,hf⟩⟩
  obtain ⟨hts,htn,htf⟩ := Finset.mem_filter.mp ht
  have sub := Finset.mem_powerset.mp hts
  have him : t.image f ⊆ t := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact htf _ hx
  have he : t.image f = t := by
    refine Finset.eq_of_subset_of_card_le him (hmin _ (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (him.trans sub),htn.image f,?_⟩))
    exact fun i hi => Finset.mem_image_of_mem f (him hi)
  let g : t → t := fun x => ⟨f x.val,htf _ x.property⟩
  have hsurj : Function.Surjective g := by
    intro y
    have hym : y.val ∈ t.image f := by rw [he]; exact y.property
    obtain ⟨x,hx,hxy⟩ := Finset.mem_image.mp hym
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  haveI : Finite ↥t := t.finite_toSet
  let σ : Equiv.Perm ↥t := Equiv.ofBijective g
    ⟨Finite.injective_iff_surjective.mpr hsurj,hsurj⟩
  exact ⟨t,sub,htn,Equiv.Perm.ofSubtype σ,
    fun _ hi => Equiv.Perm.ofSubtype_apply_of_mem σ hi,
    fun _ hi => Equiv.Perm.ofSubtype_apply_of_not_mem σ hi⟩

/-- If every remaining site allowed a different remaining profile to pass,
some nontrivial supported permutation would pass the entire trace. -/
theorem Identifies.sink (h : Identifies D read q) {s : Finset α}
    (hs : s ⊆ D) (hne : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, j ≠ i → Separates read q i j := by
  classical
  apply Classical.byContradiction
  intro hn
  have step : ∀ i : α, ∃ j, i ∈ s → j ∈ s ∧ j ≠ i ∧ ¬Separates read q i j := by
    intro i
    by_cases hi : i ∈ s
    · apply Classical.byContradiction
      intro hno
      apply hn
      refine ⟨i,hi,fun j hj hji => ?_⟩
      exact Classical.byContradiction fun hh => hno ⟨j,fun _ => ⟨hj,hji,hh⟩⟩
    · exact ⟨i,fun h' => (hi h').elim⟩
  choose f hf using step
  obtain ⟨t,ht,⟨x,hx⟩,π,hπ,hfix⟩ := invariant_subset s hne f (fun i hi => (hf i hi).1)
  have hid : π = 1 := by
    apply h π (fun i hi => hfix _ (fun h' => hi (hs (ht h'))))
    rintro ⟨i,b⟩ hb
    by_cases hi : i ∈ t
    · change read b (π i) = read b i
      rw [hπ i hi]
      exact Classical.byContradiction fun hh =>
        (hf i (ht hi)).2.2 ⟨b,hb,Ne.symm hh⟩
    · exact congrArg (read b) (hfix i hi)
  exact (hf x (ht hx)).2.1 ((hπ x hx).symm.trans (by rw [hid]; rfl))

variable [DecidableEq α]

def Ordered (D : Finset α) (read : β → α → Bool) (q : Trace α β) (xs : List α) : Prop :=
  xs.Nodup ∧ xs.toFinset = D ∧ xs.Pairwise (Separates read q)

theorem Identifies.order (h : Identifies D read q) :
    ∃ xs, Ordered D read q xs := by
  suffices ∀ s ⊆ D, ∃ xs, Ordered s read q xs from this D (fun _ h => h)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with he|hne
    · exact ⟨[],by simp [Ordered,he]⟩
    obtain ⟨i,hi,hsep⟩ := h.sink hs hne
    obtain ⟨xs,hnd,hxs,hp⟩ := ih (s.erase i) (Finset.erase_ssubset hi)
      ((Finset.erase_subset _ _).trans hs)
    have mem : ∀ j ∈ xs, j ≠ i ∧ j ∈ s := by
      intro j hj
      exact Finset.mem_erase.mp (hxs ▸ List.mem_toFinset.mpr hj)
    refine ⟨i::xs,hnd.cons (fun hh => (mem i hh).1 rfl),?_,
      List.pairwise_cons.mpr ⟨fun j hj => hsep _ (mem _ hj).2 (mem _ hj).1,hp⟩⟩
    rw [List.toFinset_cons,hxs,Finset.insert_erase hi]

private theorem fix_order {xs : List α} {π : Equiv.Perm α} (ha : Agrees read π q)
    (hp : xs.Pairwise (Separates read q)) (hfix : ∀ x, x ∉ xs → π x = x) : π = 1 := by
  induction xs with
  | nil => exact Equiv.Perm.ext (fun x => hfix x (by simp))
  | cons i xs ih =>
    have he : π i = i := by
      by_cases hm : π i ∈ xs
      · obtain ⟨t,ht,hn⟩ := (List.pairwise_cons.mp hp).1 _ hm
        exact (hn (ha _ ht).symm).elim
      · apply Classical.byContradiction
        intro hh
        exact hh (π.injective (hfix (π i) (by simp [hh,hm])))
    apply ih (List.pairwise_cons.mp hp).2
    intro x hx
    by_cases hi : x = i
    · exact hi.symm ▸ he
    · exact hfix x (by simp [hi,hx])

theorem identifies_iff_order :
    Identifies D read q ↔ ∃ xs, Ordered D read q xs := by
  refine ⟨Identifies.order,?_⟩
  rintro ⟨xs,_,he,hp⟩ π hπ ha
  exact fix_order ha hp (fun x hx => hπ x (by rw [← he,List.mem_toFinset]; exact hx))

/-- Exact equality of attainable budget thresholds. There is no restriction
on the depth or shape of the decision tree away from its identity path. -/
theorem budget_iff_order :
    k ∈ Budgets D allowed read ↔
      ∃ q xs, Legal D allowed q ∧ Ordered D read q xs ∧ q.length ≤ k := by
  rw [budget_iff_trace]
  constructor
  · rintro ⟨q,hq,h,hk⟩
    obtain ⟨xs,hxs⟩ := h.order
    exact ⟨q,xs,hq,hxs,hk⟩
  · rintro ⟨q,xs,hq,h,hk⟩
    exact ⟨q,hq,identifies_iff_order.mpr ⟨xs,h⟩,hk⟩

end Distinctions.Fifty.Adaptive
