module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Finite residual languages

*The Physics of a Record*, Proposition 1 and the cross-splice bound.
Residuals are languages, so equality is independent of the representative
past. The directed graph has letter-labelled edges and **unordered**
two-element vertex sets. The alphabet itself may be infinite.

The main results are `duration_iff_cycle`, `surviving_length_lt`,
`finite_test_iff_cycle` and `Realization.cross_splice_bound`.
-/

noncomputable section
open Finset
open scoped Classical
namespace Distinctions.FiniteLanguage

variable {A : Type*}

/-- Finite words closed under taking factors. Finiteness of the set of
residuals will be required only for the upper bound and its consequences. -/
structure Factorial (A : Type*) where
  legal : List A → Prop
  nonempty : ∃ w, legal w
  factor : ∀ u v w, legal (u ++ v ++ w) → legal v

variable (L : Factorial A) {u v w : List A}

theorem empty_legal : L.legal [] := by
  obtain ⟨w, hw⟩ := L.nonempty
  exact L.factor [] [] w hw

theorem prefix_legal (h : L.legal (u ++ w)) : L.legal u :=
  L.factor [] u w h

/-- All continuations available after the specified past. -/
def residual (u : List A) : Set (List A) := {v | L.legal (u ++ v)}

/-- Only legal histories contribute states. -/
def states : Set (Set (List A)) := {s | ∃ u, L.legal u ∧ residual L u = s}

theorem residual_mem_iff : residual L u ∈ states L ↔ L.legal u := by
  constructor
  · rintro ⟨v, hv, he⟩
    have h : [] ∈ residual L v := by simpa [residual] using hv
    rw [he] at h
    simpa [residual] using h
  · exact fun h => ⟨u,h,rfl⟩

/-- Taking a derivative requires no choice of a past. -/
def read (s : Set (List A)) (w : List A) : Set (List A) := {v | w ++ v ∈ s}

@[simp] theorem read_residual :
    read (residual L u) w = residual L (u ++ w) := by
  ext x
  simp [read, residual, List.append_assoc]

theorem merge_permanent (h : residual L u = residual L v) (x : List A) :
    residual L (u ++ x) = residual L (v ++ x) := by
  rw [← read_residual, ← read_residual, h]

theorem distinguished_iff : residual L u ≠ residual L v ↔
    ∃ s, ¬ (L.legal (u ++ s) ↔ L.legal (v ++ s)) := by
  rw [Ne, Set.ext_iff, not_forall]
  rfl

/-- The same word is legal after both histories and a later test still distinguishes them. -/
def Survives (u v w : List A) : Prop :=
  L.legal (u ++ w) ∧ L.legal (v ++ w) ∧ residual L (u ++ w) ≠ residual L (v ++ w)

theorem survives_prefix {x : List A} (h : Survives L u v (w ++ x)) :
    Survives L u v w := by
  unfold Survives at h
  simp only [← List.append_assoc] at h
  exact ⟨prefix_legal L h.1, prefix_legal L h.2.1,
    fun he => h.2.2 (merge_permanent L he x)⟩

abbrev Vertex (A : Type*) := Finset (Set (List A))

def pair (u v : List A) : Vertex A := {residual L u, residual L v}

theorem pair_symm : pair L u v = pair L v u := Finset.pair_comm _ _

def Valid (p : Vertex A) : Prop := (∀ s ∈ p, s ∈ states L) ∧ p.card = 2

theorem valid_pair_iff :
    Valid L (pair L u v) ↔ L.legal u ∧ L.legal v ∧ residual L u ≠ residual L v := by
  constructor
  · rintro ⟨h, hc⟩
    refine ⟨(residual_mem_iff L).mp (h _ (by simp [pair])),
      (residual_mem_iff L).mp (h _ (by simp [pair])), ?_⟩
    intro he
    simp [pair, he] at hc
  · rintro ⟨hu,hv,hn⟩
    exact ⟨by simp [pair, residual_mem_iff, hu, hv], card_pair hn⟩

def advance (p : Vertex A) (w : List A) : Vertex A := p.image (fun s => read s w)

@[simp] theorem advance_pair :
    advance (pair L u v) w = pair L (u ++ w) (v ++ w) := by
  simp [advance, pair]

/-- Edges are directed even though their endpoints are unordered pairs. -/
def Edge (p : Vertex A) (a : A) (q : Vertex A) : Prop :=
  Valid L p ∧ q = advance p [a] ∧ Valid L q

theorem edge_iff {a : A} {q : Vertex A} :
    Edge L (pair L u v) a q ↔
      Survives L u v [a] ∧ q = pair L (u ++ [a]) (v ++ [a]) := by
  unfold Edge
  rw [advance_pair]
  constructor
  · rintro ⟨_,rfl,h⟩
    exact ⟨(valid_pair_iff L).mp h, rfl⟩
  · rintro ⟨h,rfl⟩
    have h0 : Survives L u v [] := survives_prefix L (w := []) (x := [a]) h
    simp only [Survives, List.append_nil] at h0
    exact ⟨(valid_pair_iff L).mpr h0, rfl, (valid_pair_iff L).mpr h⟩

/-- A labelled directed walk. The empty walk also requires a valid vertex. -/
inductive Walk : Vertex A → List A → Vertex A → Prop
  | nil {p} : Valid L p → Walk p [] p
  | cons {p q r a w} : Edge L p a q → Walk q w r → Walk p (a :: w) r

variable {L} {p q r : Vertex A}

theorem Walk.start (h : Walk L p w q) : Valid L p := by
  cases h with
  | nil hv => exact hv
  | cons e _ => exact e.1

theorem Walk.append {x : List A} (h : Walk L p w q) (h' : Walk L q x r) :
    Walk L p (w ++ x) r := by
  induction h with
  | nil _ => exact h'
  | cons e _ ih => exact .cons e (ih h')

/-- The graph tracks exactly the continuations from the original language. -/
theorem walk_iff : Walk L (pair L u v) w q ↔
    Survives L u v w ∧ q = pair L (u ++ w) (v ++ w) := by
  induction w generalizing u v with
  | nil =>
    simp only [Survives, List.append_nil, ← valid_pair_iff]
    constructor
    · intro h
      cases h with | nil hv => exact ⟨hv, rfl⟩
    · rintro ⟨hv,rfl⟩
      exact .nil hv
  | cons a w ih =>
    constructor
    · intro h
      cases h with
      | cons e h' =>
        obtain ⟨_,rfl⟩ := (edge_iff L).mp e
        simpa only [Survives, List.append_assoc, List.singleton_append] using ih.mp h'
    · rintro ⟨hs,hq⟩
      exact .cons ((edge_iff L).mpr ⟨survives_prefix L (w := [a]) (x := w) hs, rfl⟩)
        (ih.mpr (by simpa only [Survives, List.append_assoc, List.singleton_append] using And.intro hs hq))

/-- A reachable nonempty closed walk. The return may swap the pasts.
Requiring a simple cycle is unnecessary for this existence test. -/
def ReachableCycle (L : Factorial A) (p : Vertex A) : Prop :=
  ∃ (q : Vertex A) (stem loop : List A),
    Walk L p stem q ∧ Walk L q loop q ∧ loop ≠ []

theorem Walk.reaches (h : Walk L p w q) (hc : ReachableCycle L q) :
    ReachableCycle L p := by
  obtain ⟨r,x,y,hx,hy,hne⟩ := hc
  exact ⟨r,w ++ x,y,h.append hx,hy,hne⟩

/-- With no reachable cycle a walk of length n exhibits n+1 different
reachable vertices. A return to the first one would close a cycle. -/
private theorem Walk.distinct_vertices (h : Walk L p w q) (hc : ¬ReachableCycle L p) :
    ∃ t : Finset (Vertex A), t.card = w.length + 1 ∧
      ∀ r ∈ t, Valid L r ∧ ∃ x, Walk L p x r := by
  induction h with
  | @nil p hv =>
    refine ⟨{p}, card_singleton _, ?_⟩
    intro r hr
    rw [mem_singleton] at hr
    subst r
    exact ⟨hv, [], .nil hv⟩
  | @cons p q r a w e h ih =>
    have hs : Walk L p [a] q := .cons e (.nil h.start)
    obtain ⟨t, ht, hv⟩ := ih (fun hh => hc (hs.reaches hh))
    have hp : p ∉ t := by
      intro hm
      obtain ⟨x,hx⟩ := (hv _ hm).2
      exact hc ⟨p,[],a :: x,.nil hs.start, .cons e hx, List.cons_ne_nil _ _⟩
    refine ⟨insert p t, by rw [card_insert_of_not_mem hp, ht, List.length_cons], ?_⟩
    intro s hs'
    rcases mem_insert.mp hs' with rfl|hm
    · exact ⟨hs.start, [], .nil hs.start⟩
    · obtain ⟨hs'',x,hx⟩ := hv _ hm
      exact ⟨hs'',a :: x,.cons e hx⟩

/-- Counting unordered pairs gives the binomial bound with no extra step. -/
theorem Walk.length_lt (h : Walk L p w q) (hfin : (states L).Finite)
    (hc : ¬ReachableCycle L p) :
    w.length < (states L).ncard.choose 2 := by
  obtain ⟨t,ht,hv⟩ := h.distinct_vertices hc
  have sub : t ⊆ hfin.toFinset.powersetCard 2 := by
    intro r hr
    obtain ⟨hs, hcard⟩ := (hv _ hr).1
    exact mem_powersetCard.mpr ⟨fun s h => hfin.mem_toFinset.mpr (hs s h), hcard⟩
  have hle := card_le_card sub
  rw [ht,card_powersetCard, ← Set.ncard_eq_toFinset_card _ hfin] at hle
  exact hle

theorem surviving_length_lt (hfin : (states L).Finite)
    (hc : ¬ReachableCycle L (pair L u v)) (h : Survives L u v w) :
    w.length < (states L).ncard.choose 2 :=
  (walk_iff.mpr ⟨h,rfl⟩).length_lt hfin hc

/-- A reachable loop may be traversed as often as desired. -/
theorem ReachableCycle.long_walk (hc : ReachableCycle L p) (n : ℕ) :
    ∃ q w, Walk L p w q ∧ n ≤ w.length := by
  obtain ⟨q,x,y,hx,hy,hne⟩ := hc
  suffices ∃ w, Walk L p w q ∧ n ≤ w.length by exact ⟨q,this⟩
  have hpos : 0 < y.length := List.length_pos_iff.mpr hne
  induction n with
  | zero => exact ⟨x,hx,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨w,hw,hlen⟩ := ih
    exact ⟨w ++ y,hw.append hy,by rw [List.length_append]; omega⟩

/-- From a cycle one gets a surviving continuation at *every exact length*. -/
theorem survives_every_length (hc : ReachableCycle L (pair L u v)) (n : ℕ) :
    ∃ w, w.length = n ∧ Survives L u v w := by
  obtain ⟨_,w,hw,hlen⟩ := hc.long_walk n
  refine ⟨w.take n, by rw [List.length_take, min_eq_left hlen], ?_⟩
  apply survives_prefix L (x := w.drop n)
  rw [List.take_append_drop]
  exact (walk_iff.mp hw).1

/-- Proposition 1. Arbitrarily long common words preserve a distinction
exactly when a directed cycle is reachable from the initial pair. -/
theorem duration_iff_cycle (hfin : (states L).Finite) :
    (∀ n : ℕ, ∃ w, n ≤ w.length ∧ Survives L u v w) ↔ ReachableCycle L (pair L u v) := by
  constructor
  · intro h
    obtain ⟨w,hle,hw⟩ := h ((states L).ncard.choose 2)
    exact Classical.byContradiction fun hc =>
      not_lt_of_ge hle (surviving_length_lt hfin hc hw)
  · intro hc n
    obtain ⟨w,hw,hs⟩ := survives_every_length hc n
    exact ⟨w, hw.ge, hs⟩

/-- Testing the single length C(m,2) suffices. This includes m = 1, when
even the empty word cannot preserve a difference. -/
theorem finite_test_iff_cycle (hfin : (states L).Finite) :
    (∃ w, w.length = (states L).ncard.choose 2 ∧ Survives L u v w) ↔
      ReachableCycle L (pair L u v) := by
  constructor
  · rintro ⟨w,hw,hs⟩
    exact Classical.byContradiction fun hc =>
      not_lt_of_ge hw.ge (surviving_length_lt hfin hc hs)
  · intro hc
    exact survives_every_length hc _

/-! ## Lower bounds for physical states -/

variable {Q J : Type*}

/-- A path in a labelled transition system. No determinism is assumed. -/
def Run (step : Q → A → Q → Prop) (s : Q) : List A → Q → Prop
  | [], t => s = t
  | a :: w, t => ∃ r, step s a r ∧ Run step r w t

theorem run_append_iff {step : Q → A → Q → Prop} {s t : Q} :
    Run step s (u ++ v) t ↔ ∃ r, Run step s u r ∧ Run step r v t := by
  induction u generalizing s with
  | nil => simp [Run]
  | cons a u ih =>
    simp only [List.cons_append, Run, ih]
    constructor
    · rintro ⟨z,hz,r,hr,ht⟩
      exact ⟨r,⟨z,hz,hr⟩,ht⟩
    · rintro ⟨r,⟨z,hz,hr⟩,ht⟩
      exact ⟨z,hz,r,hr,ht⟩

/-- A nondeterministic presentation may restrict its endpoints.
For a language of all finite paths both predicates can be constantly true. -/
structure Realization (L : Factorial A) (Q : Type*) where
  step : Q → A → Q → Prop
  initial : Q → Prop
  final : Q → Prop
  exact_language : ∀ w, L.legal w ↔ ∃ s t, initial s ∧ Run step s w t ∧ final t

namespace Realization

variable (M : Realization L Q)
include M

/-- Choose a state at each indicated cut. If two cuts use the same
state, the matching prefix and suffix segments can be crossed. -/
theorem splice (pre suf : J → List A) (h : ∀ i, L.legal (pre i ++ suf i)) :
    ∃ cut : J → Q, ∀ i j, cut i = cut j → L.legal (pre i ++ suf j) := by
  have paths : ∀ i, ∃ q, (∃ s, M.initial s ∧ Run M.step s (pre i) q) ∧
      ∃ t, Run M.step q (suf i) t ∧ M.final t := by
    intro i
    obtain ⟨s,t,hs,hr,ht⟩ := (M.exact_language _).mp (h i)
    obtain ⟨q,hp,hq⟩ := run_append_iff.mp hr
    exact ⟨q,⟨s,hs,hp⟩,t,hq,ht⟩
  choose cut hp hs using paths
  refine ⟨cut,fun i j he => (M.exact_language _).mpr ?_⟩
  obtain ⟨s,hs',hu⟩ := hp i
  obtain ⟨t,hv,ht⟩ := hs j
  exact ⟨s,t,hs',run_append_iff.mpr ⟨_,hu,he.symm ▸ hv⟩,ht⟩

/-- In fact one forbidden orientation for each pair suffices. -/
theorem cut_injection (pre suf : J → List A) (h : ∀ i, L.legal (pre i ++ suf i))
    (forbid : ∀ i j, L.legal (pre i ++ suf j) → L.legal (pre j ++ suf i) → i = j) :
    ∃ cut : J → Q, Function.Injective cut := by
  obtain ⟨cut,hcut⟩ := M.splice pre suf h
  exact ⟨cut,fun i j he => forbid i j (hcut i j he) (hcut j i he.symm)⟩

/-- A diagonal family requires at least as many states in every realization. -/
theorem cross_splice_bound [Fintype J] [Fintype Q] (pre suf : J → List A)
    (h : ∀ i j, L.legal (pre i ++ suf j) ↔ i = j) : Fintype.card J ≤ Fintype.card Q := by
  obtain ⟨cut,hcut⟩ := M.cut_injection pre suf (fun i => (h i i).mpr rfl)
    (fun i j hij _ => (h i j).mp hij)
  exact Fintype.card_le_of_injective cut hcut

end Realization

/-! ## A partial deterministic presentation -/

/-- A derivative gives a transition precisely when its target is a legal residual. -/
def residualStep (L : Factorial A) (s : states L) (a : A) (t : states L) : Prop :=
  t.val = read s.val [a]

theorem step_deterministic {s t t' : states L} {a : A}
    (h : residualStep L s a t) (h' : residualStep L s a t') : t = t' :=
  Subtype.ext (Eq.trans h (Eq.symm h'))

theorem residual_run_iff {s t : states L} (hs : s.val = residual L u) :
    Run (residualStep L) s w t ↔ t.val = residual L (u ++ w) := by
  induction w generalizing u s with
  | nil =>
    rw [Run, List.append_nil, ← hs]
    exact ⟨fun h => (congrArg Subtype.val h).symm, fun h => Subtype.ext h.symm⟩
  | cons a w ih =>
    constructor
    · rintro ⟨q,hq,hr⟩
      unfold residualStep at hq
      rw [hs, read_residual] at hq
      simpa only [List.append_assoc, List.singleton_append] using (ih hq).mp hr
    · intro ht
      have hl : L.legal (u ++ [a] ++ w) := by
        rw [List.append_assoc, List.singleton_append, ← residual_mem_iff, ← ht]
        exact t.property
      let q : states L := ⟨_,(residual_mem_iff L).mpr (prefix_legal L hl)⟩
      refine ⟨q,?_,(ih (u := u ++ [a]) (s := q) rfl).mpr ?_⟩
      · unfold residualStep
        rw [hs, read_residual]
      · rwa [List.append_assoc, List.singleton_append]

/-- The graph of all legal residuals presents exactly L, even when paths
may start anywhere. This is where closure under arbitrary factors matters. -/
def presentation (L : Factorial A) : Realization L (states L) where
  step := residualStep L
  initial := fun _ => True
  final := fun _ => True
  exact_language := by
    intro w
    constructor
    · intro hw
      let s : states L := ⟨_, (residual_mem_iff L).mpr (empty_legal L)⟩
      let t : states L := ⟨_, (residual_mem_iff L).mpr hw⟩
      exact ⟨s,t,trivial,(residual_run_iff (u := []) (s := s) rfl).mpr rfl,trivial⟩
    · rintro ⟨s,t,_,h,_⟩
      obtain ⟨u,_,hu⟩ := s.property
      have h' := (residual_run_iff hu.symm).mp h
      have hw := t.property
      rw [h',residual_mem_iff] at hw
      exact L.factor u w [] (by simpa using hw)

namespace Realization

variable (M : Realization L Q)

/-- Uniqueness of the state after a legal past. This stronger hypothesis
is needed only for the full residual-count bound, not for cross-splicing. -/
def UniquePresent : Prop :=
  ∀ w s t, M.initial s → M.initial t → ∀ q r,
    Run M.step s w q → Run M.step t w r → q = r

private theorem suffix_iff (hu : M.UniquePresent) {s q : Q} (hs : M.initial s)
    (hp : Run M.step s u q) :
    L.legal (u ++ w) ↔ ∃ t, Run M.step q w t ∧ M.final t := by
  rw [M.exact_language]
  constructor
  · rintro ⟨s',t,hs',hr,ht⟩
    obtain ⟨q',hp',hw⟩ := run_append_iff.mp hr
    exact ⟨t,(hu u s' s hs' hs q' q hp' hp) ▸ hw,ht⟩
  · rintro ⟨t,hw,ht⟩
    exact ⟨s,t,hs,run_append_iff.mpr ⟨q,hp,hw⟩,ht⟩

theorem residual_injection (hu : M.UniquePresent) :
    ∃ f : states L → Q, Function.Injective f := by
  have rep : ∀ s : states L, ∃ q, ∀ w, w ∈ s.val ↔ ∃ t, Run M.step q w t ∧ M.final t := by
    intro s
    obtain ⟨u,h,he⟩ := s.property
    obtain ⟨s',q,hs',hp,_⟩ := (M.exact_language _).mp h
    rw [← he]
    exact ⟨q,fun _ => M.suffix_iff hu hs' hp⟩
  choose f hf using rep
  refine ⟨f,fun s t h => Subtype.ext (Set.ext (fun w => ?_))⟩
  rw [hf s, hf t, h]

theorem residual_bound [Fintype Q] (hu : M.UniquePresent) :
    (states L).Finite ∧ (states L).ncard ≤ Fintype.card Q := by
  obtain ⟨f,hf⟩ := M.residual_injection hu
  haveI : Finite (states L) := Finite.of_injective f hf
  letI := Fintype.ofFinite (states L)
  exact ⟨Set.toFinite _, by simpa [Set.ncard_eq_toFinset_card'] using Fintype.card_le_of_injective f hf⟩

end Realization

/-- Starting only at the empty-past residual gives the same language. -/
def rooted (L : Factorial A) : Realization L (states L) where
  step := residualStep L
  initial := fun s => s.val = residual L []
  final := fun _ => True
  exact_language := by
    intro w
    constructor
    · intro hw
      let s : states L := ⟨_, (residual_mem_iff L).mpr (empty_legal L)⟩
      let t : states L := ⟨_, (residual_mem_iff L).mpr hw⟩
      exact ⟨s,t,rfl,(residual_run_iff (u := []) (s := s) rfl).mpr rfl,trivial⟩
    · rintro ⟨s,t,hs,h,_⟩
      exact ((presentation L).exact_language w).mpr ⟨s,t,trivial,h,trivial⟩

/-- The residual lower bound for `UniquePresent` is attained. -/
theorem rooted_unique (L : Factorial A) : (rooted L).UniquePresent := by
  intro w s t hs ht q r hq hr
  exact Subtype.ext (((residual_run_iff hs).mp hq).trans ((residual_run_iff ht).mp hr).symm)

end Distinctions.FiniteLanguage
