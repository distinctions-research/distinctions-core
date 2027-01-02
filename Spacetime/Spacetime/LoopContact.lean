module

public import Std

@[expose] public section

/-!
# ReturnHome XI. Conjugating transpositions and the observable graph

The two names in a pair are a presentation. Its operation is a permutation.
A repeated name is allowed and denotes the identity. Productivity is a
change of the actual operation, never merely a change of presentation.
-/
namespace ReturnHome.Contact

set_option maxHeartbeats 1000000
abbrev Pair (A : Type) := A × A
variable {A : Type} [DecidableEq A]

def act (e : Pair A) (x : A) := if x = e.1 then e.2 else if x = e.2 then e.1 else x
def via (e f : Pair A) := (act f e.1, act f e.2)
def incidence (e : Pair A) (x : A) := decide (x = e.1) ^^ decide (x = e.2)
def hot (e f : Pair A) := incidence e f.1 ^^ incidence e f.2

@[simp] theorem twice (e : Pair A) (x : A) : act e (act e x) = x := by
  unfold act
  grind

theorem injective (e : Pair A) : Function.Injective (act e) := by
  intro x y h
  simpa using congrArg (act e) h

@[simp] theorem undo (e f : Pair A) : via (via e f) f = e := by
  simp [via]

theorem transport (e f : Pair A) (x : A) :
    act (via e f) (act f x) = act f (act e x) := by
  have inj := injective f
  change (if act f x = act f e.1 then act f e.2 else
    if act f x = act f e.2 then act f e.1 else act f x) = _
  by_cases a : x = e.1
  · subst x
    simp [act]
  have p := mt (@inj x e.1) a
  by_cases b : x = e.2
  · subst x
    rw [ite_eq_right p,ite_eq_left rfl]
    simp [act,a]
  have q := mt (@inj x e.2) b
  rw [ite_eq_right p,ite_eq_right q]
  simp [act,a,b]

/-- Requiring agreement on every continuation input uniquely fixes
the transported function even if it was not assumed to be a permutation. -/
theorem forced (e f : Pair A) (g : A → A)
    (law : ∀ x, g (act f x) = act f (act e x)) : g = act (via e f) := by
  funext x
  have h := (law (act f x)).trans (transport e f (act f x)).symm
  simpa using h

@[simp] theorem cold_self (e : Pair A) : hot e e = false := by
  unfold hot incidence
  grind

theorem symmetry (e f : Pair A) : hot e f = hot f e := by
  unfold hot incidence
  grind

theorem row_update (e f : Pair A) (x : A) :
    incidence (via e f) x = (incidence e x ^^ (hot e f && incidence f x)) := by
  simp only [via,incidence,hot,act]
  grind

theorem detect (e f : Pair A) : hot e f = true ↔ act (via e f) ≠ act e := by
  constructor
  · intro h same
    have eq := congrFun same f.1
    simp only [hot,incidence,via,act] at h eq
    grind
  · intro changed
    apply Classical.byContradiction
    intro hc
    apply changed
    funext x
    simp only [hot,incidence,via,act] at hc ⊢
    grind

theorem overlap_update (x y z : Pair A) :
    hot (via x y) z = (hot x z ^^ (hot x y && hot y z)) := by
  unfold hot
  rw [row_update,row_update]
  unfold hot
  grind

@[simp] theorem remains_hot (x y : Pair A) : hot (via x y) y = hot x y := by
  simp [overlap_update]

theorem incidence_determines (x y : Pair A)
    (same : ∀ i, incidence x i = incidence y i) : act x = act y := by
  funext t
  have a := same x.1
  have b := same x.2
  have c := same y.1
  have d := same y.2
  unfold incidence at a b c d
  unfold act
  grind

/-- Three successive legal contacts exchange the two operations.
Both later contacts really are productive, including with repeated pairs
elsewhere in the system. This is equality of functions. -/
theorem pivot_exchange (x y : Pair A) (live : hot x y = true) :
    let x' := via x y
    let y' := via y x'
    hot y x' = true ∧ hot x' y' = true ∧
    act (via x' y') = act y ∧ act y' = act x := by
  dsimp only
  have second : hot y (via x y) = true := by rw [symmetry,remains_hot,live]
  have third : hot (via x y) (via y (via x y)) = true := by rw [symmetry,remains_hot,second]
  refine ⟨second,third,?_,?_⟩
  · apply incidence_determines
    intro i
    rw [row_update,third,row_update y,second,row_update,live]
    grind
  · apply incidence_determines
    intro i
    rw [row_update,second,row_update,live]
    grind

variable {I : Type} [DecidableEq I]
abbrev Graph (I : Type) := I → I → Bool
def graph (s : I → Pair A) : Graph I := fun i j => hot (s i) (s j)
def contact (s : I → Pair A) (i j : I) :=
  fun k => if k = i then via (s i) (s j) else s k

/-- The update is autonomous on the observable graph. Cold requests
make no change. On a hot request add row j to row i and column j to
column i over the two-element field. -/
def update (g : Graph I) (i j : I) : Graph I :=
  fun a b => (g a b ^^ (decide (a = i) && g i j && g j b)) ^^
    (decide (b = i) && g i j && g a j)

theorem quotient_step (s : I → Pair A) (i j : I) :
    graph (contact s i j) = update (graph s) i j := by
  funext a b
  by_cases ha : a = i
  · subst a
    by_cases hb : b = i
    · subst b
      simp [update,graph,contact,symmetry (s j) (s i)]
    · simp [update,graph,contact,hb,overlap_update]
  by_cases hb : b = i
  · subst b
    simp only [update,graph,contact]
    rw [ite_eq_right ha,ite_eq_left True.intro,symmetry (s a),overlap_update,
        symmetry (s i) (s a),symmetry (s j) (s a)]
    simp [ha]
  simp [update,graph,contact,ha,hb]

def simulate (s : I → Pair A) (w : List (I × I)) :=
  w.foldl (fun z e => contact z e.1 e.2) s
def predict (g : Graph I) (w : List (I × I)) :=
  w.foldl (fun z e => update z e.1 e.2) g

theorem future (s : I → Pair A) (w : List (I × I)) :
    graph (simulate s w) = predict (graph s) w := by
  induction w generalizing s with
  | nil => rfl
  | cons e w ih =>
    exact (ih (contact s e.1 e.2)).trans (by rw [quotient_step]; rfl)

theorem same_future (s t : I → Pair A) (h : graph s = graph t) (w : List (I × I)) :
    graph (simulate s w) = graph (simulate t w) := by rw [future,future,h]

/-! ## A constructive separating word for a hidden initial graph

Process only the directed requests x ← j from the list. Each must be
productive at the moment of its use. -/
def legal (g : Graph I) (x : I) : List I → Prop
  | [] => True
  | i :: t => g x i = true ∧ legal (update g x i) x t

/-- Chordless path from y via the listed intermediates to z.
Every shortest path has this property. -/
inductive Corridor (base : Graph I) (z : I) : I → List I → Prop
  | last (y : I) (edge : base y z = true) : Corridor base z y []
  | more (y t : I) (rest : List I) (edge : base y t = true)
      (noChord : ∀ j ∈ z::rest, base y j = false)
      (path : Corridor base z t rest) : Corridor base z y (t::rest)

theorem away (g : Graph I) (x t i j : I) (a : x ≠ i) (b : x ≠ j) :
    update g x t i j = g i j := by
  simp [update,Ne.symm a,Ne.symm b]

theorem slide (g : Graph I) (x t j : I) (e : g x t = true) (b : x ≠ j) :
    update g x t x j = (g x j ^^ g t j) := by
  simp [update,e,Ne.symm b]

theorem separate_aux {base : Graph I} {z y : I} {rest : List I}
    (walk : Corridor base z y rest) (x : I) (g h : Graph I)
    (outside : ∀ j ∈ z::rest, x ≠ j)
    (row : ∀ j ∈ z::rest, g x j = base y j)
    (tail : ∀ i ∈ rest, ∀ j ∈ z::rest, g i j = base i j)
    (agree : ∀ i ∈ rest, h i z = base i z)
    : legal g x (rest++[z]) ∧ (h x z ≠ g x z → ¬legal h x (rest++[z])) := by
  induction walk generalizing g h with
  | last y edge =>
    have hotg := (row z (by simp)).trans edge
    simp [legal,hotg]
  | more y t r edge off p ih =>
    have hit := (row t (by simp)).trans edge
    have out (j) (mem : j ∈ z::r) := outside j (by simp at mem ⊢; grind)
    have nt := outside t (by simp)
    have nz := out z (by simp)
    have rows (j) (mem : j ∈ z::r) : update g x t x j = base t j := by
      have old : j ∈ z::t::r := by simp at mem ⊢; grind
      rw [slide _ _ _ _ hit (out j mem), row _ old, off _ mem,
          tail t (by simp) j old]
      simp
    have tails (i) (mem : i ∈ r) (j) (mj : j ∈ z::r) :
        update g x t i j = base i j := by
      rw [away _ _ _ _ _ (out i (by simp [mem])) (out j mj)]
      exact tail _ (by simp [mem]) _ (by simp at mj ⊢; grind)
    have eq (i) (mem : i ∈ r) : update h x t i z = base i z := by
      rw [away _ _ _ _ _ (out i (by simp [mem])) nz]
      exact agree _ (by simp [mem])
    obtain ⟨ok,no⟩ := ih _ _ out rows tails eq
    refine ⟨⟨hit,ok⟩,?_⟩
    rintro diff ⟨e,runs⟩
    apply no _ runs
    have ht := agree t (by simp)
    have gt := tail t (by simp) z (by simp)
    rw [slide _ _ _ _ e nz,slide _ _ _ _ hit nz]
    grind

/-- The far endpoint distinguishes the two graphs after a productive
slide. Agreement is required only for the intermediate-to-terminal edges. -/
theorem separating_word {g h : Graph I} {x z : I} {rest : List I}
    (path : Corridor g z x rest) (awayX : ∀ j ∈ z::rest, x ≠ j)
    (agree : ∀ i ∈ rest, h i z = g i z)
    (diff : h x z ≠ g x z) :
    legal g x (rest++[z]) ∧ ¬legal h x (rest++[z]) := by
  obtain ⟨yes,no⟩ := separate_aux path x g h awayX (fun _ _ => rfl)
    (fun _ _ _ _ => rfl) agree
  exact ⟨yes,no diff⟩

theorem exact_inverse (s : I → Pair A) {i j : I} (ne : i ≠ j) :
    contact (contact s i j) i j = s := by
  funext k
  by_cases e : k = i
  · subst k
    simp [contact,Ne.symm ne]
  · simp [contact,e]

theorem graph_inverse (s : I → Pair A) {i j : I} (ne : i ≠ j) :
    update (update (graph s) i j) i j = graph s := by
  rw [← quotient_step,← quotient_step,exact_inverse _ ne]

def productive (s : I → Pair A) (x : I) : List I → Prop
  | [] => True
  | j :: t => act (via (s x) (s j)) ≠ act (s x) ∧ productive (contact s x j) x t

theorem exact_language (s : I → Pair A) (x : I) (w : List I) :
    legal (graph s) x w ↔ productive s x w := by
  induction w generalizing s with
  | nil => rfl
  | cons j t ih =>
    rw [legal,productive,← quotient_step,ih]
    exact and_congr (detect _ _) Iff.rfl

/-- Two distinct representable graphs cannot coalesce after a common
contact history. This supports reapplying the separator at a later cut. -/
theorem no_merger (s t : I → Pair A) (w : List (I × I))
    (distinct : ∀ e ∈ w, e.1 ≠ e.2) :
    graph (simulate s w) = graph (simulate t w) ↔ graph s = graph t := by
  refine ⟨?_,fun h => same_future s t h w⟩
  induction w generalizing s t with
  | nil => exact id
  | cons e w ih =>
    intro h
    have d := distinct e (by simp)
    have dw : ∀ a ∈ w, a.1 ≠ a.2 :=
      fun a ha => distinct a (List.mem_cons_of_mem _ ha)
    have now := ih (contact s e.1 e.2) (contact t e.1 e.2) dw h
    rw [quotient_step,quotient_step] at now
    rw [← graph_inverse s d,now,graph_inverse t d]

#print axioms no_merger
#print axioms exact_inverse
#print axioms graph_inverse
#print axioms exact_language
#print axioms forced
#print axioms detect
#print axioms row_update
#print axioms pivot_exchange
#print axioms quotient_step
#print axioms same_future
#print axioms separating_word
end ReturnHome.Contact
