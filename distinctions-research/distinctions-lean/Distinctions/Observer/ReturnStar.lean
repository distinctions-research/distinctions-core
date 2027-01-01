module

public import Std

@[expose] public section

/-!
A rooted star of distinguishable but arbitrarily named ports.
The center is none. Outer ports are some x. The mathematical list
describes a possible succession of contacts. It is not given to the
restoration procedure. A step is its own inverse.
-/

namespace Distinctions.Observer.ReturnStar

universe u v k

variable {α : Type u} {β : Type v}

abbrev Port (α : Type u) := Option α

/-- Relabel outer ports without moving the root. -/
def rename (f : α → β) (s : Port α) : Port β := Option.map f s

/-- Follow a pointer relation starting at s. Stop upon returning to
the root or running out of fuel. The implementation needs no order
on port names, no labels shared with another star, and no clock. -/
def scan (p : Port α → Port α) : Nat → Port α → List α
  | 0, _ => []
  | n + 1, s => match p s with
    | none => []
    | some x => x :: scan p n (some x)

/-- An intertwining of two pointer systems is enough for the two
readouts to correspond, including early returns to the root. -/
theorem scan_rename (f : α → β)
    {p : Port α → Port α} {q : Port β → Port β}
    (h : ∀ s, q (rename f s) = rename f (p s)) (n : Nat) (s : Port α) :
    scan q n (rename f s) = (scan p n s).map f := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [scan, h s, scan]
    cases hp : p s with
    | none => rfl
    | some x =>
      change f x :: scan q n (rename f (some x)) =
        f x :: (scan p n (some x)).map f
      rw [ih]

variable [DecidableEq α] [DecidableEq β]

def swap (x : α) : Port α → Port α
  | none => some x
  | some y => if y = x then none else some y

/-- Where an original slot ends up, after the swaps listed left to right. -/
def route : List α → Port α → Port α
  | [], s => s
  | x :: w, s => route w (swap x s)

theorem swap_twice (x : α) (s : Port α) : swap x (swap x s) = s := by
  cases s with
  | none => simp [swap]
  | some y => by_cases h : y = x <;> simp [swap, h]

theorem route_append (u w : List α) (s : Port α) :
    route (u ++ w) s = route w (route u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons x u ih =>
    simp only [List.cons_append, route, ih]

theorem rewind (w : List α) (s : Port α) :
    route w.reverse (route w s) = s := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    simp only [List.reverse_cons, route_append, route, ih]
    exact swap_twice x s

theorem replay (w : List α) (s : Port α) :
    route w (route w.reverse s) = s := by
  simpa only [List.reverse_reverse] using rewind w.reverse s

theorem untouched {x : α} {w : List α} (h : x ∉ w) :
    route w (some x) = some x := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    have hxy : x ≠ y := fun hx => h (List.mem_cons.mpr (Or.inl hx))
    have hw : x ∉ w := fun hx => h (List.mem_cons.mpr (Or.inr hx))
    simp [route, swap, hxy, ih hw]

theorem center {w : List α} (h : w.Nodup) : route w none = w.head? := by
  cases w with
  | nil => rfl
  | cons x w => exact untouched (List.nodup_cons.mp h).1

/-- Each encountered spoke points to the next, or to the center
if the suffix is empty. Together with center and untouched this
specifies the complete cycle, including the empty history. -/
theorem spoke (u : List α) (x : α) (v : List α)
    (h : (u ++ x :: v).Nodup) :
    route (u ++ x :: v) (some x) = v.head? := by
  have hd := List.pairwise_append.mp h
  have hu : x ∉ u := fun hin => hd.2.2 x hin x (by simp) rfl
  have hv := (List.nodup_cons.mp hd.2.1).2
  rw [route_append, untouched hu, route]
  simpa only [swap, if_true] using center hv

theorem scan_suffix {w : List α} (h : w.Nodup)
    (v u : List α) (e : w = u ++ v)
    (s : Port α) (hs : route w s = v.head?)
    (n : Nat) (enough : v.length ≤ n) : scan (route w) n s = v := by
  induction v generalizing u s n with
  | nil =>
    cases n with
    | zero => rfl
    | succ n => rw [scan,hs]; rfl
  | cons x v ih =>
    cases n with
    | zero => simp at enough
    | succ n =>
      have hx : route w (some x) = v.head? := by
        rw [e]
        exact spoke u x v (e ▸ h)
      rw [scan,hs]
      change x :: scan (route w) n (some x) = x :: v
      have e' : w = (u ++ [x]) ++ v := by simp [e]
      rw [ih (u ++ [x]) e' (some x) hx n (by simpa using enough)]

theorem scan_route {w : List α} (h : w.Nodup)
    (n : Nat) (enough : w.length ≤ n) :
    scan (route w) n none = w :=
  scan_suffix h w [] rfl none (center h) n enough

omit [DecidableEq α] in
theorem nodup_rev {w : List α} (h : w.Nodup) : w.reverse.Nodup := by
  apply List.pairwise_reverse.mpr
  exact List.Pairwise.imp (fun hab => Ne.symm hab) h

/-- Directed home pointers from current to original locations. -/
def Restores (w : List α) (p : Port α → Port α) : Prop :=
  ∀ s, p (route w s) = s

theorem home_forced {w : List α} {p : Port α → Port α}
    (hp : Restores w p) : p = route w.reverse := by
  funext s
  simpa only [replay] using hp (route w.reverse s)

theorem scan_home {w : List α} (h : w.Nodup)
    {p : Port α → Port α} (hp : Restores w p)
    (n : Nat) (enough : w.length ≤ n) :
    scan p n none = w.reverse := by
  rw [home_forced hp]
  exact scan_route (nodup_rev h) n (by simpa using enough)

theorem route_unique {w v : List α} (hw : w.Nodup) (hv : v.Nodup)
    (h : route w = route v) : w = v := by
  let n := max w.length v.length
  calc
    w = scan (route w) n none := (scan_route hw _ (Nat.le_max_left _ _)).symm
    _ = scan (route v) n none := by rw [h]
    _ = v := scan_route hv _ (Nat.le_max_right _ _)

theorem swap_rename (f : α → β) (hf : ∀ a b, f a = f b → a = b)
    (x : α) (s : Port α) :
    swap (f x) (rename f s) = rename f (swap x s) := by
  cases s with
  | none => rfl
  | some y =>
    by_cases hy : y = x
    · simp [rename, swap, hy]
    · have hfy : f y ≠ f x := fun hh => hy (hf y x hh)
      simp [rename,swap,hy,hfy]

theorem route_rename (f : α → β) (hf : ∀ a b, f a = f b → a = b)
    (w : List α) (s : Port α) :
    route (w.map f) (rename f s) = rename f (route w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    rw [List.map_cons,route,swap_rename f hf,ih]
    rfl

/-- Two independently named stars may agree on how to return each
obligation without using the same local names. If their home arrows
commute with the physical identification f, they agree on the order. -/
theorem common_order
    {w : List α} {v : List β} (hw : w.Nodup) (hv : v.Nodup)
    {p : Port α → Port α} {q : Port β → Port β}
    (hp : Restores w p) (hq : Restores v q)
    (f : α → β) (h : ∀ s, q (rename f s) = rename f (p s)) :
    v = w.map f := by
  let n := max w.length v.length
  have eq := scan_rename f h n none
  change scan q n none = (scan p n none).map f at eq
  rw [scan_home hv hq n (Nat.le_max_right _ _),
      scan_home hw hp n (Nat.le_max_left _ _),List.map_reverse] at eq
  exact List.reverse_inj.mp eq

theorem equal_home {w v : List α} (hw : w.Nodup) (hv : v.Nodup)
    {p : Port α → Port α} (hp : Restores w p) (hv' : Restores v p) :
    w = v := by
  simpa using (common_order hw hv hp hv' id (by intro s; simp [rename])).symm


/-! ### Arbitrary restoration of unknown payloads -/

abbrev Field (α : Type u) (Y : Type v) := Port α → Y

/-- Contents of the live slots after all swaps. -/
def after (w : List α) (b : Field α β) : Field α β :=
  fun s => b (route w.reverse s)

/-- Any deterministic action correct on every input, without a
linearity, locality, or pointer hypothesis on this action. -/
def Works (w : List α) (D : Field α β → Field α β) : Prop :=
  ∀ b, D (after w b) = b

omit [DecidableEq β] in
theorem inverse_is_solution (w : List α) :
    Works w (after (β := β) w.reverse) := by
  intro b
  funext s
  simp only [after,List.reverse_reverse,rewind]

omit [DecidableEq β] in
theorem action_forced {w : List α} {D : Field α β → Field α β}
    (h : Works w D) (b : Field α β) (s : Port α) :
    D b s = b (route w s) := by
  let input : Field α β := fun a => b (route w a)
  have bs : after w input = b := by
    funext t
    change b (route w (route w.reverse t)) = b t
    rw [replay]
  exact congrFun (bs ▸ h input : D b = input) s

/-- The same action can fulfill two sets of binary obligations
exactly when the net physical permutations coincide. -/
theorem same_action_iff (u w : List α) :
    (∃ D : Field α Bool → Field α Bool, Works u D ∧ Works w D) ↔ route u = route w := by
  constructor
  · rintro ⟨D,h₁,h₂⟩
    funext s
    let b : Field α Bool := fun t => decide (t = route w s)
    have e := (action_forced h₁ b s).symm.trans (action_forced h₂ b s)
    simpa [b] using e
  · intro h
    refine ⟨after u.reverse, inverse_is_solution u, ?_⟩
    intro b
    funext s
    simp only [after, List.reverse_reverse, h, rewind]

/-- The classical state used to select a successful action must
distinguish every two admissible histories on the same ports. -/
theorem program_separates {M : Type k}
    (prepare : List α → M) (act : M → Field α Bool → Field α Bool)
    (ok : ∀ w, w.Nodup → Works w (act (prepare w)))
    {u w : List α} (hu : u.Nodup) (hw : w.Nodup)
    (e : prepare u = prepare w) : u = w := by
  apply route_unique hu hw
  apply (same_action_iff u w).mp
  exact ⟨act (prepare w), e ▸ ok u hu, ok w hw⟩

/-- Two consecutive encounters with the same spoke disappear from
the required action. A stronger same-length counterexample follows. -/
theorem duplicate_empty (x : α) : route [x,x] = route [] := by
  funext s
  exact swap_twice x s

theorem repeat_ambiguity {x y : α} (hne : x ≠ y) :
    [x,x,y,y] ≠ [y,y,x,x] ∧
    (∃ D : Field α Bool → Field α Bool, Works [x,x,y,y] D ∧ Works [y,y,x,x] D) := by
  constructor
  · simp [hne]
  · apply (same_action_iff _ _).mpr
    funext s
    simp only [route, swap_twice]


/-! ### Constructing a local dictionary from two rooted cycles

Rank i < n is the i-th encountered spoke. Index n is the center.
Untouched ports are excluded from the active subsystem.
-/

def rank (w : List α) : Port α → Nat
  | none => w.length
  | some x => w.idxOf x

omit [DecidableEq β] in
theorem rank_active {w : List α} (hw : w.Nodup) (i : Nat) (hi : i ≤ w.length) :
    rank w w[i]? = i := by
  induction w generalizing i with
  | nil =>
    have : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    rfl
  | cons x w ih =>
    cases i with
    | zero => simp [rank]
    | succ i =>
      rw [List.getElem?_cons_succ]
      have hh := List.nodup_cons.mp hw
      have step := ih hh.2 i (by simpa using hi)
      cases he : w[i]? with
      | none =>
        rw [he] at step
        simpa [rank] using congrArg Nat.succ step
      | some y =>
        have hxy : x ≠ y := fun e => hh.1 (e.symm ▸ List.mem_of_getElem? he)
        rw [he] at step
        have hbe : (x == y) = false := by simpa using hxy
        simp [rank,List.idxOf_cons,hbe] at step ⊢
        exact step

/-- Canonical alignment of active ports. Its values on untouched
ports carry no meaning. No identification function is supplied. -/
def matchPorts (w : List α) (v : List β) (s : Port α) : Port β := v[rank w s]?

omit [DecidableEq β] in
theorem match_active {w : List α} (hw : w.Nodup) (v : List β) (i : Nat)
    (hi : i ≤ w.length) : matchPorts w v w[i]? = v[i]? := by
  simp only [matchPorts, rank_active hw i hi]

omit [DecidableEq β] in
theorem match_center (w : List α) (v : List β) (e : w.length = v.length) :
    matchPorts w v none = none := by
  exact List.getElem?_eq_none (Nat.le_of_eq e.symm)

theorem match_inverse {w : List α} {v : List β} (hw : w.Nodup) (hv : v.Nodup)
    (e : w.length = v.length) (i : Nat) (hi : i ≤ w.length) :
    matchPorts v w (matchPorts w v w[i]?) = w[i]? := by
  rw [match_active hw v i hi, match_active hv w i (Nat.le_trans hi (Nat.le_of_eq e))]

/-- Direct and relayed dictionaries give the same answer
on every encountered port and the root. -/
theorem match_coherent {γ : Type k} {w : List α} {v : List β} (t : List γ)
    (hw : w.Nodup) (hv : v.Nodup) (e : w.length = v.length)
    (i : Nat) (hi : i ≤ w.length) :
    matchPorts v t (matchPorts w v w[i]?) = matchPorts w t w[i]? := by
  rw [match_active hw v i hi, match_active hv t i (Nat.le_trans hi (Nat.le_of_eq e)),
      match_active hw t i hi]

theorem spoke_index {w : List α} (hw : w.Nodup)
    (i : Nat) (hi : i < w.length) :
    route w w[i]? = w[i+1]? := by
  have he : w.take i ++ w[i] :: w.drop (i+1) = w := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hd : (w.take i ++ w[i] :: w.drop (i+1)).Nodup := he.symm ▸ hw
  have hp := spoke (w.take i) w[i] (w.drop (i+1)) hd
  rw [he,List.head?_drop] at hp
  rw [List.getElem?_eq_getElem hi,hp]

/-- The constructed dictionary commutes with the forward obligation
on the entire active cycle. -/
theorem match_commutes {w : List α} {v : List β} (hw : w.Nodup) (hv : v.Nodup)
    (e : w.length = v.length) (i : Nat) (hi : i ≤ w.length) :
    route v (matchPorts w v w[i]?) = matchPorts w v (route w w[i]?) := by
  rw [match_active hw v i hi]
  rcases Nat.eq_or_lt_of_le hi with hi' | hi'
  · rw [List.getElem?_eq_none (Nat.le_of_eq hi'.symm),
        List.getElem?_eq_none (Nat.le_of_eq (hi'.trans e).symm),
        center hw,center hv,List.head?_eq_getElem?,List.head?_eq_getElem?,
        match_active hw v 0 (Nat.zero_le _)]
  · rw [spoke_index hw i hi',spoke_index hv i (by omega),
        match_active hw v (i+1) hi']

/-- A root-preserving physical identification that commutes with
all the required arrows is forced to be this dictionary on active ports. -/
theorem match_unique {w : List α} {v : List β} (hw : w.Nodup) (hv : v.Nodup)
    (e : w.length = v.length) (T : Port α → Port β)
    (root : T none = none)
    (comm : ∀ i : Nat, i ≤ w.length → route v (T w[i]?) = T (route w w[i]?))
    (i : Nat) (hi : i ≤ w.length) :
    T w[i]? = matchPorts w v w[i]? := by
  rw [match_active hw v i hi]
  induction i with
  | zero =>
    have h := comm w.length (Nat.le_refl _)
    rw [List.getElem?_eq_none (Nat.le_refl _),root,center hw,center hv,
        List.head?_eq_getElem?,List.head?_eq_getElem?] at h
    exact h.symm
  | succ i ih =>
    have h := comm i (by omega)
    rw [ih (by omega),spoke_index hw i hi,spoke_index hv i (by omega)] at h
    exact h.symm



/-! ### What if each station sees only its unordered neighbors?

Both incident arrows survive but each local reading may swap their roles
independently. The physical setting below is a common set of slots,
or two sets transported by a physical identification before comparison.
-/

/-- No preselected orientation, even locally. The disjunction is
inside the universal quantifier. -/
def SameNeighbors (w v : List α) : Prop :=
  ∀ s : Port α,
    (route v s = route w s ∧ route v.reverse s = route w.reverse s) ∨
    (route v s = route w.reverse s ∧ route v.reverse s = route w s)

/-- Directional agreement propagates over a single contact link. -/
theorem propagate {w v : List α} (h : SameNeighbors w v)
    (s : Port α) (he : route v s = route w s) :
    route v (route w s) = route w (route w s) := by
  rcases h (route w s) with good | flip
  · exact good.1
  · have e := flip.2
    rw [← he, rewind] at e
    rw [flip.1,rewind]
    simpa only [he] using e

/-- One oriented root witness determines the entire cycle. -/
theorem from_center {w v : List α} (hw : w.Nodup)
    (h : SameNeighbors w v) (h₀ : route v none = route w none) :
    route v = route w := by
  have along : ∀ i : Nat, i < w.length → route v w[i]? = route w w[i]? := by
    intro i hi
    induction i with
    | zero =>
      have h₁ := propagate h none h₀
      rw [center hw,List.head?_eq_getElem?] at h₁
      exact h₁
    | succ i ih =>
      have h₁ := propagate h w[i]? (ih (by omega))
      rw [spoke_index hw i (by omega)] at h₁
      exact h₁
  funext s
  cases s with
  | none => exact h₀
  | some x =>
    by_cases hx : x ∈ w
    · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hi
      simpa only [hi] using along i lt
    · rcases h (some x) with good | flip
      · exact good.1
      · have hr : x ∉ w.reverse := by simpa using hx
        rw [flip.1,untouched hr,untouched hx]

/-- Local unordered evidence recovers precisely one common
betweenness order. The only ambiguity is simultaneous reversal. -/
theorem order_up_to_reversal {w v : List α} (hw : w.Nodup) (hv : v.Nodup) :
    SameNeighbors w v ↔ v = w ∨ v = w.reverse := by
  constructor
  · intro h
    rcases h none with good | flip
    · exact Or.inl (route_unique hv hw (from_center hw h good.1))
    · have h' : SameNeighbors w.reverse v := by
        intro s
        rw [List.reverse_reverse]
        exact (h s).symm
      exact Or.inr (route_unique hv (nodup_rev hw) (from_center (nodup_rev hw) h' flip.1))
  · rintro (rfl | rfl) s
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,by rw [List.reverse_reverse]⟩

/-- A single unambiguous directed relationship anywhere on this
connected cycle resolves the two possible global orientations. -/
theorem one_witness {w v : List α} (hw : w.Nodup) (hv : v.Nodup)
    (h : SameNeighbors w v) (s : Port α) (e : route v s = route w s)
    (asym : route w s ≠ route w.reverse s) : v = w := by
  rcases (order_up_to_reversal hw hv).mp h with good | flip
  · exact good
  · rw [flip] at e
    exact (asym e.symm).elim


/-! ### Gluing private stars

Every observer i has its own type A i. An edge associates one local
Boolean test at each endpoint. Their polarity can be chosen separately
for each edge, provided the same physical test is interpreted at its
two ends. No test is required outside its edge.
-/

/-- Which of two local ports occurs first? -/
def earlier (a b : α) (w : List α) : Bool :=
  decide ((w.filter fun x => decide (x = a ∨ x = b)).head? = some a)

/-- Each local pair probe is odd under reversal whenever the two
selected distinct ports each occur once. -/
theorem earlier_reverse {a b : α} {w : List α} (hab : a ≠ b)
    (occurs : let l := w.filter fun x => decide (x = a ∨ x = b)
              l = [a,b] ∨ l = [b,a]) :
    earlier a b w.reverse = !(earlier a b w) := by
  rcases occurs with ha | hb
  · unfold earlier
    rw [List.filter_reverse,ha]
    simp [Ne.symm hab]
  · unfold earlier
    rw [List.filter_reverse,hb]
    simp [Ne.symm hab]

/-- A finite chain of comparisons, with no extra graph API. -/
inductive Reach {I : Type k} (E : I → I → Prop) (i : I) : I → Prop where
  | here : Reach E i i
  | step {j l : I} : Reach E i j → E j l → Reach E i l

def orient (σ : Bool) (w : List α) : List α :=
  if σ then w.reverse else w

section Propagation
variable {I : Type k} {A : I → Type u} [∀ i, DecidableEq (A i)]

/-- Two candidate accounts that agree with the same unordered local
arrow pairs and pass the same edge tests differ at most by a global
reversal. This is uniqueness given existence, not a proof of existence. -/
theorem shared_orientation
    (w v : ∀ i, List (A i)) (hw : ∀ i, (w i).Nodup) (hv : ∀ i, (v i).Nodup)
    (localReadings : ∀ i, SameNeighbors (w i) (v i))
    (E : I → I → Prop) (root : I) (conn : ∀ j, Reach E root j)
    (probe : ∀ i, I → List (A i) → Bool)
    (oddProbes : ∀ i j, E i j →
      (probe i j (w i).reverse = !(probe i j (w i))) ∧
      (probe j i (w j).reverse = !(probe j i (w j))))
    (passW : ∀ i j, E i j → probe i j (w i) = probe j i (w j))
    (passV : ∀ i j, E i j → probe i j (v i) = probe j i (v j)) :
    ∃ σ : Bool, ∀ i, v i = orient σ (w i) := by
  have alternatives := fun i => (order_up_to_reversal (hw i) (hv i)).mp (localReadings i)
  have start : ∃ σ, v root = orient σ (w root) := by
    rcases alternatives root with yes | no
    · exact ⟨false,yes⟩
    · exact ⟨true,no⟩
  obtain ⟨σ, hσ⟩ := start
  refine ⟨σ,?_⟩
  intro i
  have p := conn i
  induction p with
  | here => exact hσ
  | @step j l _ h ih =>
    have e := passV j l h
    have f := passW j l h
    obtain ⟨oj,ol⟩ := oddProbes j l h
    rw [ih] at e
    cases σ with
    | false =>
      rcases alternatives l with yes | no
      · exact yes
      · change probe j l (w j) = probe l j (v l) at e
        rw [f,no,ol] at e
        exact ((Bool.eq_not_self _).mp e).elim
    | true =>
      rcases alternatives l with yes | no
      · change probe j l (w j).reverse = probe l j (v l) at e
        rw [oj,f,yes] at e
        exact ((Bool.not_eq_self _).mp e).elim
      · exact no

end Propagation
end Distinctions.Observer.ReturnStar
