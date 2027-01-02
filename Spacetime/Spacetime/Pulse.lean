module

@[expose] public section

/-
An open path of 2*k+1 sites. A word is represented by a function on
natural numbers whose entries from 0 to k are used. An encounter is
tested at every start j for which j+2 ≤ 2*k. The law F takes no periodic boundary,
temporal schedule, supplied pivot or additional reaction rule.
-/
namespace PathPulse

universe u
variable {C : Type u}

/-- A word on [0,k] with distinct entries at distances one and two. -/
def Proper (a : Nat → C) (k : Nat) : Prop :=
  ∀ i j, i < j → j ≤ k → j ≤ i+2 → a i ≠ a j

/-- For k ≥ 2, it suffices that every three successive letters differ. -/
theorem proper_of_triples {a : Nat → C} {k : Nat} (hk : 2 ≤ k)
    (h : ∀ i, i+2 ≤ k →
      a i ≠ a (i+1) ∧ a i ≠ a (i+2) ∧ a (i+1) ≠ a (i+2)) :
    Proper a k := by
  intro i j hij hj hgap
  by_cases h2 : j = i+2
  · subst j; exact (h i hj).2.1
  have h1 : j = i+1 := by omega
  subst j
  by_cases hi : i+2 ≤ k
  · exact (h i hi).1
  · have hh := (h (i-1) (by omega)).2.2
    rwa [show i-1+1 = i by omega, show i-1+2 = i+1 by omega] at hh

/-- Index of the word letter carried at physical site j in phase t. -/
def ix (t j : Nat) : Nat :=
  let i := j / 2
  if j % 2 = 0 then
    if i < t then i+1 else if i = t then i else i-1
  else if i < t then i else i+1

def X (a : Nat → C) (t : Nat) : Nat → C := fun j => a (ix t j)

theorem ix_even (t i : Nat) :
    ix t (2*i) = if i < t then i+1 else if i = t then i else i-1 := by
  simp [ix]

theorem ix_odd (t i : Nat) :
    ix t (2*i+1) = if i < t then i else i+1 := by
  unfold ix
  simp [show (2*i+1)/2 = i by omega, show (2*i+1)%2 = 1 by omega]

theorem ix_bound {t k j : Nat} (ht : t ≤ k) (hj : j ≤ 2*k) : ix t j ≤ k := by
  unfold ix
  dsimp only
  split <;> split <;> try omega
  split <;> omega

theorem ix_adjacent (t j : Nat) :
    ix t j ≠ ix t (j+1) ∧ ix t j ≤ ix t (j+1)+2 ∧ ix t (j+1) ≤ ix t j+2 := by
  rcases (show ∃ i, j = 2*i ∨ j = 2*i+1 from ⟨j/2, by omega⟩) with ⟨i,h|h⟩
  · rw [h, ix_even, ix_odd]
    split <;> try omega
    split <;> omega
  · rw [h, show 2*i+1+1 = 2*(i+1) by omega, ix_odd, ix_even]
    repeat' first | omega | split

theorem ix_outer (t j : Nat) :
    (ix t j = ix t (j+2) ↔ j = 2*t ∨ j+2 = 2*t) ∧
    ix t j ≤ ix t (j+2)+2 ∧ ix t (j+2) ≤ ix t j+2 := by
  rcases (show ∃ i, j = 2*i ∨ j = 2*i+1 from ⟨j/2, by omega⟩) with ⟨i,h|h⟩
  · rw [h, show 2*i+2 = 2*(i+1) by omega, ix_even, ix_even]
    repeat' first | omega | split
  · rw [h, show 2*i+1+2 = 2*(i+1)+1 by omega, ix_odd, ix_odd]
    repeat' first | omega | split


theorem close_neq {a : Nat → C} {k i j : Nat} (ha : Proper a k)
    (hi : i ≤ k) (hj : j ≤ k) (hne : i ≠ j)
    (hij : i ≤ j+2) (hji : j ≤ i+2) : a i ≠ a j := by
  by_cases h : i < j
  · exact ha i j h hj hji
  · exact Ne.symm (ha j i (by omega) hi hij)

theorem adjacent_neq {a : Nat → C} {k t j : Nat} (ha : Proper a k)
    (ht : t ≤ k) (hj : j+1 ≤ 2*k) : X a t j ≠ X a t (j+1) := by
  have h := ix_adjacent t j
  unfold X
  exact close_neq ha (ix_bound ht (by omega)) (ix_bound ht hj) h.1 h.2.1 h.2.2

theorem outer_eq {a : Nat → C} {k t j : Nat} (ha : Proper a k)
    (ht : t ≤ k) (hj : j+2 ≤ 2*k) :
    X a t j = X a t (j+2) ↔ j = 2*t ∨ j+2 = 2*t := by
  have h := ix_outer t j
  rw [← h.1]
  constructor
  · intro heq
    by_cases hh : ix t j = ix t (j+2)
    · exact hh
    · exact False.elim ((close_neq ha (ix_bound ht (by omega))
        (ix_bound ht hj) hh h.2.1 h.2.2) heq)
  · exact fun h' => congrArg a h'

variable [DecidableEq C]

/-- Exchange names on a two-name triple only. -/
def scatter : C × C × C → C × C × C
  | (a,b,c) => if a = b then (c,c,a) else if a = c then (b,a,b)
               else if b = c then (b,a,a) else (a,b,c)

def window (x : Nat → C) (j : Nat) : C × C × C := (x j,x (j+1),x (j+2))

def write (x : Nat → C) (j : Nat) (z : C × C × C) : Nat → C :=
  fun m => if m = j then z.1 else if m = j+1 then z.2.1
    else if m = j+2 then z.2.2 else x m

def F (x : Nat → C) (j : Nat) : Nat → C := write x j (scatter (window x j))

omit [DecidableEq C] in
theorem write_same (x : Nat → C) (j : Nat) : write x j (window x j) = x := by
  funext m
  unfold write window
  split <;> simp_all
  split <;> simp_all

omit [DecidableEq C] in
theorem window_write (x : Nat → C) (j : Nat) (z : C × C × C) :
    window (write x j z) j = z := by
  simp [write, window]

theorem changes_iff (x : Nat → C) (j : Nat) :
    F x j ≠ x ↔ scatter (window x j) ≠ window x j := by
  constructor
  · intro h ha
    apply h
    rw [F,ha,write_same]
  · intro h ha
    apply h
    have hw := congrArg (fun y => window y j) ha
    simpa only [F,window_write] using hw

/-- The complete list of changing windows, including at both endpoints. -/
theorem active_iff {a : Nat → C} {k t j : Nat} (ha : Proper a k)
    (ht : t ≤ k) (hj : j+2 ≤ 2*k) :
    F (X a t) j ≠ X a t ↔ j = 2*t ∨ j+2 = 2*t := by
  have h01 := adjacent_neq (j:=j) ha ht (by omega)
  have h12 := adjacent_neq (j:=j+1) ha ht hj
  rw [changes_iff, ← outer_eq ha ht hj]
  unfold window
  simp only [scatter]
  grind


omit [DecidableEq C] in
theorem ix_off {t j : Nat} (h0 : j ≠ 2*t) (h1 : j ≠ 2*t+1)
    (h2 : j ≠ 2*t+2) : ix t j = ix (t+1) j := by
  unfold ix
  dsimp only
  repeat' first | omega | split

omit [DecidableEq C] in
theorem window_now (a : Nat → C) (t : Nat) :
    window (X a t) (2*t) = (a t,a (t+1),a t) := by
  unfold window X
  rw [show 2*t+2 = 2*(t+1) by omega, ix_even, ix_odd, ix_even]
  simp [show ¬ t+1 < t by omega]

omit [DecidableEq C] in
theorem window_next (a : Nat → C) (t : Nat) :
    window (X a (t+1)) (2*t) = (a (t+1),a t,a (t+1)) := by
  unfold window X
  rw [show 2*t+2 = 2*(t+1) by omega, ix_even, ix_odd, ix_even]
  simp

theorem scatter_aba (u v : C) : scatter (u,v,u) = (v,u,v) := by
  simp only [scatter]
  grind

omit [DecidableEq C] in
theorem patch {x y : Nat → C} {j : Nat}
    (hoff : ∀ m, m ≠ j → m ≠ j+1 → m ≠ j+2 → x m = y m) :
    write x j (window y j) = y := by
  funext m
  unfold write window
  split
  · subst m; rfl
  split
  · subst m; rfl
  split
  · subst m; rfl
  exact hoff m (by assumption) (by assumption) (by assumption)

/-- The forward transport identity holds even for words with repeated letters. -/
theorem forward (a : Nat → C) (t : Nat) :
    F (X a t) (2*t) = X a (t+1) := by
  rw [F, window_now, scatter_aba, ← window_next]
  apply patch
  intro m hm hm1 hm2
  exact congrArg a (ix_off hm hm1 hm2)

/-- The same contact on the next state undoes the transfer. -/
theorem backward (a : Nat → C) (t : Nat) :
    F (X a (t+1)) (2*t) = X a t := by
  rw [F, window_next, scatter_aba, ← window_now]
  apply patch
  intro m hm hm1 hm2
  exact congrArg a (ix_off hm hm1 hm2).symm

/-- Summary for the finite path. The input and output agree at all exterior
sites. At either end only the inward step changes the configuration. -/
theorem path_law {a : Nat → C} {k t j : Nat} (ha : Proper a k)
    (ht : t ≤ k) (hj : j+2 ≤ 2*k) :
    (F (X a t) j ≠ X a t ↔ j = 2*t ∨ j+2 = 2*t) ∧
    (j = 2*t → t < k ∧ F (X a t) j = X a (t+1)) ∧
    (j+2 = 2*t → 0 < t ∧ F (X a t) j = X a (t-1)) := by
  refine ⟨active_iff ha ht hj, ?_, ?_⟩
  · intro h
    subst j
    exact ⟨by omega, forward a t⟩
  · intro h
    refine ⟨by omega, ?_⟩
    rw [show j = 2*(t-1) by omega]
    exact (show F (X a t) (2*(t-1)) = X a (t-1) by
      have hh := backward a (t-1)
      rwa [show t-1+1 = t by omega] at hh)


omit [DecidableEq C] in
theorem named_discrimination {a : Nat → C} {k t u : Nat} (ha : Proper a k)
    (htu : t < u) (hu : u ≤ k) : X a t (2*t+1) ≠ X a u (2*t+1) := by
  unfold X
  rw [ix_odd, ix_odd]
  simp only [Nat.lt_irrefl, ite_false, htu, ite_true]
  exact Ne.symm (ha t (t+1) (by omega) (by omega) (by omega))

omit [DecidableEq C] in
theorem named_injective {a : Nat → C} {k t u : Nat} (ha : Proper a k)
    (ht : t ≤ k) (hu : u ≤ k) (heq : X a t = X a u) : t = u := by
  by_cases h : t < u
  · exact False.elim (named_discrimination ha h hu (congrFun heq _))
  by_cases h' : u < t
  · exact False.elim (named_discrimination ha h' ht (congrFun heq.symm _))
  omega

omit [DecidableEq C] in
/-- Even the comparisons at distance two identify a phase when k ≥ 2.
At k = 1 the two phases have the same equality partition. -/
theorem equality_injective {a : Nat → C} {k t u : Nat} (ha : Proper a k)
    (hk : 2 ≤ k) (ht : t ≤ k) (hu : u ≤ k)
    (same : ∀ j, j+2 ≤ 2*k → (X a t j = X a t (j+2) ↔ X a u j = X a u (j+2))) :
    t = u := by
  have compare : ∀ i, i < k → (i = t ∨ i+1 = t ↔ i = u ∨ i+1 = u) := by
    intro i hi
    have h := same (2*i) (by omega)
    rw [outer_eq ha ht (by omega), outer_eq ha hu (by omega)] at h
    omega
  by_cases h : t = 0
  · have h0 := compare 0 (by omega)
    have h1 := compare 1 (by omega)
    omega
  by_cases h' : t = k
  · have h0 := compare (k-2) (by omega)
    have h1 := compare (k-1) (by omega)
    omega
  have h0 := compare (t-1) (by omega)
  have h1 := compare t (by omega)
  omega

/-- An arbitrary physical contact changes the path phase by at most one. -/
theorem step_bound {a : Nat → C} {k t j : Nat} (ha : Proper a k)
    (ht : t ≤ k) (hj : j+2 ≤ 2*k) :
    ∃ u, u ≤ k ∧ F (X a t) j = X a u ∧ t ≤ u+1 ∧ u ≤ t+1 := by
  have h := path_law ha ht hj
  by_cases heq : F (X a t) j = X a t
  · exact ⟨t,ht,heq,by omega,by omega⟩
  rcases h.1.mp heq with h'|h'
  · exact ⟨t+1, (h.2.1 h').1, (h.2.1 h').2,by omega,by omega⟩
  · exact ⟨t-1,by omega,(h.2.2 h').2,by omega,by omega⟩

/-- Any sequence of n contacts, even if some do nothing. -/
inductive Contacts (k : Nat) (x : Nat → C) : Nat → (Nat → C) → Prop where
  | zero : Contacts k x 0 x
  | step {n j : Nat} {y : Nat → C} : Contacts k x n y → j+2 ≤ 2*k →
      Contacts k x (n+1) (F y j)

/-- Every physically reachable state stays on the path, with a speed bound. -/
theorem confined {a : Nat → C} {k t n : Nat} {y : Nat → C}
    (ha : Proper a k) (ht : t ≤ k) (h : Contacts k (X a t) n y) :
    ∃ u, u ≤ k ∧ y = X a u ∧ t ≤ u+n ∧ u ≤ t+n := by
  induction h with
  | zero => exact ⟨t,ht,rfl,by omega,by omega⟩
  | @step n j y _ hj ih =>
    obtain ⟨v,hv,rfl,_,_⟩ := ih
    obtain ⟨u,hu,heq,_,_⟩ := step_bound ha hv hj
    exact ⟨u,hu,heq,by omega,by omega⟩

theorem march_right (a : Nat → C) (t n : Nat) {k : Nat} (h : t+n ≤ k) :
    Contacts k (X a t) n (X a (t+n)) := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    rw [show t+n.succ = t+n+1 by omega, ← forward]
    exact .step (ih (by omega)) (by omega)

theorem march_left (a : Nat → C) (t n : Nat) {k : Nat} (ht : t ≤ k) (h : n ≤ t) :
    Contacts k (X a t) n (X a (t-n)) := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    have step := backward a (t-n.succ)
    rw [show t-n.succ+1 = t-n by omega] at step
    rw [← step]
    exact .step (ih (by omega)) (by omega)

/-- Exact contact distance between any two phases. Null events are allowed. -/
theorem distance {a : Nat → C} {k t u : Nat}
    (ha : Proper a k) (ht : t ≤ k) (hu : u ≤ k) :
    Contacts k (X a t) ((t-u)+(u-t)) (X a u) ∧
    ∀ n, Contacts k (X a t) n (X a u) → (t-u)+(u-t) ≤ n := by
  constructor
  · by_cases h : t ≤ u
    · have hh := march_right a t (u-t) (k:=k) (by omega)
      rw [show t+(u-t) = u by omega] at hh
      rwa [show t-u+(u-t) = u-t by omega]
    · have hh := march_left a t (t-u) ht (by omega)
      rw [show t-(t-u) = u by omega] at hh
      rwa [show t-u+(u-t) = t-u by omega]
  · intro n h
    obtain ⟨v,hv,heq,_,_⟩ := confined ha ht h
    have := named_injective ha hu hv heq
    omega


/-- A changing first window forces the first two word letters to differ. -/
theorem first_neq {a : Nat → C}
    (h : F (X a 0) 0 ≠ X a 0) : a 0 ≠ a 1 := by
  have h' := (changes_iff _ _).mp h
  have hw : window (X a 0) 0 = (a 0,a 1,a 0) := window_now a 0
  rw [hw, scatter_aba] at h'
  intro ha
  exact h' (by simp [ha])

omit [DecidableEq C] in
theorem window_initial_odd (a : Nat → C) (i : Nat) :
    window (X a 0) (2*i+1) = (a (i+1),a i,a (i+2)) := by
  unfold window X
  rw [show 2*i+1+1 = 2*(i+1) by omega,
      show 2*i+1+2 = 2*(i+1)+1 by omega, ix_odd, ix_even, ix_odd]
  simp

/-- The first changing window and inactive odd windows certify the entire
word. These checks only use the endpoint state in the given encoding. -/
theorem proper_of_initial {a : Nat → C} {k : Nat}
    (hfirst : F (X a 0) 0 ≠ X a 0)
    (hodd : ∀ i, i+2 ≤ k → F (X a 0) (2*i+1) = X a 0) : Proper a k := by
  have propagate : ∀ i, i+2 ≤ k → a i ≠ a (i+1) →
      a i ≠ a (i+2) ∧ a (i+1) ≠ a (i+2) := by
    intro i hi h
    have hfix : scatter (window (X a 0) (2*i+1)) = window (X a 0) (2*i+1) := by
      by_cases h' : scatter (window (X a 0) (2*i+1)) = window (X a 0) (2*i+1)
      · exact h'
      · exact False.elim (((changes_iff _ _).mpr h') (hodd i hi))
    rw [window_initial_odd] at hfix
    simp only [scatter] at hfix
    grind
  have adj : ∀ i, i+1 ≤ k → a i ≠ a (i+1) := by
    intro i hi
    induction i with
    | zero => exact first_neq hfirst
    | succ j ih => exact (propagate j hi (ih (by omega))).2
  intro i j hij hj hgap
  rcases (show j = i+1 ∨ j = i+2 by omega) with h|h
  · subst j; exact adj i hj
  · subst j; exact (propagate i hj (adj i (by omega))).1

/-- An exact characterization for the encoded initial path, including k = 0. -/
theorem proper_iff_initial (a : Nat → C) (k : Nat) :
    Proper a k ↔ ∀ j, j+2 ≤ 2*k → (F (X a 0) j ≠ X a 0 ↔ j = 0) := by
  constructor
  · intro ha j hj
    rw [active_iff ha (by omega) hj]
    omega
  · intro h
    by_cases hk : k = 0
    · intro i j hij hj
      omega
    apply proper_of_initial ((h 0 (by omega)).mpr rfl)
    intro i hi
    by_cases heq : F (X a 0) (2*i+1) = X a 0
    · exact heq
    · have := (h (2*i+1) (by omega)).mp heq
      omega

/-- Consecutive forward moves satisfy the mutual activation condition.
The second encounter would have been inert in the first input and the
first encounter would be inert in the last output. -/
theorem mutual_activation {a : Nat → C} {k t : Nat} (ha : Proper a k) (ht : t+2 ≤ k) :
    F (X a t) (2*(t+1)) = X a t ∧
    F (X a (t+2)) (2*t) = X a (t+2) := by
  have h0 := active_iff (t:=t) (j:=2*(t+1)) ha (by omega) (by omega)
  have h2 := active_iff (t:=t+2) (j:=2*t) ha ht (by omega)
  constructor
  · by_cases h : F (X a t) (2*(t+1)) = X a t
    · exact h
    · have := h0.mp h; omega
  · by_cases h : F (X a (t+2)) (2*t) = X a (t+2)
    · exact h
    · have := h2.mp h; omega


/-- Local converse without assuming an encoding.
On a five-site path, let the left triple change first and the right triple
change next. The right triple starts inert and the left triple ends inert.
If the middle triple is inactive before and between them, the initial five
letters are forced to have the pattern (a,b,a,d,b) with a,b,d distinct. -/
theorem forced_five {a b c d e p q r s v w : C}
    (left : scatter (a,b,c) = (p,q,r)) (left_changes : (p,q,r) ≠ (a,b,c))
    (middle0 : scatter (b,c,d) = (b,c,d))
    (right0 : scatter (c,d,e) = (c,d,e))
    (middle1 : scatter (q,r,d) = (q,r,d))
    (right : scatter (r,d,e) = (s,v,w)) (right_changes : (s,v,w) ≠ (r,d,e))
    (left2 : scatter (p,q,s) = (p,q,s)) :
    a = c ∧ b = e ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d := by
  simp only [scatter] at *
  grind


/-- A proposed trajectory on arbitrary raw states. -/
structure Sweep (k : Nat) (y : Nat → Nat → C) : Prop where
  move : ∀ t, t < k → y (t+1) = F (y t) (2*t)
  active : ∀ t j, t ≤ k → j+2 ≤ 2*k →
    (F (y t) j ≠ y t ↔ j = 2*t ∨ j+2 = 2*t)

theorem off_window (x : Nat → C) {i j : Nat} (h : i < j ∨ j+2 < i) :
    F x j i = x i := by
  simp [F,write, show i ≠ j by omega, show i ≠ j+1 by omega, show i ≠ j+2 by omega]

variable {y : Nat → Nat → C} {k : Nat}

theorem Sweep.future (h : Sweep k y) {t i : Nat} (ht : t ≤ k) (hi : 2*t < i) :
    y t i = y 0 i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [h.move t ht, off_window _ (by omega : i < 2*t ∨ 2*t+2 < i)]
    exact ih (by omega) (by omega)

theorem Sweep.advance (h : Sweep k y) {t : Nat} (ht : t < k) :
    scatter (window (y t) (2*t)) = window (y (t+1)) (2*t) ∧
    window (y (t+1)) (2*t) ≠ window (y t) (2*t) := by
  have hact := (h.active t (2*t) (by omega) (by omega)).mpr (Or.inl rfl)
  rw [h.move t ht, F, window_write]
  exact ⟨rfl, (changes_iff _ _).mp hact⟩

theorem Sweep.inert (h : Sweep k y) {t j : Nat}
    (ht : t ≤ k) (hj : j+2 ≤ 2*k) (hm : j ≠ 2*t) (hn : j+2 ≠ 2*t) :
    scatter (window (y t) j) = window (y t) j := by
  by_cases h' : scatter (window (y t) j) = window (y t) j
  · exact h'
  · exact False.elim (((h.active t j ht hj).mp ((changes_iff _ _).mpr h')).elim hm hn)

theorem Sweep.pattern (h : Sweep k y) {t : Nat} (ht : t+2 ≤ k) :
    y t (2*t) = y 0 (2*t+2) ∧ y 0 (2*t+1) = y 0 (2*t+4) ∧
    y t (2*t) ≠ y 0 (2*t+1) ∧ y t (2*t) ≠ y 0 (2*t+3) ∧
    y 0 (2*t+1) ≠ y 0 (2*t+3) := by
  obtain ⟨l,lc⟩ := h.advance (t:=t) (by omega)
  obtain ⟨r,rc⟩ := h.advance (t:=t+1) ht
  have m0 := h.inert (t:=t) (j:=2*t+1) (by omega) (by omega) (by omega) (by omega)
  have r0 := h.inert (t:=t) (j:=2*t+2) (by omega) (by omega) (by omega) (by omega)
  have m1 := h.inert (t:=t+1) (j:=2*t+1) (by omega) (by omega) (by omega) (by omega)
  have l2 := h.inert (t:=t+2) (j:=2*t) ht (by omega) (by omega) (by omega)
  have left0 : y (t+2) (2*t) = y (t+1) (2*t) := by
    rw [h.move (t+1) ht,off_window _ (by omega)]
  have left1 : y (t+2) (2*t+1) = y (t+1) (2*t+1) := by
    rw [h.move (t+1) ht,off_window _ (by omega)]
  have v : ∀ i, 2*t < i → y t i = y 0 i := fun _ hi => h.future (by omega) hi
  have w : ∀ i, 2*t+2 < i → y (t+1) i = y 0 i :=
    fun _ hi => h.future (by omega) (by omega)
  simp only [window, show 2*(t+1) = 2*t+2 by omega, left0, left1,
    v (2*t+1) (by omega),v (2*t+2) (by omega),v (2*t+3) (by omega),
    v (2*t+4) (by omega),w (2*t+3) (by omega),w (2*t+4) (by omega)] at l lc m0 r0 m1 r rc l2
  exact forced_five l lc m0 r0 m1 r rc l2


/-- Read the word directly from the initial physical state. -/
def recover (x : Nat → C) (i : Nat) : C := x (2*i-1)

omit [DecidableEq C] in
theorem recover_succ (x : Nat → C) (i : Nat) : recover x (i+1) = x (2*i+1) := by
  unfold recover
  rw [show 2*(i+1)-1 = 2*i+1 by omega]

theorem Sweep.copies (h : Sweep k y) (hk : 2 ≤ k) {i : Nat} (hi : i < k) :
    recover (y 0) i = y 0 (2*i+2) := by
  cases i with
  | zero => exact (h.pattern (t:=0) hk).1
  | succ i =>
    rw [recover_succ,show 2*(i+1)+2 = 2*i+4 by omega]
    exact (h.pattern (t:=i) hi).2.1

theorem Sweep.proper (h : Sweep k y) (hk : 2 ≤ k) : Proper (recover (y 0)) k := by
  apply proper_of_triples hk
  intro i hi
  have p := h.pattern hi
  have he : recover (y 0) i = y i (2*i) := (h.copies hk (by omega)).trans p.1.symm
  rw [he,recover_succ _ i,recover_succ _ (i+1),show 2*(i+1)+1 = 2*i+3 by omega]
  exact p.2.2

theorem Sweep.start (h : Sweep k y) (hk : 2 ≤ k) {j : Nat} (hj : j ≤ 2*k) :
    y 0 j = X (recover (y 0)) 0 j := by
  unfold X
  rcases (show ∃ i, j = 2*i ∨ j = 2*i+1 from ⟨j/2, by omega⟩) with ⟨i,h'|h'⟩
  · rw [h',ix_even]
    cases i with
    | zero => rfl
    | succ i =>
      simp
      rw [show 2*(i+1) = 2*i+2 by omega]
      exact (h.copies hk (by omega)).symm
  · rw [h',ix_odd]
    simp [recover_succ]

theorem contact_congr {x z : Nat → C} {j m : Nat}
    (hx : ∀ i, i ≤ 2*k → x i = z i) (hj : j+2 ≤ 2*k) (hm : m ≤ 2*k) :
    F x j m = F z j m := by
  have hw : window x j = window z j := by
    unfold window
    rw [hx j (by omega), hx (j+1) (by omega), hx (j+2) hj]
  unfold F write
  rw [hw,hx m hm]

/-- Converse for the whole trajectory. No word or equality pattern is assumed
at the start. For k ≥ 2, a sweep with just the observed neighboring changes
has the stated word form at all times and every physical site. -/
theorem Sweep.classify (h : Sweep k y) (hk : 2 ≤ k) :
    Proper (recover (y 0)) k ∧
    ∀ t, t ≤ k → ∀ j, j ≤ 2*k → y t j = X (recover (y 0)) t j := by
  refine ⟨h.proper hk, ?_⟩
  intro t ht
  induction t with
  | zero => exact fun _ hj => h.start hk hj
  | succ t ih =>
    intro j hj
    rw [h.move t ht, ← forward]
    exact contact_congr (ih (by omega)) (by omega) hj


/-- Sufficiency for the same sweep specification. -/
theorem encoded_sweep {a : Nat → C} (ha : Proper a k) : Sweep k (X a) where
  move := fun t _ => (forward a t).symm
  active := fun _ _ ht hj => active_iff ha ht hj

omit [DecidableEq C] in
/-- The encoded word is unique on [0,k]. -/
theorem unique_decode {a x : Nat → C} (h : ∀ j, j ≤ 2*k → x j = X a 0 j)
    {i : Nat} (hi : i ≤ k) : recover x i = a i := by
  cases i with
  | zero => exact h 0 (by omega)
  | succ i =>
    rw [recover_succ,h _ (by omega)]
    unfold X
    rw [ix_odd]
    simp

end PathPulse
