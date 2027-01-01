module

public import Std

@[expose] public section

/-!
# Counting admissible signs on an arbitrary finite graph

A state is a sign at every vertex. Edges in A require equal signs.
Pinned vertices use false, which names the chosen boundary orientation.
A canonical state also uses false at every isolated vertex. This is a
convention for counting an idle history once, with no extra physical bit.
-/
noncomputable section
open Classical
namespace RepairHistory

abbrev Edges (V : Type) := List (V × V)
abbrev State (V : Type) := V → Bool

/-- A finite carrier presented by an exhaustive duplicate-free list. -/
structure Universe (V : Type) where
  states : List (State V)
  distinct : states.Nodup
  all : ∀ s, s ∈ states

variable {V : Type}

def Allowed (pin : V → Prop) (A : Edges V) (s : State V) : Prop :=
  (∀ v, pin v → s v = false) ∧ ∀ e ∈ A, s e.1 = s e.2

def Idle (A : Edges V) (v : V) : Prop := ∀ e ∈ A, v ≠ e.1 ∧ v ≠ e.2

def canonical (pin : V → Prop) (A : Edges V) (v : V) : Prop :=
  pin v ∨ Idle A v

theorem constant (pin : V → Prop) (A : Edges V) : Allowed pin A (fun _ => false) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem extend_iff (pin : V → Prop) (A : Edges V) (e : V × V) (s : State V) :
    Allowed pin (e::A) s ↔ Allowed pin A s ∧ s e.1 = s e.2 := by
  simp [Allowed,and_assoc,and_left_comm,and_comm]

theorem combine {pin : V → Prop} {A : Edges V} {x y : State V}
    (hx : Allowed pin A x) (hy : Allowed pin A y) :
    Allowed pin A (fun v => x v ^^ y v) := by
  constructor
  · intro v h
    dsimp only
    rw [hx.1 v h,hy.1 v h]
    rfl
  · intro e h
    dsimp only
    rw [hx.2 e h,hy.2 e h]

def choices (U : Universe V) (P : State V → Prop) :=
  U.states.filter (fun s => decide (P s))

def ways (U : Universe V) (P : State V → Prop) := (choices U P).length

theorem chosen (U : Universe V) (P : State V → Prop) (s : State V) :
    s ∈ choices U P ↔ P s := by simp [choices,U.all]

/-- Count an injection by deleting its first image from the target. -/
theorem inj_size {α : Type} (xs ys : List α) (f : α → α) (nd : xs.Nodup)
    (into : ∀ x ∈ xs, f x ∈ ys) (inj : ∀ x y, f x = f y → x = y) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,hd⟩ := List.nodup_cons.mp nd
    have mem := into x List.mem_cons_self
    have next : ∀ y ∈ xs, f y ∈ ys.erase (f x) := by
      intro y hy
      have ne : f y ≠ f x := fun eq => fresh ((inj y x eq) ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (into y (List.mem_cons_of_mem x hy))
    have h := ih _ hd next
    rw [List.length_erase_of_mem mem] at h
    have := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

theorem transfer (U : Universe V) {P Q : State V → Prop} (f : State V → State V)
    (into : ∀ s, P s → Q (f s)) (inj : ∀ x y, f x = f y → x = y) :
    ways U P ≤ ways U Q := by
  apply inj_size _ _ f (U.distinct.filter _) _ inj
  intro x hx
  exact (chosen U Q _).mpr (into x ((chosen U P _).mp hx))

theorem monotone (U : Universe V) {P Q : State V → Prop} (h : ∀ s, P s → Q s) :
    ways U P ≤ ways U Q := transfer U id h (fun _ _ e => e)

theorem split_count (U : Universe V) (P D : State V → Prop) :
    ways U P = ways U (fun s => P s ∧ D s) + ways U (fun s => P s ∧ ¬D s) := by
  unfold ways choices
  dsimp only
  generalize U.states = l
  induction l with
  | nil => simp
  | cons s l ih =>
    by_cases h : P s <;> by_cases k : D s <;>
      simp only [List.filter_cons,decide_eq_true_eq,h,k,and_self,and_true,and_false,
        false_and,not_true_eq_false,not_false_eq_true,ite_false,ite_true,List.length_cons] <;>
      omega

def flips (w x : State V) : State V := fun v => x v ^^ w v

theorem flips_inj (w x y : State V) (eq : flips w x = flips w y) : x = y := by
  funext v
  have h := congrFun eq v
  simp [flips] at h
  exact h

theorem xor_switch (a b c d : Bool) (h : c ≠ d) :
    ((a ^^ c) = (b ^^ d)) ↔ a ≠ b := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- If one witness separates the endpoints, exactly half the assignments
survive a new agreement constraint. -/
theorem half (U : Universe V) (pin : V → Prop) (A : Edges V) (e : V × V)
    (w : State V) (ok : Allowed pin A w) (apart : w e.1 ≠ w e.2) :
    ways U (Allowed pin A) = 2 * ways U (Allowed pin (e::A)) := by
  let P := Allowed pin A
  let D : State V → Prop := fun s => s e.1 = s e.2
  have step (s : State V) : D (flips w s) ↔ ¬ D s := xor_switch (s e.1) (s e.2) _ _ apart
  have split := split_count U P D
  have eq : ways U (fun s => P s ∧ D s) = ways U (fun s => P s ∧ ¬D s) := by
    apply Nat.le_antisymm
    · apply transfer U (flips w) _ (flips_inj w)
      exact fun s h => ⟨combine h.1 ok,fun g => (step s).mp g h.2⟩
    · apply transfer U (flips w) _ (flips_inj w)
      exact fun s h => ⟨combine h.1 ok,(step s).mpr h.2⟩
  have ee : Allowed pin (e::A) = (fun s => P s ∧ D s) :=
    funext fun s => propext (extend_iff pin A e s)
  rw [ee, Nat.two_mul,eq]
  rw [eq] at split
  exact split


theorem equal_step (U : Universe V) (pin : V → Prop) (A : Edges V) (e : V × V)
    (h : ∀ s, Allowed pin A s → s e.1 = s e.2) :
    ways U (Allowed pin (e::A)) = ways U (Allowed pin A) := by
  have ha : Allowed pin (e::A) = Allowed pin A := by
    funext s
    exact propext ((extend_iff pin A e s).trans
      ⟨And.left,fun ok => ⟨ok,h s ok⟩⟩)
  rw [ha]

theorem at_least_half (U : Universe V) (pin : V → Prop) (A : Edges V) (e : V × V) :
    ways U (Allowed pin A) ≤ 2 * ways U (Allowed pin (e::A)) := by
  by_cases h : ∀ s, Allowed pin A s → s e.1 = s e.2
  · rw [equal_step U pin A e h]; omega
  · obtain ⟨s,t⟩ := Classical.not_forall.mp h
    obtain ⟨ok,ne⟩ := Classical.not_imp.mp t
    exact Nat.le_of_eq (half U pin A e s ok ne)

def marked (U : Universe V) (pin : V → Prop) (A : Edges V) :=
  ways U (Allowed pin A)

def unmarked (U : Universe V) (pin : V → Prop) (A : Edges V) :=
  ways U (Allowed (canonical pin A) A)

theorem positive (U : Universe V) (pin : V → Prop) (A : Edges V) :
    0 < marked U pin A := by
  unfold marked ways choices
  exact List.length_filter_pos_iff.mpr
    ⟨_, U.all _,decide_eq_true (constant pin A)⟩

theorem relax (U : Universe V) (pin : V → Prop) (A : Edges V) (e : V × V) :
    ways U (Allowed (canonical pin A) (e::A)) ≤ unmarked U pin (e::A) := by
  apply monotone
  intro s hs
  refine ⟨fun v hv => hs.1 v ?_,hs.2⟩
  rcases hv with h|h
  · exact Or.inl h
  · exact Or.inr fun f hf => h f (List.mem_cons_of_mem _ hf)

/-- Local comparison. The smaller marked graph may lose half its
orientations to a new bond. If it loses none, then the endpoints are
already locked together in every larger graph. -/
theorem edge_inequality (U : Universe V) (pin : V → Prop)
    {A B : Edges V} (sub : A ⊆ B) (e : V × V) :
    marked U pin (e::A) * unmarked U pin B ≤
    marked U pin A * unmarked U pin (e::B) := by
  by_cases h : ∀ s, Allowed pin A s → s e.1 = s e.2
  · have hb : ∀ s, Allowed (canonical pin B) B s → s e.1 = s e.2 :=
      fun s ok => h s ⟨fun v hv => ok.1 _ (.inl hv),fun f hf => ok.2 _ (sub hf)⟩
    have hr := relax U pin B e
    rw [equal_step U _ B e hb] at hr
    have same : marked U pin (e::A) = marked U pin A := equal_step U pin A e h
    rw [same]
    exact Nat.mul_le_mul_left _ hr
  · obtain ⟨s,t⟩ := Classical.not_forall.mp h
    obtain ⟨ok,ne⟩ := Classical.not_imp.mp t
    have eq : marked U pin A = 2 * marked U pin (e::A) := half U pin A e s ok ne
    have bound : unmarked U pin B ≤ 2 * unmarked U pin (e::B) :=
      Nat.le_trans (at_least_half U (canonical pin B) B e)
        (Nat.mul_le_mul_left _ (relax U pin B e))
    rw [eq, Nat.mul_comm 2, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ bound

theorem strip (U : Universe V) (pin : V → Prop)
    {A B : Edges V} (sub : A ⊆ B) (xs : Edges V) :
    marked U pin (xs++A) * unmarked U pin B ≤
    marked U pin A * unmarked U pin (xs++B) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons e xs ih =>
    have subs : xs++A ⊆ xs++B := by
      intro z hz
      exact List.mem_append.mpr ((List.mem_append.mp hz).imp_right (fun h => sub h))
    have q := edge_inequality U pin subs e
    apply Nat.le_of_mul_le_mul_left _ (positive U pin (xs++A))
    calc
      _ = (marked U pin (e::(xs++A)) * unmarked U pin B) * marked U pin (xs++A) :=
        Nat.mul_comm _ _
      _ = (marked U pin (e::(xs++A)) * marked U pin (xs++A)) * unmarked U pin B :=
        by ac_rfl
      _ ≤ _ := by
        have j := Nat.mul_le_mul_left (marked U pin (e::(xs++A))) ih
        have k := Nat.mul_le_mul_left (marked U pin A) q
        simp only [List.cons_append,Nat.mul_assoc] at *
        rw [Nat.mul_left_comm (marked U pin (e::(xs++A))) (marked U pin A)] at j
        rw [Nat.mul_left_comm (marked U pin (xs++A)) (marked U pin A)]
        exact Nat.le_trans j k

end RepairHistory
