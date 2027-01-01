module

public import ServiceComparison

@[expose] public section

/-!
# A finite current bound from actual sign counts

At fixed active bonds the signed counts cancel unless the observing
edge has a path to a pinned site. This remains true when idle sites
carry no labels. No infinite square-lattice formula is used.
-/

noncomputable section
open Classical HistoryLattice
namespace RepairHistory

variable {V : Type} {A : Edges V} {v w : V} {pin : V → Prop}

theorem Path.constant_on {s : State V} (h : Path A v w) (ok : Allowed pin A s) :
    s v = s w := by
  induction h with
  | stay => rfl
  | step g => exact ok.2 _ g
  | back _ ih => exact ih.symm
  | next _ _ a b => exact a.trans b

theorem Path.idle (h : Path A v w) :
    (Idle A v → v = w) ∧ (Idle A w → v = w) := by
  induction h with
  | stay => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | step g =>
    exact ⟨fun k => False.elim ((k _ g).1 rfl),fun k => False.elim ((k _ g).2 rfl)⟩
  | back _ ih => exact ⟨fun a => (ih.2 a).symm, fun a => (ih.1 a).symm⟩
  | next _ _ a b =>
    constructor
    · intro k
      have e := a.1 k
      exact e.trans (b.1 (e ▸ k))
    · intro k
      have e := b.2 k
      exact (a.2 (e.symm ▸ k)).trans e

theorem forced (s : State V) (ok : Allowed pin A s) (hw : Anchored pin A v) :
    s v = false := by
  obtain ⟨x,path,h⟩ := hw
  exact (path.constant_on ok).trans (ok.1 x h)

def component (A : Edges V) (v : V) (w : V) := decide (Path A v w)

theorem changes (unbound : ¬ Anchored pin A v) : Allowed pin A (component A v) := by
  constructor
  · intro x h
    exact decide_eq_false fun g => unbound ⟨x,g,h⟩
  · intro e he
    have p : Path A e.1 e.2 := .step he
    have eq : Path A v e.1 ↔ Path A v e.2 :=
      ⟨fun g => g.next p,fun g => g.next p.back⟩
    simp only [component,eq]

theorem active_anchor (e : V × V) (h : e ∈ A) :
    Anchored (canonical pin A) A e.1 ↔ Anchored pin A e.1 := by
  constructor
  · rintro ⟨u,p,hp|hz⟩
    · exact ⟨u,p,hp⟩
    · have same := p.idle.2 hz
      exact False.elim ((hz e h).1 same.symm)
  · rintro ⟨u,p,hp⟩
    exact ⟨u,p,.inl hp⟩

def votes (U : Universe V) (pin : V → Prop) (A : Edges V) (v : V) (b : Bool) :=
  ways U (fun s => Allowed pin A s ∧ s v = b)

theorem unforced_balance (U : Universe V) (h : ¬ Anchored pin A v) (b : Bool) :
    votes U pin A v b ≤ votes U pin A v (!b) := by
  apply transfer U (flips (component A v)) _ (flips_inj _)
  intro s ok
  exact ⟨combine ok.1 (changes h),by simp [flips,component,Path.stay,ok.2]⟩

theorem forced_count (U : Universe V) (h : Anchored pin A v) :
    votes U pin A v false = ways U (Allowed pin A) ∧ votes U pin A v true = 0 := by
  constructor
  · apply Nat.le_antisymm
    · exact monotone U (fun _ a => a.1)
    · exact monotone U (fun s a => ⟨a,forced s a h⟩)
  · apply Nat.eq_zero_of_not_pos
    intro g
    obtain ⟨s,_,e⟩ := List.length_filter_pos_iff.mp g
    have q := @of_decide_eq_true (Allowed pin A s ∧ s v = true) (Classical.propDecidable _) e
    exact Bool.false_ne_true ((forced s q.1 h).symm.trans q.2)

theorem imbalance (U : Universe V) (pin : V → Prop) (A : Edges V) (v : V) :
    votes U pin A v false = votes U pin A v true +
      ways U (Allowed pin A) * (if Anchored pin A v then 1 else 0) := by
  by_cases h : Anchored pin A v
  · obtain ⟨a,b⟩ := forced_count U h
    simp [h,a,b]
  · rw [ite_eq_right h,Nat.mul_zero,Nat.add_zero]
    exact Nat.le_antisymm (unforced_balance U h false) (unforced_balance U h true)

def flow (U : Universe V) (ban : Edges V → V → Prop) (e : V × V) (A : Edges V) :=
  if e ∈ A then votes U (ban A) A e.1 false - votes U (ban A) A e.1 true else 0

theorem marked_flow (U : Universe V) (pin : V → Prop) (e : V × V) :
    flow U (fun _ => pin) e = fun A => marked U pin A * coupled pin e A := by
  funext A
  by_cases h : e ∈ A <;> simp [flow,coupled,h,imbalance,marked,Nat.add_sub_cancel_left]

theorem unmarked_flow (U : Universe V) (pin : V → Prop) (e : V × V) :
    flow U (canonical pin) e = fun A => unmarked U pin A * coupled pin e A := by
  funext A
  by_cases h : e ∈ A
  · simp [flow,coupled,h,imbalance,unmarked,active_anchor e h,Nat.add_sub_cancel_left]
  · simp [flow,coupled,h]

theorem current_comparison (U : Universe V) (pin : V → Prop) (off on : Nat)
    (E : Edges V) (e : V × V) :
    partition off on E (flow U (fun _ => pin) e) * partition off on E (unmarked U pin) ≤
    partition off on E (marked U pin) * partition off on E (flow U (canonical pin) e) := by
  rw [marked_flow,unmarked_flow]
  exact comparison U pin off on E _ (coupled_increasing pin e)

end RepairHistory
