module

public import DirectedCurrent

@[expose] public section

/-!
# Exact orientation multiplicity and correlation

The greedy count selects one vertex in each component with no pinned
vertex. With the idle convention it counts active components only.
No choice of list order or component representative enters the final
weight. A component flip is an explicit alternative successful history.
-/
noncomputable section
open Classical
namespace RepairHistory
variable {V : Type} {A : Edges V} {v w : V} {pin : V → Prop}

def addPin (pin : V → Prop) (v : V) (z : V) := pin z ∨ z = v

theorem fixed_at (A : Edges V) (pin : V → Prop) (v : V) :
    Allowed (addPin pin v) A = fun s => Allowed pin A s ∧ s v = false := by
  funext s
  apply propext
  constructor
  · exact fun h => ⟨⟨fun z hz => h.1 z (.inl hz),h.2⟩,h.1 v (.inr rfl)⟩
  · intro h
    refine ⟨?_,h.1.2⟩
    intro z hz
    rcases hz with b|rfl
    · exact h.1.1 z b
    · exact h.2

theorem free_bit (U : Universe V) (h : ¬ Anchored pin A v) :
    marked U pin A = 2 * marked U (addPin pin v) A := by
  have t := split_count U (Allowed pin A) (fun s => s v = false)
  have n : (fun s => Allowed pin A s ∧ ¬ s v = false) =
      (fun s => Allowed pin A s ∧ s v = true) := by
    funext s
    cases hs : s v <;> simp [hs]
  have b : votes U pin A v true = votes U pin A v false :=
    Nat.le_antisymm (unforced_balance U h true) (unforced_balance U h false)
  rw [n] at t
  unfold votes at b
  unfold marked
  rw [fixed_at,t,b,Nat.two_mul]

theorem one_choice (U : Universe V) (h : ∀ v, Anchored pin A v) :
    marked U pin A = 1 := by
  have lo := positive U pin A
  have hi : marked U pin A ≤ [fun _ : V => false].length := by
    apply inj_size _ _ id (U.distinct.filter _) _ (fun _ _ e => e)
    intro s ok
    exact List.mem_singleton.mpr (funext fun v =>
      forced s ((chosen U (Allowed pin A) s).mp ok) (h v))
  exact Nat.le_antisymm hi lo

/-- Skip already pinned components, otherwise count one bit and pin it. -/
def freedoms (A : Edges V) (pin : V → Prop) : List V → Nat
  | [] => 0
  | z::zs => if Anchored pin A z then freedoms A pin zs
      else freedoms A (addPin pin z) zs + 1

theorem multiplicity (U : Universe V) (vs : List V)
    (cover : ∀ z, Anchored pin A z ∨ z ∈ vs) :
    marked U pin A = 2 ^ freedoms A pin vs := by
  induction vs generalizing pin with
  | nil =>
    have h : ∀ z, Anchored pin A z := by simpa using cover
    exact (one_choice U h).trans (Nat.pow_zero _).symm
  | cons z zs ih =>
    rw [freedoms]
    split
    · rename_i hz
      apply ih
      intro u
      rcases cover u with h|h
      · exact .inl h
      · rcases List.mem_cons.mp h with rfl|t
        · exact .inl hz
        · exact .inr t
    · rename_i hz
      rw [free_bit U hz,Nat.pow_succ,Nat.mul_comm]
      congr 1
      apply ih
      intro u
      rcases cover u with ⟨v,p,h⟩|h
      · exact .inl ⟨v,p,.inl h⟩
      · rcases List.mem_cons.mp h with rfl|t
        · exact .inl ⟨_,.stay _,.inr rfl⟩
        · exact .inr t

theorem unmarked_multiplicity (U : Universe V) (pin : V → Prop) (A : Edges V)
    (vs : List V) (all : ∀ z, z ∈ vs) :
    unmarked U pin A = 2 ^ freedoms A (canonical pin A) vs :=
  multiplicity U vs (fun z => .inr (all z))

/-- The two endpoints must both be active for a signed product.
A vacant site has physical value zero. -/
def same (U : Universe V) (A : Edges V) (v w : V) (eq : Bool) :=
  if Idle A v ∨ Idle A w then 0 else
    ways U (fun s => Allowed (Idle A) A s ∧ ((s v == s w) = eq))

def linked (A : Edges V) (v w : V) := if Path A v w then 1 else 0

theorem free_flip {v : V} (active : ¬ Idle A v) :
    Allowed (Idle A) A (component A v) := by
  apply changes
  rintro ⟨w,path,idle⟩
  exact active ((path.idle.2 idle).symm ▸ idle)

theorem equal_unequal (U : Universe V) (h : ¬ Path A v w)
    (a : ¬(Idle A v ∨ Idle A w)) (b : Bool) :
    same U A v w b ≤ same U A v w (!b) := by
  rw [same,same,ite_eq_right a,ite_eq_right a]
  apply transfer U (flips (component A v)) _ (flips_inj _)
  intro s ok
  refine ⟨combine ok.1 (free_flip (fun k => a (.inl k))),?_⟩
  have t := ok.2
  simp only [flips,component,decide_eq_true (Path.stay v),decide_eq_false h]
  rw [← t]
  cases s v <;> cases s w <;> rfl

theorem correlation (U : Universe V) (A : Edges V) (ne : v ≠ w) :
    same U A v w true =
      same U A v w false + unmarked U (fun _ => False) A * linked A v w := by
  by_cases p : Path A v w
  · have a : ¬(Idle A v ∨ Idle A w) :=
      fun h => ne (h.elim p.idle.1 p.idle.2)
    have P (s : State V) (ok : Allowed (Idle A) A s) : (s v == s w) = true :=
      beq_iff_eq.mpr (p.constant_on ok)
    have one : same U A v w true = ways U (Allowed (Idle A) A) := by
      rw [same,ite_eq_right a]
      exact Nat.le_antisymm (monotone U (fun _ t => t.1))
        (monotone U (fun s t => ⟨t,P s t⟩))
    have zero : same U A v w false = 0 := by
      rw [same,ite_eq_right a]
      apply Nat.eq_zero_of_not_pos
      intro pos
      obtain ⟨s,mem⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
      have t := (chosen U (fun x => Allowed (Idle A) A x ∧ (x v == x w) = false) _).mp mem
      exact Bool.false_ne_true (t.2.symm.trans (P s t.1))
    have can : canonical (fun _ => False) A = Idle A := by funext z; simp [canonical]
    simp [one,zero,linked,p,unmarked,can]
  · simp only [linked,ite_eq_right p,Nat.mul_zero,Nat.add_zero]
    by_cases a : Idle A v ∨ Idle A w
    · simp [same,a]
    · exact Nat.le_antisymm (equal_unequal U p a true) (equal_unequal U p a false)

end RepairHistory
