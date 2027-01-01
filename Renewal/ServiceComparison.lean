module

public import HistoryCount
public import FourFunctions

@[expose] public section

/-!
# Removing the private jobs increases every increasing event

This is the finite free or fixed-boundary comparison in Theorem 5
of Which Way Does a Repair Point? The proof uses a direct four-functions
argument. It does not assume a correlation inequality or an infinite limit.
The edge activity is on/off with arbitrary integer weights. With off > 0
their ratio can realize any nonnegative rational fugacity.
-/
noncomputable section
open Classical HistoryLattice
namespace RepairHistory
variable {V : Type}

theorem allowed_perm (pin : V → Prop) {A B : Edges V} (p : A.Perm B) :
    Allowed pin A = Allowed pin B := by
  funext s
  exact propext ⟨fun h => ⟨h.1, fun e he => h.2 e (p.symm.subset he)⟩,
    fun h => ⟨h.1,fun e he => h.2 e (p.subset he)⟩⟩

theorem marked_perm (U : Universe V) (pin : V → Prop) {A B : Edges V} (p : A.Perm B) :
    marked U pin A = marked U pin B := by rw [marked,marked,allowed_perm pin p]

theorem unmarked_perm (U : Universe V) (pin : V → Prop) {A B : Edges V} (p : A.Perm B) :
    unmarked U pin A = unmarked U pin B := by
  have hc : canonical pin A = canonical pin B := by
    funext v
    apply propext
    exact ⟨fun h => h.imp_right fun g e he => g e (p.symm.subset he),
           fun h => h.imp_right fun g e he => g e (p.subset he)⟩
  rw [unmarked,unmarked,hc,allowed_perm _ p]

theorem weights (U : Universe V) (pin : V → Prop)
    {a b c d : Edges V} (p : Face a b c d) :
    marked U pin a * unmarked U pin b ≤ marked U pin c * unmarked U pin d := by
  obtain ⟨x,y,u,v,w⟩ := p
  rw [marked_perm U pin u,unmarked_perm U pin v,unmarked_perm U pin w,List.append_assoc]
  exact strip U pin (fun _ h => List.mem_append_right y h) x

/-- An observable can count paths, identify a spanning event, or test
whether a given vertex has acquired a route to the pinned boundary. -/
def Increasing (f : Edges V → Nat) := ∀ {a b}, a ⊆ b → f a ≤ f b

theorem comparison (U : Universe V) (pin : V → Prop) (off on : Nat)
    (E : Edges V) (f : Edges V → Nat) (inc : Increasing f) :
    partition off on E (fun a => marked U pin a * f a) *
      partition off on E (unmarked U pin) ≤
    partition off on E (marked U pin) *
      partition off on E (fun a => unmarked U pin a * f a) := by
  apply four
  intro a b c d h
  have sub : a ⊆ d := by
    obtain ⟨x,y,u,_,w⟩ := h
    intro e he
    apply w.symm.subset
    rw [List.append_assoc]
    exact List.mem_append.mpr ((List.mem_append.mp (u.subset he)).imp_right
      (fun h => List.mem_append_right _ h))
  rw [← Nat.mul_assoc (marked U pin c), Nat.mul_assoc (marked U pin a),
    Nat.mul_comm (f a), ← Nat.mul_assoc]
  exact Nat.mul_le_mul (weights U pin h) (inc sub)

theorem partition_sub {f g : Edges V → Nat} (off on : Nat) (E : Edges V)
    (h : ∀ A, f A ≤ g A) : partition off on E f ≤ partition off on E g := by
  induction E generalizing f g with
  | nil => exact h []
  | cons e es ih =>
    rw [partition,partition]
    apply ih
    intro l
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h l)) (Nat.mul_le_mul_left _ (h (e::l)))

theorem partition_pos {f : Edges V → Nat} {off : Nat} (ho : 0 < off)
    (on : Nat) (E : Edges V) (h : 0 < f []) : 0 < partition off on E f := by
  induction E generalizing f with
  | nil => exact h
  | cons e es ih =>
    rw [partition]
    exact ih (Nat.lt_of_lt_of_le (Nat.mul_pos ho h) (Nat.le_add_right _ _))

theorem normalizations (U : Universe V) (pin : V → Prop) {off : Nat}
    (ho : 0 < off) (on : Nat) (E : Edges V) :
    0 < partition off on E (unmarked U pin) ∧
    partition off on E (unmarked U pin) ≤ partition off on E (marked U pin) := by
  refine ⟨partition_pos ho on E (positive U (canonical pin []) []),?_⟩
  apply partition_sub
  intro A
  apply monotone
  exact fun _ h => ⟨fun v p => h.1 v (.inl p),h.2⟩

/-- A finite route to a pin. The endpoints can coincide. -/
inductive Path (A : Edges V) : V → V → Prop
  | stay (v : V) : Path A v v
  | step {v w : V} : (v,w) ∈ A → Path A v w
  | back {v w : V} : Path A v w → Path A w v
  | next {v w t : V} : Path A v w → Path A w t → Path A v t

theorem Path.grow {A B : Edges V} (sub : A ⊆ B) {v w : V} (h : Path A v w) :
    Path B v w := by
  induction h with
  | stay => exact .stay _
  | step e => exact .step (sub e)
  | back _ ih => exact .back ih
  | next _ _ h k => exact .next h k

def Anchored (pin : V → Prop) (A : Edges V) (v : V) :=
  ∃ w, Path A v w ∧ pin w

def coupled (pin : V → Prop) (e : V × V) (A : Edges V) : Nat :=
  if e ∈ A ∧ Anchored pin A e.1 then 1 else 0

theorem coupled_increasing (pin : V → Prop) (e : V × V) :
    Increasing (coupled pin e) := by
  intro A B sub
  unfold coupled
  split
  · rename_i h
    obtain ⟨ha,w,p,ok⟩ := h
    rw [ite_eq_left ⟨sub ha,w,p.grow sub,ok⟩]
    exact Nat.le_refl _
  · exact Nat.zero_le _

end RepairHistory
