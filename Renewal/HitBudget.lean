module

public import TimedRenewal
public import GrowingPath

@[expose] public section

/-!
# How many ready states can survive unpredictable hits?

A finite, perfectly distinguishable special case of the renewal question.
Before each contact the surviving apparatus lies in a ready set. A hit
moves every such state outside that set. A missed hit leaves it intact.
A reversible recovery acts on the surviving apparatus alone. The departing
trigger is unavailable. Include all locally accessible side information in
the apparatus. Both the hit and the recovery may vary with time.

For the same number of contacts, two distinct supported pairs of initial
state and hit word cannot end in the same state. This gives a support
bound even for correlated words. With full binary support it charges
one bit per exposure. A finite reversible queue realizes equality.
This counting result requires exact branch separation. A general quantum
state with partially overlapping branches needs the entropy argument.
-/
namespace HitBudget
variable {α : Type}

structure Device (α : Type) where
  ready : Nat → α → Prop
  hit : Nat → α → α
  recover : Nat → α → α
  inverse : ∀ j x, hit j (hit j x) = x
  damage : ∀ j x, ready j x → ¬ready j (hit j x)
  reversible : ∀ j x y, recover j x = recover j y → x = y

namespace Device
variable (D : Device α)

def step (j : Nat) (x : α) (b : Bool) :=
  D.recover j (if b then D.hit j x else x)

def run : Nat → α → List Bool → α
  | _, x, [] => x
  | j, x, b::bs => run (j+1) (D.step j x b) bs

/-- Readiness is required just before each exposure. No extra terminal
readiness is needed for the lower bound. -/
def viable : Nat → α → List Bool → Prop
  | _, _, [] => True
  | j, x, b::bs => D.ready j x ∧ viable (j+1) (D.step j x b) bs

theorem single {j : Nat} {x y : α} {b c : Bool} (rx : D.ready j x) (ry : D.ready j y)
    (same : D.step j x b = D.step j y c) : x = y ∧ b = c := by
  have e := D.reversible _ _ _ same
  cases b <;> cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true] at e
  · exact ⟨e,rfl⟩
  · exact False.elim (D.damage j y ry (e ▸ rx))
  · exact False.elim (D.damage j x rx (e.symm ▸ ry))
  · have k := congrArg (D.hit j) e
    rw [D.inverse,D.inverse] at k
    exact ⟨k,rfl⟩

theorem history {j : Nat} {x y : α} {bs cs : List Bool}
    (len : bs.length = cs.length) (a : D.viable j x bs) (b : D.viable j y cs)
    (same : D.run j x bs = D.run j y cs) : x = y ∧ bs = cs := by
  induction bs generalizing cs j x y with
  | nil =>
    have eq : cs = [] := List.eq_nil_of_length_eq_zero len.symm
    subst cs
    exact ⟨same,rfl⟩
  | cons i bs ih =>
    cases cs with
    | nil => simp at len
    | cons k cs =>
      rw [viable] at a b
      rw [run,run] at same
      obtain ⟨before,tail⟩ := ih (by simpa using len) a.2 b.2 same
      obtain ⟨initial,head⟩ := D.single a.1 b.1 before
      exact ⟨initial,by rw [head,tail]⟩

/-- Count distinct supported pairs. No independence or common probability
is required. A prediction held in the initial state can reduce the support. -/
theorem support_bound [DecidableEq α] (n : Nat) (inputs : List (α × List Bool))
    (states : List α) (unique : inputs.Nodup)
    (works : ∀ a ∈ inputs, a.2.length = n ∧ D.viable 0 a.1 a.2)
    (fits : ∀ a ∈ inputs, D.run 0 a.1 a.2 ∈ states) :
    inputs.length ≤ states.length := by
  let finish := fun a : α × List Bool => D.run 0 a.1 a.2
  have nd : (inputs.map finish).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ unique
    intro a b ha hb ne e
    obtain ⟨l₁,r₁⟩ := works a ha
    obtain ⟨l₂,r₂⟩ := works b hb
    have eq := D.history (l₁.trans l₂.symm) r₁ r₂ e
    exact ne (Prod.ext eq.1 eq.2)
  have count := GrowingPath.count_subset _ states nd (by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact fits a ha)
  rwa [List.length_map] at count

end Device

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => ((words n).map (false :: ·)) ++ ((words n).map (true :: ·))

theorem words_count (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words,ih,Nat.pow_succ,Nat.mul_two]

theorem words_exact (n : Nat) (bs : List Bool) :
    bs ∈ words n ↔ bs.length = n := by
  induction n generalizing bs with
  | zero => simp [words]
  | succ n ih =>
    cases bs with
    | nil => simp [words]
    | cons b bs => cases b <;> simp [words,ih]

theorem words_distinct (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have ok (b : Bool) : ((words n).map (b :: ·)).Nodup :=
      List.Pairwise.map _ (fun i j h e => h (List.cons.inj e).2) ih
    apply List.pairwise_append.mpr
    refine ⟨ok _,ok _,?_⟩
    intro i hi j hj eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
    exact Bool.false_ne_true (List.cons.inj eq).1

def casesAt (n : Nat) (initial : List α) :=
  initial.flatMap fun x => (words n).map (Prod.mk x)

theorem cases_count (n : Nat) (initial : List α) :
    (casesAt n initial).length = initial.length * 2^n := by
  induction initial with
  | nil => simp [casesAt]
  | cons x xs ih =>
    unfold casesAt at *
    rw [List.flatMap_cons,List.length_append,List.length_map,words_count,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem cases_distinct (n : Nat) (initial : List α) (nd : initial.Nodup) :
    (casesAt n initial).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    exact List.Pairwise.map _ (fun i j h e => h (Prod.mk.inj e).2) (words_distinct n)
  · apply nd.imp
    intro a b ne i hi j hj eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
    exact ne (Prod.mk.inj eq).1

/-- Every trigger word is possible from every initial state. Restoring
service with the same number of possible working configurations requires
a factor 2^n elsewhere in the apparatus. -/
theorem fresh_capacity [DecidableEq α] (D : Device α) (n : Nat)
    (initial states : List α) (nd : initial.Nodup)
    (works : ∀ x ∈ initial, ∀ bs : List Bool, bs.length = n → D.viable 0 x bs)
    (fits : ∀ x ∈ initial, ∀ bs : List Bool, bs.length = n → D.run 0 x bs ∈ states) :
    initial.length * 2^n ≤ states.length := by
  rw [← cases_count]
  apply D.support_bound n _ _ (cases_distinct n initial nd)
  · intro a ha
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp ha
    obtain ⟨bs,hb,rfl⟩ := List.mem_map.mp h
    have k := (words_exact _ _).mp hb
    exact ⟨k,works _ hx _ k⟩
  · intro a ha
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp ha
    obtain ⟨bs,hb,rfl⟩ := List.mem_map.mp h
    exact fits x hx bs ((words_exact _ _).mp hb)

/-- Project the endpoint onto a restored device and an outside record.
If the restored device has no more possible states than at the start,
the record alone must have at least one state per possible word. A
projection may discard information only if it is still injective on
the set of viable endpoints. -/
theorem record_capacity {β γ : Type} [DecidableEq α] (D : Device α) (n : Nat)
    (initial : List α) (core : List β) (record : List γ) (joinState : β → γ → α)
    (nd : initial.Nodup) (nonempty : 0 < initial.length) (restored : core.length ≤ initial.length)
    (works : ∀ x ∈ initial, ∀ bs : List Bool, bs.length = n → D.viable 0 x bs)
    (fits : ∀ x ∈ initial, ∀ bs : List Bool, bs.length = n →
      ∃ b ∈ core, ∃ t ∈ record, joinState b t = D.run 0 x bs) :
    2^n ≤ record.length := by
  let states := fun cs : List β => cs.flatMap (fun b => record.map (joinState b))
  have count (cs : List β) : (states cs).length = cs.length * record.length := by
    induction cs with
    | nil => simp [states]
    | cons b cs ih =>
      unfold states at *
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
        Nat.succ_mul,Nat.add_comm]
  have bound := fresh_capacity D n initial (states core) nd works (by
    intro x hx bs len
    obtain ⟨b,hb,t,ht,eq⟩ := fits x hx bs len
    exact List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨t,ht,eq⟩⟩)
  rw [count] at bound
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_trans bound (Nat.mul_le_mul_right _ restored)) nonempty

/-! ## Exact attainment

A flag is ready when clear. At each recovery, take the bit from the
front of a finite queue and append the current flag to its back. A
blank bit buys one exposure. No index or trigger enters recovery. -/
namespace Queue
abbrev State := Bool × List Bool

def turn : State → State
  | (u,[]) => (u,[])
  | (u,b::bs) => (b,bs ++ [u])

def undo (x : State) : State :=
  match x.2.reverse with
  | [] => x
  | u::bs => (u,x.1::bs.reverse)

theorem undo_turn (x : State) : undo (turn x) = x := by
  rcases x with ⟨u,_|⟨b,bs⟩⟩
  · rfl
  · simp [turn,undo]

theorem turn_undo (x : State) : turn (undo x) = x := by
  rcases x with ⟨u,bs⟩
  have eq := List.reverse_reverse bs
  unfold undo
  simp only
  cases h : bs.reverse with
  | nil =>
    rw [h] at eq
    have z : bs = [] := eq.symm
    simp [z,turn]
  | cons b tail =>
    rw [h,List.reverse_cons] at eq
    exact congrArg (Prod.mk u) eq

def device : Device State where
  ready _ x := x.1 = false
  hit _ x := (!x.1,x.2)
  recover _ := turn
  inverse _ x := by simp
  damage _ x h := by simp [h]
  reversible _ x y h := by
    have e := congrArg undo h
    rwa [undo_turn,undo_turn] at e

theorem step_clear (j : Nat) (b : Bool) (bs : List Bool) :
    device.step j (false,false::bs) b = (false,bs ++ [b]) := by
  cases b <;> rfl

/-- Existing queue contents survive as a prefix. Every new exposure
is paid for by a fresh position at the front of the queue. -/
theorem queue_run (bs : List Bool) (j : Nat) (kept : List Bool) :
    let start : State := (false,List.replicate bs.length false ++ kept)
    device.viable j start bs ∧ device.run j start bs = (false,kept ++ bs) := by
  induction bs generalizing j kept with
  | nil => simp [Device.viable,Device.run]
  | cons b bs ih =>
    simp only [List.length_cons,List.replicate_succ,List.cons_append,
      Device.viable,Device.run,step_clear,List.append_assoc]
    have h := ih (j+1) (kept ++ [b])
    refine ⟨⟨rfl,h.1⟩,?_⟩
    simpa only [List.append_assoc,List.singleton_append] using h.2

def blanks (n : Nat) : State := (false,List.replicate n false)

theorem full_recovery (n : Nat) (bs : List Bool) (len : bs.length = n) :
    device.viable 0 (blanks n) bs ∧ device.run 0 (blanks n) bs = (false,bs) ∧
      device.ready n (device.run 0 (blanks n) bs) := by
  have h := queue_run bs 0 []
  simp only [len,List.append_nil,List.nil_append] at h
  refine ⟨h.1,h.2,?_⟩
  rw [show device.run 0 (blanks n) bs = (false,bs) from h.2]
  rfl

theorem exact_capacity (n : Nat) :
    ∃ states : List State, states.Nodup ∧ states.length = 2^n ∧
      ∀ x, x ∈ states ↔ ∃ bs : List Bool, bs.length = n ∧ device.run 0 (blanks n) bs = x := by
  refine ⟨(words n).map (Prod.mk false),?_,?_,?_⟩
  · exact List.Pairwise.map _ (fun i j h e => h (Prod.mk.inj e).2) (words_distinct n)
  · rw [List.length_map,words_count]
  · intro x
    constructor
    · intro hx
      obtain ⟨bs,h,rfl⟩ := List.mem_map.mp hx
      have l := (words_exact n bs).mp h
      exact ⟨bs,l,(full_recovery n bs l).2.1⟩
    · rintro ⟨bs,l,rfl⟩
      rw [(full_recovery n bs l).2.1]
      exact List.mem_map.mpr ⟨bs,(words_exact n bs).mpr l,rfl⟩

end Queue

/-! ## Correlated triggers and a fixed hidden label

A separate numerical result for the entropy formulation. All values
share a common integer scale. Conditional identities and the local
exposure inequality are physical inputs, including the data processing
bound on prediction. The label credit is spent once for the whole run.
-/
open ArmRenewal

theorem conditional_budget (n : Nat)
    (joint conditional label cost info prefixH : Nat → Int)
    (bit reserve bathHeat : Int)
    (decomp : ∀ j, j ≤ n → joint j = conditional j + label j)
    (exposure : ∀ j, j < n → cost j - info j ≤ conditional (j+1) - conditional j)
    (predict : ∀ j, j < n → info j ≤ bit - (prefixH (j+1) - prefixH j))
    (thermal : joint n - joint 0 ≤ reserve + bathHeat) :
    total cost n + (prefixH n - prefixH 0) + label n ≤
      n*bit + label 0 + reserve + bathHeat := by
  have exp := balance n conditional cost info exposure
  have pred := source_credit n info prefixH bit predict
  have start := decomp 0 (Nat.zero_le _)
  have finish := decomp n (Nat.le_refl _)
  omega

end HitBudget
