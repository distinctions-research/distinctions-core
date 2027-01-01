module

public import Chronology

@[expose] public section

/-!
# The greatest reversible license accessible from two local scans

The Order of Two Repairs, DCCCLXXXIX. The central trade is live.
The extra service targets are outside the inspection windows and stay
live when used. Each changes its own shared bit. The remaining occupied
records can undergo any operation reversed by the opposite traversal.
A policy sees only its view and must be correct for every completion
of the missing trits. True selects the side of the old record change.
-/
namespace License
open Chronology

inductive Scan where
  | empty
  | near (n : T)
  | both (n f : T)

def extendsScan (a : Scan) (i j : T) : Prop := match a with
  | .empty => True
  | .near n => i = n
  | .both n f => i = n ∧ j = f

def orderOf (z : T × T) : Option Bool :=
  if z = (1,2) then some true else if z = (2,1) then some false else none

def test (h : T) (e : Bool) : Scan → Option Bool
  | .both n f => orderOf (history h e n f)
  | _ => none

/-- With either scan incomplete one can still complete its farther
trit so that the first decision would direct no work. -/
theorem no_work (h : T) (e : Bool) (n : T) :
    orderOf (history h e n (signed e (0 - (h + signed e n)))) = none := by
  revert n e h
  decide

theorem certain (h : T) (e : Bool) (a : Scan) (side : Bool) :
    test h e a = some side ↔
      ∀ n f, extendsScan a n f → orderOf (history h e n f) = some side := by
  cases a with
  | empty =>
    refine ⟨fun k => by contradiction,fun k => ?_⟩
    have := k 0 _ (show extendsScan .empty 0 (signed e (0-(h + signed e 0))) from trivial)
    rw [no_work] at this
    contradiction
  | near n =>
    refine ⟨fun k => by contradiction,fun k => ?_⟩
    have := k n (signed e (0-(h + signed e n))) rfl
    rw [no_work] at this
    contradiction
  | both n f =>
    constructor
    · rintro k i j ⟨rfl,rfl⟩; exact k
    · exact fun k => k n f ⟨rfl,rfl⟩

structure View where
  h : T
  p : T
  e : Bool
  incoming : Scan
  opposite : Scan
  live : Bool → Bool

def invert (v : View) : View :=
  ⟨advance v.e v.p v.h,v.p,!v.e,v.opposite,v.incoming,v.live⟩

theorem twice (v : View) : invert (invert v) = v := by
  simp only [invert,Bool.not_not,(Chronology.reverse _ _ _).1]

abbrev Policy := View → Option Bool

def request (v : View) : Option Bool := test v.h v.e v.incoming

def duty (R : Policy) : Prop :=
  ∀ v side, R v = some side →
    v.live side = true ∧ ∀ n f, extendsScan v.incoming n f →
      orderOf (history v.h v.e n f) = some side

def grant (v : View) : Option Bool := match request v with
  | none => none
  | some d => if v.live d && (request (invert v) == some d) then some d else none

theorem grant_iff (v : View) (side : Bool) :
    grant v = some side ↔
      request v = some side ∧ request (invert v) = some side ∧ v.live side = true := by
  unfold grant
  cases a : request v with
  | none => simp
  | some d =>
    by_cases h : d = side
    · subst d; simp [and_comm]
    · simp [h]

theorem grant_duty : duty grant := by
  intro v side e
  obtain ⟨a,_,k⟩ := (grant_iff v side).mp e
  exact ⟨k,(certain _ _ _ _).mp a⟩

def agrees (R : Policy) := ∀ v d, R v = some d → R (invert v) = some d

theorem grant_agrees : agrees grant := by
  intro v d e
  obtain ⟨a,b,k⟩ := (grant_iff v d).mp e
  exact (grant_iff _ _).mpr ⟨b,by rw [twice]; exact a,k⟩

abbrev Bits := Bool × Bool

def toggle (d : Bool) (x : Bits) : Bits :=
  if d then (!x.1,x.2) else (x.1,!x.2)

theorem undo (d : Bool) (x : Bits) : toggle d (toggle d x) = x := by
  rcases x with ⟨l,r⟩
  revert r l d
  decide

theorem different (d : Bool) (x : Bits) : toggle d x ≠ x := by
  rcases x with ⟨l,r⟩
  revert r l d
  decide

theorem same_target (d e : Bool) (x : Bits) : toggle e (toggle d x) = x → d = e := by
  rcases x with ⟨l,r⟩
  revert r l e d
  decide

variable {A : Type}
abbrev State (A : Type) := View × Bits × A
abbrev Other (A : Type) := View → Bool → A → A

def inverse (g : Other A) : Prop := ∀ v d a, g (invert v) d (g v d a) = a

def applyOffer (R : Policy) (g : Other A) (w : State A) : State A :=
  match R w.1 with
  | none => w
  | some d => (invert w.1,toggle d w.2.1,g w.1 d w.2.2)

def Reverses (R : Policy) (g : Other A) : Prop :=
  ∀ w, applyOffer R g (applyOffer R g w) = w

theorem forced_target (R : Policy) (g : Other A) (a : A) (h : Reverses R g) : agrees R := by
  intro v d hd
  let x : Bits := (false,false)
  have eq := congrArg (fun w : State A => w.2.1) (h (v,x,a))
  cases k : R (invert v) with
  | none =>
    simp only [applyOffer,hd,k] at eq
    exact False.elim (different d x eq)
  | some e =>
    simp only [applyOffer,hd,k] at eq
    rw [same_target d e x eq]

theorem reversible (R : Policy) (g : Other A) (ig : inverse g) (h : agrees R) :
    Reverses R g := by
  rintro ⟨v,x,a⟩
  cases k : R v with
  | none => simp only [applyOffer,k]
  | some d => simp only [applyOffer,k,h v d k,twice,undo,ig _ _ _]

theorem maximal (g : Other A) (a : A) (ig : inverse g) :
    duty grant ∧ Reverses grant g ∧
      ∀ R : Policy, duty R → Reverses R g → ∀ v d, R v = some d → grant v = some d := by
  refine ⟨grant_duty,reversible _ _ ig grant_agrees,?_⟩
  intro R dutyR rev v d h
  have k := forced_target R g a rev v d h
  exact (grant_iff _ _).mpr ⟨(certain _ _ _ _).mpr (dutyR _ _ h).2,
    (certain _ _ _ _).mpr (dutyR _ _ k).2,(dutyR _ _ h).1⟩

/-! ## Counting the authorized completions -/

abbrev Flank := T × T
def desired (side : Bool) : Flank := if side then (1,2) else (2,1)

theorem order_iff (z : Flank) (side : Bool) :
    orderOf z = some side ↔ z = desired side := by
  rcases z with ⟨i,j⟩
  revert side j i
  decide

def full (h p : T) (e : Bool) (live : Bool → Bool) (x y : Flank) : View :=
  ⟨h,p,e,.both x.1 x.2,.both y.1 y.2,live⟩

def needed (h p : T) (e side : Bool) : Flank × Flank :=
  (recover h e (desired side),recover (advance e p h) (!e) (desired side))

theorem unique_view (h : T) (e side : Bool) (x : Flank) :
    orderOf (history h e x.1 x.2) = some side ↔ x = recover h e (desired side) := by
  rw [order_iff]
  constructor
  · intro w
    rw [← w,recover_inputs]
  · intro w
    rw [w]
    exact all_histories h e (desired side).1 (desired side).2

theorem unique_completion (h p : T) (e : Bool) (live : Bool → Bool) (x y : Flank)
    (side : Bool) :
    grant (full h p e live x y) = some side ↔ (x,y) = needed h p e side ∧ live side = true := by
  simp only [grant_iff,request,full,invert,test,unique_view,needed,Prod.mk.injEq,and_assoc]

theorem distinct_targets (h p : T) (e : Bool) :
    needed h p e true ≠ needed h p e false := by
  intro eq
  have hit (d : Bool) := (unique_completion h p e (fun _ => true)
    (needed h p e d).1 (needed h p e d).2 d).mpr ⟨rfl,rfl⟩
  have t := hit true
  rw [eq, hit false] at t
  contradiction

/-- For fixed central data there are exactly two assignments among
the 81 equiprobable complete flank pairs if both targets are live. -/
theorem two_of_eighty_one (h p : T) (e : Bool) :
    needed h p e true ≠ needed h p e false ∧
      ∀ x y, grant (full h p e (fun _ => true) x y) ≠ none ↔
        (x,y) = needed h p e true ∨ (x,y) = needed h p e false := by
  refine ⟨distinct_targets h p e,?_⟩
  intro x y
  have t := unique_completion h p e (fun _ => true) x y true
  have f := unique_completion h p e (fun _ => true) x y false
  simp only [and_true] at t f
  rw [← t,← f]
  generalize grant _ = outcome
  cases outcome with
  | none => simp
  | some y => cases y <;> simp

def demo (x y : Flank) := grant (full 0 1 false (fun _ => true) x y)

/-- The four tests of page 18. Both flanks are listed near first. -/
theorem switch :
    demo (2,0) (0,2) = some true ∧
    demo (2,0) (1,2) = none ∧
    demo (1,0) (0,2) = none ∧
    demo (1,0) (1,2) = some false := by decide

end License

namespace License

/-! ## Inspection at radius r

The list counts all binary words with multiplicity one. A true status
is a failure. A complete flank needs two failures. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | r+1 => (words r).map (false :: ·) ++ (words r).map (true :: ·)

def noneSeen : List Bool → Nat
  | [] => 1
  | false::xs => noneSeen xs
  | true::_ => 0

def incomplete : List Bool → Nat
  | [] => 1
  | false::xs => incomplete xs
  | true::xs => noneSeen xs

theorem binary_words (r : Nat) : (words r).length = 2^r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [words,ih,Nat.pow_succ,Nat.mul_two]

theorem sum_join (x y : List Nat) : (x++y).sum = x.sum + y.sum := by
  induction x with
  | nil => simp
  | cons a x h => simp [h,Nat.add_assoc]

theorem exactly_one_empty (r : Nat) : ((words r).map noneSeen).sum = 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have z (w : List (List Bool)) : (w.map (fun _ => (0:Nat))).sum = 0 := by
      induction w with
      | nil => rfl
      | cons x w h => simp [h]
    simp [words,sum_join,List.map_map,Function.comp_def,noneSeen,z,ih]

theorem incomplete_count (r : Nat) : ((words r).map incomplete).sum = r+1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [words,sum_join,List.map_map,Function.comp_def,incomplete,exactly_one_empty,ih]

def completeCount (r : Nat) := (words r).length - ((words r).map incomplete).sum

theorem complete_count (r : Nat) : completeCount r = 2^r - (r+1) := by
  rw [completeCount,binary_words,incomplete_count]

end License

namespace License
open Chronology

/-- With a complete scan, among 81 trit assignments and three liveness
bits (one center and two targets), an approved choice fixes everything
except the side and the unused target's liveness. -/
structure Offer where
  center : Bool
  live : Bool → Bool
  nearSide : Flank
  farSide : Flank

def encode (h p : T) (e d other : Bool) : Offer :=
  ⟨true, fun t => if t = d then true else other, (needed h p e d).1, (needed h p e d).2⟩

def authorized (h p : T) (e : Bool) (w : Offer) (d : Bool) : Prop :=
  w.center = true ∧ grant (full h p e w.live w.nearSide w.farSide) = some d

theorem four_codes (h p : T) (e : Bool) (w : Offer) (d : Bool) :
    authorized h p e w d ↔ w = encode h p e d (w.live (!d)) := by
  rcases w with ⟨c,l,x,y⟩
  simp only [authorized,unique_completion,encode,Offer.mk.injEq]
  constructor
  · rintro ⟨a,b,k⟩
    refine ⟨a,?_,congrArg Prod.fst b,congrArg Prod.snd b⟩
    funext u
    cases d <;> cases u <;> simp [k]
  · rintro ⟨a,b,r,t⟩
    exact ⟨a,by rw [r,t],by simpa using congrFun b d⟩

theorem code_approved (h p : T) (e d x : Bool) :
    authorized h p e (encode h p e d x) d := by
  rw [four_codes]
  show encode h p e d x = encode h p e d _
  cases d <;> rfl

theorem encode_injective (h p : T) (e d f x y : Bool)
    (eq : encode h p e d x = encode h p e f y) : d = f ∧ x = y := by
  have same := congrArg (fun w => (w.nearSide,w.farSide)) eq
  have t : needed h p e d = needed h p e f := same
  have k : d = f := by
    cases d <;> cases f <;> simp_all [distinct_targets, Ne.symm (distinct_targets h p e)]
  subst f
  have z := congrArg (fun w => w.live (!d)) eq
  exact ⟨rfl,by cases d <;> simpa [encode] using z⟩

end License
