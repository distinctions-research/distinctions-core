module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! A local spectator can have arbitrary codomain. Each incident edge has
its own type of microscopic levels. No color split is assumed. -/
namespace Bind16.Gauss

variable {I : Type*} [DecidableEq I] {X : I → Type*} {Y : Type*}

abbrev State (X : I → Type*) := (i : I) → X i
abbrev Steps (X : I → Type*) := (i : I) → X i → X i → Prop

def linked (e : Steps X) (i : I) (u v : X i) :=
  e i u v ∨ e i v u

structure Rule (e : Steps X) (F : Bool → Bool → State X → Y) : Prop where
  dock : ∀ z, F true true z = F false false z
  first : ∀ i u v, e i u v → ∀ z b,
    F true b (Function.update z i u) = F false b (Function.update z i v)
  second : ∀ i u v, e i u v → ∀ z a,
    F a true (Function.update z i u) = F a false (Function.update z i v)

variable {e : Steps X} {F : Bool → Bool → State X → Y}

theorem flip (rule : Rule e F) {i : I} {u v : X i}
    (h : linked e i u v) (z : State X) (b : Bool) :
    F false b (Function.update z i v) = F false (!b) (Function.update z i u) := by
  rcases h with h|h
  · cases b
    · exact (rule.second i u v h z false).symm
    · exact (rule.first i u v h z true).symm.trans (rule.dock _)
  · cases b
    · exact (rule.dock _).symm.trans (rule.first i v u h z true)
    · exact rule.second i v u h z false

theorem odd (rule : Rule e F)
    (conn : ∀ i u v, Relation.ReflTransGen (linked e i) u v)
    (active : ∃ i u v, e i u v) (z : State X) :
    F true false z = F false true z := by
  obtain ⟨i,u,v,hu⟩ := active
  have incidence : ∀ w : X i, ∃ a, linked e i w a := by
    intro w
    induction conn i u w with
    | refl => exact ⟨v,Or.inl hu⟩
    | @tail b c _ h _ => exact ⟨b, Or.symm h⟩
  obtain ⟨a,h⟩ := incidence (z i)
  rcases h with h|h
  · have p := (rule.first _ _ _ h z false).trans (rule.second _ _ _ h z false).symm
    simpa only [Function.update_eq_self] using p
  · have p := (rule.second _ _ _ h z true).symm.trans (rule.first _ _ _ h z true)
    simpa only [Function.update_eq_self] using p

theorem transport (rule : Rule e F) (i : I) (u v : X i)
    (path : Relation.ReflTransGen (linked e i) u v) :
    ∃ c : Bool, ∀ z b, F false b (Function.update z i v) =
        F false (b ^^ c) (Function.update z i u) := by
  induction path with
  | refl =>
    refine ⟨false,?_⟩
    intro z b
    cases b <;> rfl
  | @tail m n _ h ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨!c,?_⟩
    intro z b
    rw [flip rule h z b, hc]
    cases b <;> cases c <;> rfl

def patch (base z : State X) : List I → State X
  | [] => base
  | i :: l => Function.update (patch base z l) i (z i)

def parity (color : (i : I) → X i → Bool) (z : State X) : List I → Bool
  | [] => false
  | i :: l => color i (z i) ^^ parity color z l

theorem atPatch (base z : State X) (l : List I) (i : I) :
    patch base z l i = if i ∈ l then z i else base i := by
  induction l with
  | nil => simp [patch]
  | cons j l ih =>
    by_cases p : i = j
    · subst j
      simp [patch]
    · simp [patch, ih,p]

theorem combine (base : State X) (color : (i : I) → X i → Bool)
    (localLaw : ∀ i u z b, F false b (Function.update z i u) =
        F false (b ^^ color i u) (Function.update z i (base i)))
    (z : State X) (l : List I) (d : l.Nodup) (b : Bool) :
    F false b (patch base z l) = F false (b ^^ parity color z l) base := by
  induction l generalizing b with
  | nil => cases b <;> rfl
  | cons i l ih =>
    obtain ⟨outside,nodup⟩ := List.nodup_cons.mp d
    have he : patch base z l i = base i := by rw [atPatch,ite_eq_right outside]
    have restore : Function.update (patch base z l) i (base i) = patch base z l := by
      exact he ▸ Function.update_eq_self i (patch base z l)
    rw [patch, parity, localLaw, restore, ih nodup]
    cases b <;> cases color i (z i) <;> cases parity color z l <;> rfl

/-- Connectivity and one actual transition force the spectator to read
exactly the incidence parity, up to relabeling its two output values. -/
theorem classification [Fintype I] (base : State X) (rule : Rule e F)
    (conn : ∀ i u v, Relation.ReflTransGen (linked e i) u v)
    (active : ∃ i u v, e i u v)
    (nonconstant : ∃ x y z a b w, F x y z ≠ F a b w) :
    F false false base ≠ F false true base ∧
    ∃ color : (i : I) → X i → Bool,
      (∀ i u v, e i u v → color i u ≠ color i v) ∧
      (∀ x y z, F x y z =
       F false ((x ^^ y) ^^ parity color z Finset.univ.toList) base) := by
  have choices := fun (i : I) (v : X i) => transport rule i (base i) v (conn i _ _)
  choose color law using choices
  have form : ∀ x y z, F x y z =
      F false ((x ^^ y) ^^ parity color z Finset.univ.toList) base := by
    intro x y z
    have simplify : F x y z = F false (x ^^ y) z := by
      cases x <;> cases y
      · rfl
      · rfl
      · exact odd rule conn active z
      · exact rule.dock z
    have all : patch base z Finset.univ.toList = z := by
      funext i
      simp [atPatch]
    rw [simplify]
    simpa only [all] using combine base color law z _ Finset.univ.nodup_toList (x ^^ y)
  have diff : F false false base ≠ F false true base := by
    intro same
    have collapse : ∀ b, F false b base = F false false base := by
      intro b
      cases b
      · rfl
      · exact same.symm
    obtain ⟨x,y,z,a,b,w,h⟩ := nonconstant
    exact h (((form x y z).trans (collapse _)).trans ((form a b w).trans (collapse _)).symm)
  refine ⟨diff,color,?_,form⟩
  intro i u v h same
  have eq := flip rule (Or.inl h : linked e i u v) base false
  rw [law i v base false,law i u base (!false), Function.update_eq_self,same] at eq
  cases p : color i v
  · rw [p] at eq
    exact diff eq
  · rw [p] at eq
    exact diff eq.symm

theorem parityChange (color : (i : I) → X i → Bool)
    (z : State X) (i : I) (u v : X i) (h : color i u ≠ color i v)
    (l : List I) (d : l.Nodup) :
    parity color (Function.update z i v) l =
      if i ∈ l then !(parity color (Function.update z i u) l)
      else parity color (Function.update z i u) l := by
  induction l with
  | nil => simp [parity]
  | cons j l ih =>
    obtain ⟨outside,nodup⟩ := List.nodup_cons.mp d
    by_cases p : i = j
    · subst j
      simp [parity, ih nodup, outside]
      cases hv : color i v <;> cases hu : color i u <;>
        cases parity color (Function.update z i u) l <;> simp_all
    · simp [parity, ne_comm.mp p, p, ih nodup]
      split <;> simp

/-- In the converse direction every coloring that flips on each listed arc
yields a protected response, including for directed departure lists. -/
theorem converse [Fintype I] (color : (i : I) → X i → Bool)
    (cut : ∀ i u v, e i u v → color i u ≠ color i v) (g : Bool → Y) :
    Rule e (fun x y z => g ((x ^^ y) ^^ parity color z Finset.univ.toList)) := by
  have flipAt : ∀ i u v, e i u v → ∀ z, parity color (Function.update z i v)
      Finset.univ.toList = !(parity color (Function.update z i u) Finset.univ.toList) := by
    intro i u v h z
    simpa using parityChange color z i u v (cut i u v h) _ Finset.univ.nodup_toList
  constructor
  · intro z
    rfl
  · intro i u v h z b
    rw [flipAt i u v h]
    cases b <;> cases parity color (Function.update z i u) Finset.univ.toList <;> rfl
  · intro i u v h z b
    rw [flipAt i u v h]
    cases b <;> cases parity color (Function.update z i u) Finset.univ.toList <;> rfl

/-- One crossing at a vertex, ignoring orientation. -/
def neighbour (e : Steps X) (z w : State X) : Prop :=
  ∃ i u v a, linked e i u v ∧ Function.update a i u = z ∧ Function.update a i v = w

/-- A resident only needs to recover its original encoding on return.
The two-crossing condition says two changes through a common middle
state give equal readings at their ends. It covers changes on one edge
and bypasses joining two different edges. -/
theorem deposit [Fintype I] (base : State X) (R : State X → Y)
    (conn : ∀ i u v, Relation.ReflTransGen (linked e i) u v)
    (active : ∃ i u v, e i u v)
    (returns : ∀ z a b, neighbour e z a → neighbour e z b → R a = R b)
    (useful : ∃ a b, R a ≠ R b) :
    ∃ (color : (i : I) → X i → Bool) (g : Bool → Y),
      g false ≠ g true ∧ (∀ i u v, e i u v → color i u ≠ color i v) ∧
      (∀ z, R z = g (parity color z Finset.univ.toList)) := by
  have exits : ∀ z, ∃ w, neighbour e z w := by
    intro z
    obtain ⟨i,u,v,hu⟩ := active
    have incidence : ∀ w : X i, ∃ a, linked e i w a := by
      intro w
      induction conn i u w with
      | refl => exact ⟨v,Or.inl hu⟩
      | @tail b c _ h _ => exact ⟨b, Or.symm h⟩
    obtain ⟨a,h⟩ := incidence (z i)
    exact ⟨Function.update z i a,i,z i,a,z,h,Function.update_eq_self i z,rfl⟩
  choose next step using exits
  let F := fun x y z => if x ^^ y then R (next z) else R z
  have flip1 : ∀ i u v, e i u v → ∀ z,
      R (next (Function.update z i u)) = R (Function.update z i v) := by
    intro i u v h z
    exact returns _ _ _ (step _) ⟨i,u,v,z,Or.inl h,rfl,rfl⟩
  have flip2 : ∀ i u v, e i u v → ∀ z,
      R (Function.update z i u) = R (next (Function.update z i v)) := by
    intro i u v h z
    exact returns _ _ _ ⟨i,v,u,z,Or.inr h,rfl,rfl⟩ (step _)
  have rule : Rule e F := by
    constructor
    · intro z
      rfl
    · intro i u v h z b
      cases b
      · exact flip1 i u v h z
      · exact flip2 i u v h z
    · intro i u v h z b
      cases b
      · exact flip1 i u v h z
      · exact flip2 i u v h z
  obtain ⟨a,b,ab⟩ := useful
  obtain ⟨ne,color,cut,form⟩ := classification base rule conn active
    ⟨false,false,a,false,false,b,ab⟩
  refine ⟨color,fun b => F false b base,ne,cut,?_⟩
  intro z
  simpa [F] using form false false z

#print axioms classification
#print axioms converse
#print axioms deposit
end Bind16.Gauss
