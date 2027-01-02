module

public import Spacetime.ReturnHome

@[expose] public section

namespace Closure
open Distinctions.Observer.ReturnHome
local infixl:65 " ⊞ " => add
def usingKey (k y : Word) := k ⊞ S y
theorem split (a x b y : Word) :
    let h := meet ((a,x),(b,y))
    ((plusKey h.1,h.1.1),(minusKey h.2,h.2.1)) =
    ((plusKey (a,x), b ⊞ minusKey (b,y)),(S (minusKey (b,y)), usingKey (plusKey (a,x)) a)) := by
  dsimp only
  rw [plus_preserved,minus_swapped]
  simp [usingKey, meet, plusKey, minusKey, add_assoc]

theorem response (a x b y : Word) :
    (meet ((a,x),(b,y))).1.2 = usingKey (plusKey (a,x)) y := by
  change x ⊞ S (y ⊞ a) = (x ⊞ S a) ⊞ S y
  rw [S_add, add_assoc, add_comm (S y) (S a)]

def merge (s t : State) : State :=
  ((s.1.1 ⊞ t.1.1,s.1.2 ⊞ t.1.2),(s.2.1 ⊞ t.2.1,s.2.2 ⊞ t.2.2))
theorem shuffle (a b c d : Word) :
    (a ⊞ b) ⊞ (c ⊞ d) = (a ⊞ c) ⊞ (b ⊞ d) := by
  rw [add_assoc,add_assoc,← add_assoc b c,add_comm b c,add_assoc]
theorem linear_meet (s t : State) :
    meet (merge s t) = merge (meet s) (meet t) := by
  rcases s with ⟨⟨a,x⟩,⟨b,y⟩⟩
  rcases t with ⟨⟨c,u⟩,⟨d,v⟩⟩
  simp only [meet,merge,shuffle y v a c,shuffle y v b d,S_add]
  rw [shuffle x u,shuffle x u]
theorem linear_ring (s t : Nat → State) (i n : Nat) :
    propagate (fun j => merge (s j) (t j)) i n = merge (propagate s i n) (propagate t i n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [propagate,ih,linear_meet]
    rfl
/-! This second part changes the collision. -/
namespace Anonymous
variable {C : Type} [DecidableEq C]
abbrev Pair (C : Type) := C × C
def tau (a b z : C) := if z = a then b else if z = b then a else z

@[simp] theorem left (a b : C) : tau a b a = b := by simp [tau]
@[simp] theorem right (a b : C) : tau a b b = a := by
  by_cases e : a = b <;> simp [e,tau]
@[simp] theorem idle (a z : C) : tau a a z = z := by
  by_cases e : z = a <;> simp [e,tau]
@[simp] theorem twice (a b z : C) : tau a b (tau a b z) = z := by
  by_cases h : z = a
  · subst z; simp
  by_cases k : z = b
  · subst z; simp
  simp [tau,h,k]

theorem tau_inj (a b : C) : Function.Injective (tau a b) := by
  intro x y e
  simpa only [twice] using congrArg (tau a b) e

theorem natural (f : C → C) (hf : Function.Injective f) (a b z : C) :
    tau (f a) (f b) (f z) = f (tau a b z) := by
  simp [tau, hf.eq_iff, apply_ite f]

def act (p t : Pair C) : Pair C := (tau p.1 p.2 t.1,t.2)
def encounter (p t : Pair C) : Pair C × Pair C := (act p t,p)
def back (u v : Pair C) : Pair C × Pair C := (v,act v u)

@[simp] theorem act_twice (p t : Pair C) : act p (act p t) = t := by simp [act]
theorem inverse (p t : Pair C) :
    back (encounter p t).1 (encounter p t).2 = (p,t) ∧
    encounter (back p t).1 (back p t).2 = (p,t) := by simp [encounter,back]

theorem reproduce (a b : C) : encounter (a,b) (b,b) = ((a,b),(a,b)) := by
  simp [encounter,act]

theorem invent (a b c : C) : act (a,b) (b,c) = (a,c) := by simp [act]

theorem symmetric_barrier {X : Type} (f : X × X → X × X)
    (inj : Function.Injective f) (sym : ∀ s, f s.swap = (f s).swap)
    (p t : X) (equal : (f (p,t)).1 = (f (p,t)).2) : p = t := by
  have h : (f (p,t)).swap = f (p,t) :=
    Prod.ext equal.symm equal
  exact (congrArg Prod.fst (inj ((sym (p,t)).trans h))).symm

def tag (p : Pair C) (z : C) := tau p.1 p.2 z
def cross (p t : Pair C) (z : C) := tag p (tag t (tag p (tag t z)))
theorem alone (p : Pair C) (a z : C) :
    cross p (a,a) z = z ∧ cross (a,a) p z = z := by simp [cross,tag]
theorem write (a b c : C) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    cross (a,b) (b,c) a = c := by
  simp [cross,tag,tau,ab,ac,Ne.symm ac, Ne.symm bc]
theorem order (a b c : C) (ab : a ≠ b) (ac : a ≠ c) :
    tag (b,c) (tag (a,b) a) = c ∧ tag (a,b) (tag (b,c) a) = b := by
  simp [tag,tau,ab,ac]

/-- Probe response derived from injectivity, no new labels, covariance
under label swaps and existence of at least one visible change. -/
theorem rigidity (g : C → C → C → C)
    (inj : ∀ a b, Function.Injective (g a b))
    (support : ∀ a b z, g a b z = a ∨ g a b z = b ∨ g a b z = z)
    (cov : ∀ u v a b z, g (tau u v a) (tau u v b) (tau u v z) = tau u v (g a b z))
    (live : ∃ a b z, g a b z ≠ z) :
    ∀ a b z, g a b z = tau a b z := by
  have fixed (a b : C) (h : g a b a = a) : ∀ z, g a b z = z := by
    have second : g a b b = b := by
      rcases support a b b with e | e | e
      · exact e.trans (inj a b (e.trans h.symm)).symm
      · exact e
      · exact e
    intro z
    rcases support a b z with e | e | e
    · exact e.trans (inj a b (e.trans h.symm)).symm
    · exact e.trans (inj a b (e.trans second.symm)).symm
    · exact e
  have same (a z : C) : g a a z = z := fixed a a (by simpa using support a a a) z
  obtain ⟨u,v,w,hw⟩ := live
  have diff : u ≠ v := by intro e; subst v; exact hw (same _ _)
  have hit : g u v u = v := by
    rcases support u v u with e | e | e
    · exact False.elim (hw (fixed u v e w))
    · exact e
    · exact False.elim (hw (fixed u v e w))
  intro a b z
  by_cases ab : a = b
  · subst b; simp [same]
  let t := tau u a v
  have ta : t ≠ a := by
    intro h
    exact diff (tau_inj u a ((left u a).trans h.symm))
  have hit1 : g a t a = t := by
    simpa only [left,hit,t] using cov u a u v u
  have fixA : tau t b a = a := by simp [tau,Ne.symm ta,ab]
  have hit2 : g a b a = b := by
    simpa only [fixA,left,hit1] using cov t b a t a
  have second : g a b b = a := by
    have h : g a b b ≠ b := fun e => ab (inj a b (hit2.trans e.symm))
    rcases support a b b with e | e | e
    · exact e
    · contradiction
    · contradiction
  by_cases za : z = a
  · subst z; simp [hit2]
  by_cases zb : z = b
  · subst z; simp [second]
  simp only [tau,ite_eq_right za,ite_eq_right zb]
  rcases support a b z with e | e | e
  · exact False.elim (zb (inj a b (e.trans second.symm)))
  · exact False.elim (za (inj a b (e.trans hit2.symm)))
  · exact e

end Anonymous
end Closure
