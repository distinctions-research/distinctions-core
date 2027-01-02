module

public import Spacetime.Pulse

@[expose] public section

/- Core local obstruction, independent of the choice of alphabet or graph.
   On the degree-three side star, r has neighbors x,u,v. Only x changes. -/
namespace Side
open PathPulse

universe w
variable {C : Type w} [DecidableEq C]

def quiet (r u v x : C) : Prop :=
  scatter (u,r,v) = (u,r,v) ∧ scatter (x,r,u) = (x,r,u) ∧
  scatter (x,r,v) = (x,r,v)

theorem single (r u v x : C) (h : quiet r u v x) :
    (r = u ∧ r = v ∧ r = x) ∨
    (r ≠ u ∧ r ≠ v ∧ u ≠ v ∧ x ≠ r ∧ x ≠ u ∧ x ≠ v) := by
  unfold quiet at h
  simp only [scatter] at h
  grind

theorem two (r u v x y : C) (neq : x ≠ y) (h : quiet r u v x) (g : quiet r u v y) :
    r ≠ u ∧ r ≠ v ∧ u ≠ v ∧ x ≠ r ∧ x ≠ u ∧ x ≠ v ∧ y ≠ r ∧ y ≠ u ∧ y ≠ v := by
  have h1 := single r u v x h
  have h2 := single r u v y g
  grind

/-- The local hypothesis for the factor-of-five boundary count. -/
theorem four_break (r u v x y : Fin 4) (neq : x ≠ y) (h : quiet r u v x) :
    ¬ quiet r u v y := by
  intro g
  obtain ⟨a,b,c,d,e,f,g1,h1,i⟩ := two r u v x y neq h g
  omega

/-- Forced six distinct physical names for two successive clean path moves.
    The pivot is the third letter of the first window, then the first
    letter of the second. Only its local star is tested outside the path. -/
theorem six {a b c d e p q h s t j r u v : C}
    (left : scatter (a,b,c) = (p,q,h)) (chg : (p,q,h) ≠ (a,b,c))
    (middle0 : scatter (b,c,d) = (b,c,d))
    (right0 : scatter (c,d,e) = (c,d,e))
    (middle1 : scatter (q,h,d) = (q,h,d))
    (right : scatter (h,d,e) = (s,t,j)) (chg2 : (s,t,j) ≠ (h,d,e))
    (left2 : scatter (p,q,s) = (p,q,s))
    (g0 : quiet r u v c) (g1 : quiet r u v h) (g2 : quiet r u v s) :
    [c,h,s,r,u,v].Nodup := by
  obtain ⟨ac,be,ab,ad,bd⟩ := forced_five left chg middle0 right0 middle1 right chg2 left2
  subst c
  subst e
  rw [scatter_aba] at left
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj left |>.imp_right Prod.mk.inj
  simp only [scatter_aba] at right
  have sb : s = d := (Prod.mk.inj right).1.symm
  subst s
  have X := two r u v _ _ ab g0 g1
  have Y := two r u v _ _ ad g0 g2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil]
  grind

/-- Three contacts through the current equal outer pair exchange two
    arbitrary payload names and restore that pair. -/
theorem dirty_exchange (a x y : C) :
    (let (b,c,y') := scatter (a,a,y)
     let (d,e,x') := scatter (b,c,x)
     let (f,g,y'') := scatter (d,e,y')
     (f,g,x',y'')) = (a,a,y,x) := by
  simp [scatter]
end Side
