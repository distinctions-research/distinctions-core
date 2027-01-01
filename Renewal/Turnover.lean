module

public import Std

@[expose] public section

/- Finite consequences of a crowded-cut impossibility. The hypotheses of
   this file are arithmetic inequalities. No quantum theorem is assumed
   by Lean unless explicitly translated to a stated arithmetic premise. -/
namespace Turnover
variable {V : Type}

def Fits (N a b c d : Nat) : Prop := a+d ≤ N ∧ b+c ≤ N

theorem turnover_balance {N a b c d : Nat} (h : Fits N a b c d)
    (depart : a+b=N) (arrive : c+d=N) : a=c ∧ b=d := by
  unfold Fits at h
  omega

theorem excess {N a b c d k : Nat} (depart : a+b=N) (arrive : c+d=N)
    (h : c+k=a) : a+d=N+k := by omega

theorem excess_rev {N a b c d k : Nat} (depart : a+b=N) (arrive : c+d=N)
    (h : a+k=c) : b+c=N+k := by omega

def mark (s : V → Bool) (v : V) : Nat := if s v then 1 else 0

theorem turnover_transfer {s : V → Bool} {v w : V} {N a b c d : Nat}
    (h : Fits N a b c d) (depart : a+b=N) (arrive : c+d=N)
    (changed : a + mark s v = c + mark s w) : s v=s w := by
  have e := (turnover_balance h depart arrive).1
  unfold mark at changed
  cases hv : s v <;> cases hw : s w <;> simp [hv,hw] at * <;> omega

def segmentOK (s : V → Bool) (v w : V) : Prop :=
  ∃ N a b c d : Nat, Fits N a b c d ∧ a+b=N ∧ c+d=N ∧ a + mark s v = c + mark s w

theorem agree {s : V → Bool} {v w : V} (h : segmentOK s v w) : s v=s w := by
  obtain ⟨_,_,_,_,_,h1,h2,h3,h4⟩ := h
  exact turnover_transfer h1 h2 h3 h4

theorem steps {s : V → Bool} {z : Nat → V} {T : Nat}
    (ok : ∀ i, i<T → segmentOK s (z i) (z (i+1))) (j : Nat) (hj : j≤T) :
    s (z j)=s (z 0) := by
  induction j with
  | zero => rfl
  | succ j ih => exact (agree (ok j (by omega))).symm.trans (ih (by omega))

theorem turnover_cover {s : V → Bool} {z : Nat → V} {T : Nat}
    (ok : ∀ i, i<T → segmentOK s (z i) (z (i+1)))
    (all : ∀ v, ∃ j, j≤T ∧ z j=v) : ∀ v w, s v=s w := by
  intro v w
  obtain ⟨i,hi,rfl⟩ := all v
  obtain ⟨j,hj,rfl⟩ := all w
  exact (steps ok i hi).trans (steps ok j hj).symm

theorem defect {s : V → Bool} {z : Nat → V} {T : Nat}
    (all : ∀ v, ∃ j, j≤T ∧ z j=v) (v w : V) (hne : s v≠s w) :
    ∃ i, i<T ∧ ¬ segmentOK s (z i) (z (i+1)) := by
  apply Classical.byContradiction
  intro h
  exact hne (turnover_cover (fun i hi => Classical.byContradiction (fun hn => h ⟨i,hi,hn⟩)) all v w)

theorem two_scenarios {s : V → Bool} {v w : V} {N a b c d e f : Nat}
    (h : Fits N a b c d) (h' : Fits N a b e f)
    (depart : a+b=N) (arrive : c+d=N) (other : e+f=N)
    (changed : c + mark s v = e + mark s w) : s v=s w := by
  have eq := (turnover_balance h depart arrive).1
  exact turnover_transfer h' depart other (eq.symm ▸ changed : a + mark s v = e + mark s w)

theorem slack {N a b c d K : Nat} (depart : a+b=N) (arrive : c+d=N)
    (h : Fits (N+K) a b c d) : a≤c+K ∧ c≤a+K := by
  unfold Fits at h
  omega

end Turnover
