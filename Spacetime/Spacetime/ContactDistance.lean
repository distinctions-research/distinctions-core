module
public import Std

/-!
# Contacts to the next productive encounter

Only the current binary permission graph is used to compute the answer.
The state governing later permissions can carry more information.
Lengths are budgets, so disconnected pairs need no infinity convention.
A successful script includes the final contact itself.
-/

@[expose] public section
namespace ContactDistance
variable {V S : Type}

/-- A walk with at most n links. -/
inductive Within (R : V → V → Prop) : V → V → Nat → Prop where
  | stop {v n} : Within R v v n
  | step {u v w n} : R u v → Within R v w n → Within R u w (n+1)

namespace Within
variable {R T : V → V → Prop} {x y i j : V} {n m : Nat}

theorem grow (h : Within R i j n) (le : n ≤ m) : Within R i j m := by
  induction h generalizing m with
  | stop => exact .stop
  | step e _ ih =>
    cases m with
    | zero => omega
    | succ k => exact .step e (ih (by omega))

theorem append (h : Within R i j n) {k} (t : Within R j k m) : Within R i k (n+m) := by
  induction h with
  | stop => exact grow t (by omega)
  | step e _ ih =>
    rw [Nat.succ_add]
    exact .step e (ih t)

/-- Crossing the changed vertex many times costs only one extra old edge.
Retain the prefix up to the first changed link and the suffix after the last. -/
theorem split (newEdge : ∀ u v, T u v → R u v ∨
    (u = x ∧ R y v) ∨ (v = x ∧ R u y)) (h : Within T i j n) :
    Within R i j n ∨
      ∃ p q, p + q ≤ n ∧ (Within R i x p ∨ Within R i y p) ∧
        (Within R x j q ∨ Within R y j q) := by
  induction h with
  | stop => exact .inl .stop
  | @step u v w n e _ ih =>
    rcases newEdge u v e with old|⟨rfl,hyv⟩|⟨rfl,huy⟩
    · rcases ih with t|⟨p,q,le,pre,post⟩
      · exact .inl (.step old t)
      · exact .inr ⟨p+1,q,by omega,pre.imp (.step old) (.step old),post⟩
    · right
      rcases ih with t|⟨p,q,le,_,post⟩
      · exact ⟨0,n+1,by omega,.inl .stop,.inr (.step hyv t)⟩
      · exact ⟨0,q,by omega,.inl .stop,post⟩
    · right
      rcases ih with t|⟨p,q,le,_,post⟩
      · exact ⟨1,n,by omega,.inr (.step huy .stop),.inl t⟩
      · exact ⟨1,q,by omega,.inr (.step huy .stop),post⟩

theorem pullback (xy : R x y) (yx : R y x)
    (newEdge : ∀ u v, T u v → R u v ∨ (u = x ∧ R y v) ∨ (v = x ∧ R u y))
    (h : Within T i j n) : Within R i j (n+1) := by
  rcases split newEdge h with t|⟨p,q,le,pre,post⟩
  · exact t.grow (by omega)
  rcases pre with a|a <;> rcases post with b|b
  · exact (a.append b).grow (by omega)
  · exact (a.append (.step xy b)).grow (by omega)
  · exact (a.append (.step yx b)).grow (by omega)
  · exact (a.append b).grow (by omega)

/-- The suffix either revisits x, giving an old shortcut, or survives an edit at x. -/
theorem avoid (keep : ∀ u v, u ≠ x → v ≠ x → R u v → T u v)
    (h : Within R i j n) : Within R x j n ∨ Within T i j n := by
  induction h with
  | stop => exact .inr .stop
  | @step u v w n e t ih =>
    by_cases hu : u = x
    · subst u
      exact .inl (.step e t)
    by_cases hv : v = x
    · subst v
      exact .inl (t.grow (by omega))
    exact ih.imp (fun z => z.grow (by omega)) (.step (keep u v hu hv e))

end Within

/-- Only new links to a helper's old neighbors may appear. The converse
is required when three distinct slots make an open wedge. -/
structure Rule (S V : Type) where
  links : S → V → V → Prop
  move : S → V → V → S
  symm : ∀ s x y, links s x y → links s y x
  keep : ∀ s x y, links s x y → ∀ u v, u ≠ x → v ≠ x →
    links s u v → links (move s x y) u v
  newEdge : ∀ s x y, links s x y → ∀ u v, links (move s x y) u v →
    links s u v ∨ (u = x ∧ links s y v) ∨ (v = x ∧ links s u y)
  enable : ∀ s x y z, links s x y → links s y z → x ≠ z → ¬ links s x z →
    links (move s x y) x z

namespace Rule
variable (r : Rule S V) {s : S} {i j : V} {n : Nat}

inductive Can (r : Rule S V) (i j : V) : S → Nat → Prop where
  | last {s : S} {n : Nat} : r.links s i j → Can r i j s (n+1)
  | next {s : S} {n : Nat} {x y : V} : r.links s x y → Can r i j (r.move s x y) n → Can r i j s (n+1)

theorem necessary (h : r.Can i j s n) : Within (r.links s) i j n := by
  induction h with
  | last e => exact .step e .stop
  | next e _ ih => exact Within.pullback e (r.symm _ _ _ e) (r.newEdge _ _ _ e) ih

theorem can_grow (h : r.Can i j s n) : r.Can i j s (n+1) := by
  induction h with
  | last e => exact .last e
  | next e _ ih => exact .next e ih

theorem sufficient (hij : i ≠ j) (h : Within (r.links s) i j n) : r.Can i j s n := by
  induction n generalizing s with
  | zero => cases h; exact (hij rfl).elim
  | succ n ih =>
    by_cases now : r.links s i j
    · exact .last now
    cases h with
    | stop => exact (hij rfl).elim
    | @step _ u _ _ iu rest =>
      cases rest with
      | stop => exact (now iu).elim
      | @step _ v _ m uv tail =>
        by_cases iv : i = v
        · subst v
          have t := ih (tail.grow (by omega))
          exact r.can_grow t
        by_cases chord : r.links s i v
        · exact r.can_grow (ih (.step chord tail))
        have en := r.enable _ _ _ _ iu uv iv chord
        rcases Within.avoid (r.keep _ _ _ iu) tail with short|saved
        · exact r.can_grow (ih (short.grow (by omega)))
        · exact .next iu (ih (.step en saved))

theorem budget_iff (hij : i ≠ j) : r.Can i j s n ↔ Within (r.links s) i j n :=
  ⟨r.necessary, r.sufficient hij⟩

/-- The earliest script length is exactly the current graph distance.
No path to a different component can be created. -/
theorem exact_distance (hij : i ≠ j) :
    (r.Can i j s n ∧ ∀ k < n, ¬ r.Can i j s k) ↔
    (Within (r.links s) i j n ∧ ∀ k < n, ¬ Within (r.links s) i j k) := by
  simp only [r.budget_iff hij]

end Rule

/-- Concrete unrestricted transvection on a symmetric binary graph. -/
structure Binary (V : Type) where
  A : V → V → Prop
  refl_off : ∀ x, ¬ A x x
  symm : ∀ x y, A x y ↔ A y x

namespace Binary
variable [DecidableEq V]

def update (s : Binary V) (x y : V) : Binary V where
  A := fun u v =>
    if u = v then False
    else if u = x then ¬ (s.A u v ↔ s.A y v)
    else if v = x then ¬ (s.A u v ↔ s.A u y)
    else s.A u v
  refl_off _ := by simp
  symm u v := by
    by_cases h : u = v
    · rw [h]
    simp only [ite_eq_right h, ite_eq_right (Ne.symm h)]
    rw [s.symm u v, s.symm y v, s.symm u y]
    split <;> split <;> grind

def rule (V : Type) [DecidableEq V] : Rule (Binary V) V where
  links := Binary.A
  move := update
  symm s x y := (s.symm x y).mp
  keep s x y _ u v ux vx old := by
    have uv : u ≠ v := by rintro rfl; exact s.refl_off u old
    simpa [update,uv,ux,vx] using old
  newEdge s x y _ u v := by
    simp only [update]
    repeat' first | split | grind
  enable s x y z _ yz xz off := by
    simp [update,xz,off,yz]

end Binary
end ContactDistance
