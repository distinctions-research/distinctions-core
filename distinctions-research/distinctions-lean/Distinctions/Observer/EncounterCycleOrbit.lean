module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Repeating a work-independent permutation

A state is one label in a spin multiplicity space. The visit tests
readiness and advances the label. Its observable response on the
antisymmetric work branch is i raised to the number of ready visits.
A monitored history passes every test precisely when that number
equals the number of visits.
-/

namespace Distinctions.Observer.EncounterCycle

structure Track (X : Type) where
  next : X → X
  on : X → Bool

namespace Track
variable {X Y : Type} (p : Track X) (q : Track Y)

def hits : ℕ → X → ℕ
  | 0, _ => 0
  | t+1, x => (p.on x).toNat + hits t (p.next x)

def returns (v : ℕ) := ∀ x, p.next^[v] x = x

theorem permutation {v : ℕ} (h : p.returns (v+1)) : Function.Bijective p.next := by
  constructor
  · intro x y e
    have a := h x
    have b := h y
    rw [Function.iterate_succ_apply,e,←Function.iterate_succ_apply,b] at a
    exact a.symm
  · intro x
    exact ⟨p.next^[v] x,(Function.iterate_succ_apply' _ _ _).symm.trans (h x)⟩

def join : Track (X ⊕ Y) :=
  ⟨Sum.map p.next q.next,Sum.elim p.on q.on⟩

def repeatOn (k : ℕ) : Track (Fin k × X) :=
  ⟨fun a => (a.1,p.next a.2),fun a => p.on a.2⟩

theorem map_hits (f : X → Y) (e : ∀ x, q.next (f x) = f (p.next x))
    (a : ∀ x, q.on (f x) = p.on x) (t : ℕ) (x : X) :
    q.hits t (f x) = p.hits t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [hits,hits,e,a,ih]

theorem join_returns {v : ℕ} (hp : p.returns v) (hq : q.returns v) : (p.join q).returns v := by
  have e : Function.Semiconj (Sum.inl : X → X ⊕ Y) p.next (p.join q).next := fun _ => rfl
  have f : Function.Semiconj (Sum.inr : Y → X ⊕ Y) q.next (p.join q).next := fun _ => rfl
  rintro (x|y)
  · rw [←e.iterate_right v x,hp]
  · rw [←f.iterate_right v y,hq]

theorem repeat_returns {v : ℕ} (hp : p.returns v) (k : ℕ) : (p.repeatOn k).returns v := by
  rintro ⟨i,x⟩
  have e : Function.Semiconj (fun y => (i,y)) p.next (p.repeatOn k).next := fun _ => rfl
  exact (e.iterate_right v x).symm.trans (congrArg (fun y => (i,y)) (hp x))

variable [Fintype X] [Fintype Y]

def count (v : ℕ) (w : ℕ → ℕ) := ∑ x, w (p.hits v x)

theorem join_count (v : ℕ) (w : ℕ → ℕ) :
    (p.join q).count v w = p.count v w + q.count v w := by
  have e := p.map_hits (p.join q) Sum.inl (fun _ => rfl) (fun _ => rfl)
  have f := q.map_hits (p.join q) Sum.inr (fun _ => rfl) (fun _ => rfl)
  simp only [count,Fintype.sum_sum_type,e,f]

theorem repeat_count (v k : ℕ) (w : ℕ → ℕ) :
    (p.repeatOn k).count v w = k * p.count v w := by
  have e (i : Fin k) := p.map_hits (p.repeatOn k) (fun y => (i,y)) (fun _ => rfl) (fun _ => rfl)
  rw [count,Fintype.sum_prod_type]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rfl

def miss (k : ℕ) : ℕ := if k%4 = 1 then 0 else 1
def full (v k : ℕ) : ℕ := if k = v then 1 else 0

theorem turnover {v : ℕ} (h : p.count v (full v) = 0) (x : X) :
    p.hits v x ≠ v := by
  intro e
  have le := Finset.single_le_sum (s := Finset.univ) (f := fun y => full v (p.hits v y))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  change full v (p.hits v x) ≤ p.count v (full v) at le
  simp [e,full,h] at le

end Track
end Distinctions.Observer.EncounterCycle
