module

public import Distinctions.Observer.EncounterCyclePacking
public import Distinctions.Observer.EncounterCycleOrbit

@[expose] public section

/-!
# Explicit copy permutations

The permutation is independent of the work and acts identically
on each magnetic level. The counts below are over starting labels.
All six-visit labels return. Even on an excluded label, a monitored
test cannot pass all six times.
-/

namespace Distinctions.Observer.EncounterCycle
open Track

def block5 : Track (Fin 5) := ⟨fun i => i+1,fun i => decide (i=0)⟩
def sparse : Track (Fin 6) := ⟨fun i => i+1,fun i => decide (i=0)⟩
def dense : Track (Fin 6) := ⟨fun i => i+1,fun i => decide (i≠0)⟩
def pair : Track (Fin 2) := ⟨fun i => i+1,fun i => decide (i=0)⟩
def waitAt (b : Bool) : Track (Fin 1) := ⟨id,fun _ => b⟩

theorem block_counts (w : ℕ → ℕ) :
    block5.count 5 w = 5*w 1 ∧ sparse.count 6 w = 6*w 1 ∧ dense.count 6 w = 6*w 5 ∧
    pair.count 6 w = 2*w 3 ∧ (waitAt true).count 5 w = w 5 ∧
    (waitAt false).count 5 w = w 0 ∧ (waitAt false).count 6 w = w 0 := by
  have b : ∀ i, block5.hits 5 i = 1 := by decide
  have s : ∀ i, sparse.hits 6 i = 1 := by decide
  have d : ∀ i, dense.hits 6 i = 5 := by decide
  have a : ∀ i, pair.hits 6 i = 3 := by decide
  have e : ∀ i, (waitAt true).hits 5 i = 5 := by decide
  have f : ∀ i, (waitAt false).hits 5 i = 0 := by decide
  have g : ∀ i, (waitAt false).hits 6 i = 0 := by decide
  simp [count,b,s,d,a,e,f,g]

abbrev Five.Label (p : Five) := (Fin p.blocks × Fin 5) ⊕
  (Fin p.fixed × Fin 1) ⊕ (Fin p.idle × Fin 1)

def Five.motion (p : Five) : Track p.Label :=
  (block5.repeatOn p.blocks).join
    (((waitAt true).repeatOn p.fixed).join ((waitAt false).repeatOn p.idle))

abbrev Six.Label (p : Six) := (Fin p.one × Fin 6) ⊕ (Fin p.many × Fin 6) ⊕
  (Fin p.pairs × Fin 2) ⊕ (Fin p.idle × Fin 1)

def Six.motion (p : Six) : Track p.Label :=
  (sparse.repeatOn p.one).join ((dense.repeatOn p.many).join
    ((pair.repeatOn p.pairs).join ((waitAt false).repeatOn p.idle)))

theorem Five.schedule (p : Five) :
    p.motion.returns 5 ∧ Fintype.card p.Label = p.total ∧
    p.motion.count 1 id = p.enabled := by
  refine ⟨?_,?_,?_⟩
  · unfold motion
    apply join_returns
    · apply repeat_returns; unfold returns; decide
    · apply join_returns <;> apply repeat_returns <;> unfold returns <;> decide
  · simp [Label,total,Nat.mul_comm,Nat.add_assoc]
  · have b : block5.count 1 id = 1 := by decide
    have c : (waitAt true).count 1 id = 1 := by decide
    have d : (waitAt false).count 1 id = 0 := by decide
    simp [motion,join_count,repeat_count,b,c,d,enabled]

theorem Six.schedule (p : Six) :
    p.motion.returns 6 ∧ Fintype.card p.Label = p.total ∧
    p.motion.count 1 id = p.enabled := by
  refine ⟨?_,?_,?_⟩
  · unfold motion
    apply join_returns
    · apply repeat_returns; unfold returns; decide
    apply join_returns
    · apply repeat_returns; unfold returns; decide
    apply join_returns <;> apply repeat_returns <;> unfold returns <;> decide
  · simp [Label,total,good,bad,Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.add_assoc]
  · have b : sparse.count 1 id = 1 := by decide
    have c : dense.count 1 id = 5 := by decide
    have d : pair.count 1 id = 1 := by decide
    have e : (waitAt false).count 1 id = 0 := by decide
    simp [motion,join_count,repeat_count,b,c,d,e,enabled,Nat.mul_comm,Nat.add_assoc]

theorem Five.distribution (p : Five) (w : ℕ → ℕ) :
    p.motion.count 5 w = p.blocks * (5*w 1) + (p.fixed*w 5 + p.idle*w 0) := by
  obtain ⟨b,_,_,_,e,f,_⟩ := block_counts w
  rw [motion,join_count,join_count,repeat_count,repeat_count,repeat_count,b,e,f]

theorem Six.distribution (p : Six) (w : ℕ → ℕ) :
    p.motion.count 6 w = p.one * (6*w 1) +
      (p.many * (6*w 5) + (p.pairs * (2*w 3) + p.idle*w 0)) := by
  obtain ⟨_,s,d,a,_,_,g⟩ := block_counts w
  simp only [motion,join_count,repeat_count,s,d,a,g]

theorem Five.performance (p : Five) :
    p.motion.count 5 miss = p.idle ∧ p.motion.count 5 (full 5) = p.fixed := by
  simp [distribution,miss,full]

theorem Six.performance (p : Six) :
    p.motion.count 6 miss = p.bad ∧ ∀ x, p.motion.hits 6 x ≠ 6 := by
  constructor
  · simp [distribution,miss,bad,Nat.mul_comm]
  · apply turnover; simp [distribution,full]

end Distinctions.Observer.EncounterCycle
