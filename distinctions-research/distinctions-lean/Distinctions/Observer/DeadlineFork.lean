module

public import Distinctions.Observer.DeadlineThree

@[expose] public section

/-!
# Two continuations of the same local observations

Suppose at most one error is possible in the block. Force a mistake
at the partner station, then change partners and force the mistake
at home. The two local observations stay fixed. In the second run
the new partner can set either final law without disturbing them.
-/

namespace Distinctions.Observer.Deadline
open Scheduled

def Sole (c e : Local) (a b : Bool) : Prop :=
  ∀ u v, (side true c e a b u v).errors + (side true e c b a v u).errors ≤ 1

private theorem forced {c e : Local} {a b : Bool} (h : Sole c e a b)
    {u v i : Job} (hi : (useCode (second c a u) (a ^^ signal e b v) i).errors = 1) :
    (∀ j, (side true c e a b (u,i) (v,j)).errors = 1) ∧
      ¬ Fallible (second e b v) (b ^^ signal c a u) := by
  have cost (j : Job) := h (u,i) (v,j)
  unfold second signal at hi
  simp only [side,block,visit,firstFlag,if_true,hi] at cost ⊢
  constructor
  · intro j
    have := cost j
    omega
  · rintro ⟨j,hj⟩
    unfold second signal at hj
    have := cost j
    omega

theorem fork {c e d : Local} {a b z : Bool} (hc : ¬ Fallible c.first a)
    (he : ¬ Fallible e.first b) (h : Sole c e a b) (g : Sole c d a z) :
    ∃ (u v : PairJob), (side true d c z a v u).errors = 1 ∧
      ∀ t : Bool, ∃ i j : PairJob, (side true c e a b i j).errors = 1 ∧
        (side true c e a b i j).packet.start = (side true c d a z u v).packet.start ∧
        (side true c e a b i j).packet.finish = (side true c d a z u v).packet.finish ∧
        moved a (side true c e a b i j).packet = t := by
  let v : Job := (false,.clean)
  obtain ⟨r,j,hj⟩ := no_common (second d z v)
  obtain ⟨u,hu⟩ := both_flags hc (z ^^ r)
  have hz : (z ^^ signal c a u) = r := by
    unfold signal
    rw [hu]
    cases z <;> cases r <;> rfl
  rw [← hz] at hj
  have gd : Sole d c z a := fun v u => by rw [Nat.add_comm]; exact g u v
  obtain ⟨err,pc⟩ := forced gd hj
  obtain ⟨i,i',obs,hi'⟩ := two_laws pc
  obtain ⟨v',hv'⟩ := both_flags he (!(signal d z v))
  have flip : (a ^^ signal e b v') = !(a ^^ signal d z v) := by
    change signal e b v' = _ at hv'
    rw [hv']
    cases a <;> cases signal d z v <;> rfl
  rw [← flip] at obs hi'
  obtain ⟨err',pe⟩ := forced h hi'
  refine ⟨(u,i),(v,j),err i,?_⟩
  intro t
  obtain ⟨j',last⟩ := both_flags pe ((a ^^ signal e b v') ^^ t)
  refine ⟨(u,i'),(v',j'),err' j',rfl,obs.symm,?_⟩
  change ((a ^^ signal e b v') ^^
    (useCode (second e b v') (b ^^ signal c a u) j').seen.flag) = t
  rw [last]
  cases a ^^ signal e b v' <;> cases t <;> rfl

end Distinctions.Observer.Deadline
