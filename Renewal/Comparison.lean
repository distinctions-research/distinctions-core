module

public import Fifteen

@[expose] public section

/-!
# The effect of comparing two unbounded histories

A legal triangle permits replacing one letter by two. No relation
between the order of different customers' effects is postulated.
-/
namespace Mistake
open EffectPower
variable {S : Type} (d : Rule S)

theorem Rule.base_row {u : V} (a : Base u) (v : V) (b : Root v) :
    d.op u v = power d.unit d.minus (dot u v) := by
  refine generate (P:=fun w => d.op u w = power d.unit d.minus (dot u w))
    (fun _ r => d.base_table a r) ?_ ?_ v b
  · intro t r ih
    rw [dot_negR]
    apply (d.invertible.opposite _).unique
    rw [← ih]
    exact (d.revR u t (base_root a) r).forward
  · intro i j ri rj r ij jj
    rw [d.splitR u i j (base_root a) ri rj r,ij,jj,dot_addR,d.invertible.add]

theorem Rule.root_table {u v : V} (a : Root u) (b : Root v) :
    d.op u v = power d.unit d.minus (dot u v) := by
  refine generate (P:=fun w => d.op w v = power d.unit d.minus (dot w v))
    (fun _ r => d.base_row r v b) ?_ ?_ u a
  · intro t r ih
    rw [dot_neg]
    apply (d.invertible.opposite _).unique
    rw [← ih]
    exact (d.revL t v r b).forward
  · intro i j ri rj r ij jj
    rw [d.splitL i j v ri rj b r,ij,jj,dot_add,d.invertible.add]

def net : List V → V
  | [] => Mistake.zero
  | u::us => plus u (net us)

def Valid (a : List V) := ∀ u ∈ a, Root u

structure Histories (r : Rule S) where
  play : List V → List V → S → S
  emptyL : ∀ b, Valid b → play [] b = id
  emptyR : ∀ u, Root u → play [u] [] = id
  consL : ∀ u a b, Root u → Valid a → Valid b →
    play (u::a) b = play [u] b ⋄ play a b
  consR : ∀ u v b, Root u → Root v → Valid b →
    play [u] (v::b) = r.op u v ⋄ play [u] b

namespace Histories
variable {d} (h : Histories d)
theorem tail {u : V} {a : List V} (r : Valid (u::a)) : Valid a :=
  fun v hv => r v (List.mem_cons_of_mem u hv)
theorem head {u : V} {a : List V} (r : Valid (u::a)) : Root u :=
  r u (by simp)

theorem row {u : V} {b : List V} (ru : Root u) (rb : Valid b) :
    h.play [u] b = power d.unit d.minus (dot u (net b)) := by
  induction b with
  | nil => simp [h.emptyR u ru,net,Mistake.zero,dot,EffectPower.zero]
  | cons v b ih =>
    rw [h.consR u v b ru (head rb) (tail rb), d.root_table ru (head rb),
      ih (tail rb),net,dot_addR,d.invertible.add]

theorem comparison {a b : List V} (ra : Valid a) (rb : Valid b) :
    h.play a b = power d.unit d.minus (dot (net a) (net b)) := by
  induction a with
  | nil => simp [h.emptyL b rb,net,Mistake.zero,dot,EffectPower.zero]
  | cons u a ih =>
    rw [h.consL u a b (head ra) (tail ra) rb,h.row (head ra) rb,ih (tail ra),
      net,dot_add,d.invertible.add]

theorem symmetric {a b : List V} (ra : Valid a) (rb : Valid b) :
    h.play a b = h.play b a := by
  rw [h.comparison ra rb,h.comparison rb ra,dot_comm]

theorem commute {a b p q : List V} (ra : Valid a) (rb : Valid b)
    (rp : Valid p) (rq : Valid q) :
    h.play a b ⋄ h.play p q = h.play p q ⋄ h.play a b := by
  rw [h.comparison ra rb,h.comparison rp rq,← d.invertible.add,
    ← d.invertible.add,Int.add_comm]
end Histories

theorem Rule.generator_unique {p q : S → S}
    (law : ∀ u v, Root u → Root v → d.op u v = power p q (dot u v)) :
    d.unit = p ∧ d.minus = q :=
  ⟨law c (neg x) (by decide) (by decide),law c x (by decide) (by decide)⟩

end Mistake
