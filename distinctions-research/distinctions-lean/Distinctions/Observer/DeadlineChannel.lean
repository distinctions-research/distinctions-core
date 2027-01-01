module

public import Distinctions.Observer.DeadlineOracle
public import Distinctions.Observer.DeadlineLast

@[expose] public section

/-!
# One recoded bit still fails in six visits

At fixed local observations, make the first station pay and vary
its next law. To answer perfectly it needs two different continuations.
Now make the other station pay. A binary channel has to reuse one of
those continuations. Repeat the argument on the second pair of jobs.
The last pair then requires the same code both to be perfect and to
suppress the very flag a perfect code can always emit.
-/

namespace Distinctions.Observer.Deadline

theorem unique_law {c : Code} {a b : Bool} (ha : ¬ Fallible c a)
    (hb : ¬ Fallible c b) : a = b := by
  obtain ⟨z,hz⟩ := no_common c
  have h₁ : a ≠ z := fun h => ha (h.symm ▸ hz)
  have h₂ : b ≠ z := fun h => hb (h.symm ▸ hz)
  cases a <;> cases b <;> cases z <;> simp_all

variable {ds : List Bool} {c : Local} {f : Packet → Strategy ds}
    {a b : Bool} {x y r s : ℕ}

/-- At equality, the first block can use only one mistake. -/
theorem squeeze {e : Local}
    (h : ∀ u v : PairJob,
      let l := side true c e a b u v
      let k := side true e c b a v u
      l.errors ≤ x ∧ k.errors ≤ y ∧ ∃ P : Packet,
        P.start = l.packet.start ∧ P.finish = l.packet.finish ∧
        Allowed (f P) (moved a l.packet) (x-l.errors) (y-k.errors))
    (hc : 2*gaps ds + 2 = potential x y) (hb : x ≤ y+1 ∧ y ≤ x+1) : Sole c e a b := by
  intro u v
  obtain ⟨_,_,_,_,_,hh⟩ := h u v
  have ht := hh.lower
  unfold potential at hc ht
  omega

/-- Only the receiving station has a common law, tree and binary
channel. The partner's code and law can be entirely different. -/
theorem reuse {A : Strategy (true::ds)}
    (h : Allowed A a x y) (g : Allowed A a r s) (bit : OneBit A)
    (hc : 2*gaps ds + 2 = potential x y) (hb : x ≤ y+1 ∧ y ≤ x+1)
    (gc : 2*gaps ds + 2 = potential r s) (gb : r ≤ s+1 ∧ s ≤ r+1)
    (read : Strategy ds → Code)
    (perfect : ∀ {X : Strategy ds} {u}, Allowed X u (x-1) y → ¬ Fallible (read X) u) :
    ∃ (X : Strategy ds) (u w : Bool), OneBit X ∧
      Allowed X u (x-1) y ∧ Allowed X w r (s-1) := by
  cases A with | step c f =>
  rw [Allowed] at h g
  obtain ⟨e,b,H⟩ := h
  obtain ⟨d,z,G⟩ := g
  have hl := squeeze H hc hb
  have hr := squeeze G gc gb
  obtain ⟨h₁,h₂⟩ := perfect_first hl
  obtain ⟨i,j,err,hist⟩ := fork h₁ h₂ hl hr
  have hz : (side true c d a z i j).errors = 0 := by have := hr i j; omega
  obtain ⟨_,_,R,rs,rt,last⟩ := G i j
  rw [hz,err,Nat.sub_zero] at last
  have both (t : Bool) : ∃ P : Packet,
      P.start = R.start ∧ P.finish = R.finish ∧ Allowed (f P) t (x-1) y := by
    obtain ⟨u,v,hu,st,fi,ht⟩ := hist t
    have hv : (side true e c b a v u).errors = 0 := by have := hl u v; omega
    obtain ⟨_,_,P,ps,pt,hh⟩ := H u v
    rw [hu,hv,Nat.sub_zero,ht] at hh
    exact ⟨P,ps.trans (st.trans rs.symm),pt.trans (fi.trans rt.symm),hh⟩
  obtain ⟨P,ps,pt,left⟩ := both false
  obtain ⟨Q,qs,qt,right⟩ := both true
  have ne : f P ≠ f Q := by
    intro heq
    rw [heq] at left
    exact Bool.false_ne_true (unique_law (perfect left) (perfect right))
  rcases Binary.cover (bit.1 rfl) P Q R ps pt qs qt ne with hP|hQ
  · rw [hP] at last
    exact ⟨_,_,_,bit.2 P,left,last⟩
  · rw [hQ] at last
    exact ⟨_,_,_,bit.2 Q,right,last⟩

theorem middle {X : Strategy [true,true]} (h : Allowed X a x y)
    (hx : x ≤ 2) (hy : y ≤ 2) (hs : x+y = 3) : ¬ Fallible (nextCode X) a := by
  cases X with | step c f =>
  rw [Allowed] at h
  obtain ⟨_,_,hg⟩ := h
  exact (perfect_first (squeeze hg
    (by unfold potential; rw [show gaps [true] = 1 by rfl]; omega) (by omega))).1

theorem Allowed.last {X : Strategy [true]} (h : Allowed X a x y) :
    ∃ (Y : Strategy [true]) (z : Bool), Safe X Y a z x y := by
  cases X with | step c f =>
  rw [Allowed] at h
  obtain ⟨e,z,hg⟩ := h
  refine ⟨.step e (fun _ => .stop),z,?_⟩
  rw [Safe]
  intro u v
  exact ⟨(hg u v).1,(hg u v).2.1,by rw [Safe]; trivial⟩

/-- The oracle may select a bit using the entire realized block. -/
theorem no_binary {A : Strategy [true,true,true]}
    (h : Allowed A a 2 2) (bit : OneBit A) : False := by
  obtain ⟨X,u,w,hX,hY,hZ⟩ :=
    reuse h h bit (by decide) (by decide) (by decide) (by decide) nextCode
      (fun hh => middle hh (by decide) (by decide) (by decide))
  have eq : u = w := unique_law (middle hY (by decide) (by decide) (by decide))
    (middle hZ (by decide) (by decide) (by decide))
  subst w
  have last : ∀ {Y : Strategy [true]} {z}, Allowed Y z 0 2 → ¬ Fallible (lastCode Y) z := by
    intro Y z hh
    obtain ⟨_,_,hv⟩ := hh.last
    exact paying_zero hv
  obtain ⟨_,_,_,_,hf,hg⟩ :=
    reuse hY hZ hX (by decide) (by decide) (by decide) (by decide) lastCode last
  obtain ⟨_,_,hc⟩ := hg.last
  exact last hf (paying_two hc _)

/-- Even a helper with access to the realized jobs cannot do better
than the distributed restart schedule with current flags. -/
theorem binary_cap (a : Bool) :
    IsLeast {m : ℕ | ∃ A : Strategy [true,true,true],
      OneBit A ∧ Allowed A a m m} 3 := by
  constructor
  · obtain ⟨A,B,ha,_,h⟩ := (three_fresh a false).1
    exact ⟨A,ha.oneBit,h.allowed⟩
  · rintro m ⟨A,hA,h⟩
    have ht := h.lower
    have hl : 2 ≤ m := by simp [potential,gaps] at ht; omega
    by_cases hm : 3 ≤ m
    · exact hm
    have h2 : m = 2 := by omega
    subst m
    exact False.elim (no_binary h hA)

/-- On the same six visits, a single binary report is strictly
weaker than delivery of the two flags, even with the oracle. -/
theorem separation (a b : Bool) :
    IsLeast {m : ℕ | ∃ A B : Strategy [true,true,true], Safe A B a b m m} 2 ∧
    IsLeast {m : ℕ | ∃ A : Strategy [true,true,true], OneBit A ∧ Allowed A a m m} 3 :=
  ⟨known _ a b,binary_cap a⟩

end Distinctions.Observer.Deadline
