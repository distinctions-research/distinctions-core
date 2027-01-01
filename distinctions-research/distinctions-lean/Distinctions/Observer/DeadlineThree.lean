module

public import Distinctions.Observer.DeadlinePressure
public import Distinctions.Observer.DeadlineCollision

@[expose] public section

/-!
# Three isolated losses can require the late flag

Six visits, missed edges one, three and five. With cap two both
stations must be perfect on visit one. If either makes an error on
visit two, both must again be perfect on visit three. Arrange two
histories with that obligation and the same local information, but
opposite hidden laws. Only one station needs to discard the late
flag for the contradiction.
-/

namespace Distinctions.Observer.Deadline
open Scheduled

variable {c e : Local} {f g : Packet → Strategy [true,true]} {a b : Bool}

def signal (c : Local) (a : Bool) (u : Job) := (useCode c.first a u).seen.flag

def second (c : Local) (a : Bool) (u : Job) := c.later (useCode c.first a u).seen

private theorem charges (c e : Local) (a b : Bool) (u v i j : Job)
    (hu : (useCode (second c a u) (a ^^ signal e b v) i).errors = 1) :
    1 ≤ (side true c e a b (u,i) (v,j)).errors := by
  unfold second signal at hu
  simp only [side,block,visit,firstFlag,if_true,hu]
  omega

private theorem separate
    (h : Safe (.step (d := true) c f) (.step (d := true) e g) a b 2 2)
    (u v : Job) :
    ¬ (Fallible (second c a u) (a ^^ signal e b v) ∧
       Fallible (second e b v) (b ^^ signal c a u)) := by
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  have := singles h (u,i) (v,j)
  have hl := charges c e a b u v i j hi
  have hr := charges e c b a v u j i hj
  omega

/-- Even if the second station keeps its late flag, the first one
cannot always forget its own incoming late flag. -/
theorem needs_late
    (h : Safe (.step (d := true) c f) (.step (d := true) e g) a b 2 2)
    (hf : Fresh (.step (d := true) c f)) : False := by
  obtain ⟨hc,he⟩ := pressure h (by decide) (by decide)
  let v : Job := (false,.clean)
  obtain ⟨z,j,hj⟩ := no_common (second e b v)
  obtain ⟨u,hu⟩ := both_flags hc (b ^^ z)
  have hz : (b ^^ signal c a u) = z := by
    unfold signal
    rw [hu]
    cases b <;> cases z <;> rfl
  rw [← hz] at hj
  have pc : ¬ Fallible (second c a u) (a ^^ signal e b v) :=
    fun bad => separate h u v ⟨bad,j,hj⟩
  obtain ⟨i,i',obs,hi'⟩ := two_laws pc
  obtain ⟨v',hv'⟩ := both_flags he (!(signal e b v))
  have flip : (a ^^ signal e b v') = !(a ^^ signal e b v) := by
    change signal e b v' = _ at hv'
    rw [hv']
    cases a <;> cases signal e b v <;> rfl
  rw [← flip] at obs hi'
  have pe : ¬ Fallible (second e b v') (b ^^ signal c a u) :=
    fun bad => separate h u v' ⟨⟨i',hi'⟩,bad⟩
  obtain ⟨j',last⟩ := both_flags pe (useCode (second e b v) (b ^^ signal c a u) j).seen.flag
  let p := (side true c e a b (u,i) (v,j)).packet
  let q := (side true c e a b (u,i') (v',j')).packet
  have same : mask true p = mask true q := by
    unfold second signal at obs last
    simp only [mask,p,q,side,block,visit,firstFlag,if_true,obs,last]
  have laws : moved a q = !(moved a p) := by
    unfold second signal at last
    unfold signal at hv'
    simp only [moved,p,q,side,block,visit,firstFlag,if_true,last,hv']
    cases a <;> simp
  have left : ¬ Fallible (nextCode (f p)) (moved a p) :=
    third h (u,i) (v,j) (by have := charges e c b a v u j i hj; omega)
  have right : ¬ Fallible (nextCode (f q)) (moved a q) :=
    third h (u,i') (v',j') (by have := charges c e a b u v' i' j' hi'; omega)
  rw [laws,hf.1 q,← same,← hf.1 p] at right
  obtain ⟨z,hz⟩ := no_common (nextCode (f p))
  by_cases hza : z = moved a p
  · exact left (hza ▸ hz)
  · have hzb : z = !moved a p := by
      generalize moved a p = t at *
      cases z <;> cases t <;> simp_all only [ne_eq,not_true_eq_false,Bool.not_true,Bool.not_false]
    exact right (hzb ▸ hz)

/-- Three isolated missed reports with current flags only. -/
theorem three_fresh (a b : Bool) :
    IsLeast {m : ℕ | ∃ A B : Strategy [true,true,true],
      Fresh A ∧ Fresh B ∧ Safe A B a b m m} 3 := by
  constructor
  · exact ⟨_,_,fresh _ (some a),fresh _ (some b),fresh_safe _ a b _ _ _ _ rfl rfl
      (by simp [gaps,reserve]) (by simp [gaps,reserve])⟩
  · rintro m ⟨A,B,hA,_,hs⟩
    have ht := lower hs
    have hl : 2 ≤ m := by simp [potential,gaps] at ht; omega
    by_cases hm : 3 ≤ m
    · exact hm
    have h2 : m = 2 := by omega
    subst m
    cases A with | step c f =>
    cases B with | step e g =>
    exact False.elim (needs_late hs hA)

end Distinctions.Observer.Deadline
