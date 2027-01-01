module

public import Distinctions.Observer.DeadlineBit
public import Distinctions.Observer.DeadlineFork

@[expose] public section

/-!
# Letting an oracle choose the report

Each block starts with the local strategy, its current law and both
credits. The other station and its law can be chosen afresh. After
the block an oracle can see both actual jobs and errors, then choose
any packet that preserves the receiver's two local observations.
The actual remote flags still determine the next law.

The binary restriction, when used, is on the number of continuations
of the receiver. It does not restrict the oracle's observations.
-/

namespace Distinctions.Observer.Deadline

def Allowed : {ds : List Bool} → Strategy ds → Bool → ℕ → ℕ → Prop
  | [], _, _, _, _ => True
  | d :: _, .step c f, a, x, y => ∃ (e : Local) (b : Bool), ∀ u v : PairJob,
    let l := side d c e a b u v
    let r := side d e c b a v u
    l.errors ≤ x ∧ r.errors ≤ y ∧
      ∃ P : Packet, P.start = l.packet.start ∧ P.finish = l.packet.finish ∧
        Allowed (f P) (moved a l.packet) (x-l.errors) (y-r.errors)

theorem Safe.allowed {ds : List Bool} {A B : Strategy ds} {a b : Bool} {x y : ℕ}
    (h : Safe A B a b x y) : Allowed A a x y := by
  induction ds generalizing x y a b with
  | nil => cases A; trivial
  | cons d ds ih =>
    cases A with | step c f =>
    cases B with | step e g =>
    rw [Safe] at h
    rw [Allowed]
    refine ⟨e,b,?_⟩
    intro u v
    obtain ⟨hx,hy,hr⟩ := h u v
    exact ⟨hx,hy,_,rfl,rfl,ih hr⟩

theorem Allowed.lower {ds : List Bool} {A : Strategy ds} {a : Bool} {x y : ℕ}
    (h : Allowed A a x y) : 2*gaps ds ≤ potential x y := by
  induction ds generalizing x y a with
  | nil => simp [gaps]
  | cons d ds ih =>
    cases A with | step c f =>
    rw [Allowed] at h
    obtain ⟨e,b,h⟩ := h
    rw [gaps]
    cases d
    · let u : PairJob := ((false,.clean),(false,.clean))
      obtain ⟨_,_,_,_,_,hr⟩ := h u u
      have ht := ih hr
      simp only [Bool.false_eq_true,if_false,Nat.zero_add]
      unfold potential at *
      omega
    · obtain ⟨u,v,hc⟩ := charge c e a b x y
      obtain ⟨hx,hy,_,_,_,hr⟩ := h u v
      have ht := ih hr
      dsimp only at hc
      simp only [if_true]
      unfold potential at *
      omega

private theorem sole_perfect {c e : Local} {a b : Bool} (h : Sole c e a b) :
    ¬ Fallible c.first a := by
  rintro ⟨u,hu⟩
  by_cases he : Fallible e.first b
  · obtain ⟨v,hv⟩ := he
    have hs := h (u,(false,.clean)) (v,(false,.clean))
    simp only [side,block,hu,hv] at hs
    omega
  · obtain ⟨i,j,hf⟩ := force_next c e a b u he
    rw [hu] at hf
    change (side true c e a b (u,i) (j,(false,.clean))).errors = 1 + 1 at hf
    have hs := h (u,i) (j,(false,.clean))
    omega

theorem perfect_first {c e : Local} {a b : Bool} (h : Sole c e a b) :
    ¬ Fallible c.first a ∧ ¬ Fallible e.first b := by
  have h' : Sole e c b a := fun v u => by rw [Nat.add_comm]; exact h u v
  exact ⟨sole_perfect h,sole_perfect h'⟩

end Distinctions.Observer.Deadline
