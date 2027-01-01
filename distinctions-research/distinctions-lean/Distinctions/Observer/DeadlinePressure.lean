module

public import Distinctions.Observer.DeadlineFresh

@[expose] public section

/-!
# When the remaining slack forces a perfect first repair

Suppose a missed block starts with exactly the potential needed for
the remaining misses, and the two caps differ by at most one. A pair
of errors would leave too little potential for the tail. Even one
fallible first repair would permit such a branch.
-/

namespace Distinctions.Observer.Deadline

theorem tight_single {ds : List Bool} {c e : Local} {f g : Packet → Strategy ds}
    {a b : Bool} {x y : ℕ}
    (h : Safe (.step (d := true) c f) (.step (d := true) e g) a b x y)
    (hc : 2*gaps ds + 2 = potential x y) (hb : x ≤ y+1 ∧ y ≤ x+1)
    (u v : PairJob) :
    (side true c e a b u v).errors + (side true e c b a v u).errors ≤ 1 := by
  rw [Safe] at h
  obtain ⟨hx,hy,hr⟩ := h u v
  have ht := lower hr
  unfold potential at hc ht
  omega

private theorem first_perfect {c e : Local} {a b : Bool}
    (h : ∀ u v : PairJob, (side true c e a b u v).errors +
      (side true e c b a v u).errors ≤ 1) : ¬ Fallible c.first a := by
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

theorem pressure {ds : List Bool} {c e : Local} {f g : Packet → Strategy ds}
    {a b : Bool} {x y : ℕ}
    (h : Safe (.step (d := true) c f) (.step (d := true) e g) a b x y)
    (hc : 2*gaps ds + 2 = potential x y) (hb : x ≤ y+1 ∧ y ≤ x+1) :
    ¬ Fallible c.first a ∧ ¬ Fallible e.first b := by
  have hs := tight_single h hc hb
  exact ⟨first_perfect hs,first_perfect (fun v u => by rw [Nat.add_comm]; exact hs u v)⟩

def nextCode : Strategy [true,true] → Code
  | .step c _ => c.first

theorem singles {c e : Local} {f g : Packet → Strategy [true,true]} {a b : Bool}
    (h : Safe (.step (d := true) c f) (.step (d := true) e g) a b 2 2)
    (u v : PairJob) :
    (side true c e a b u v).errors + (side true e c b a v u).errors ≤ 1 :=
  tight_single h (by decide) (by decide) u v

private theorem next_perfect {A B : Strategy [true,true]} {a b : Bool} {x y : ℕ}
    (h : Safe A B a b x y) (hx : x ≤ 2) (hy : y ≤ 2) (hs : x+y = 3) :
    ¬ Fallible (nextCode A) a := by
  cases A with | step c f =>
  cases B with | step e g =>
  have hc : 2*gaps [true] + 2 = potential x y := by
    have hg : gaps [true] = 1 := rfl
    rw [hg,potential]
    omega
  exact (pressure h hc (by omega)).1

/-- With three consecutive two-job blocks and two mistakes per station,
an error in the first block forces a perfect third job. -/
theorem third {c e : Local} {f g : Packet → Strategy [true,true]} {a b : Bool}
    (h : Safe (.step (d := true) c f) (.step (d := true) e g) a b 2 2)
    (u v : PairJob)
    (hl : 1 ≤ (side true c e a b u v).errors + (side true e c b a v u).errors) :
    let p := (side true c e a b u v).packet
    ¬ Fallible (nextCode (f p)) (moved a p) := by
  have hu := singles h u v
  rw [Safe] at h
  obtain ⟨_,_,hr⟩ := h u v
  exact next_perfect hr (by omega) (by omega) (by omega)

end Distinctions.Observer.Deadline
