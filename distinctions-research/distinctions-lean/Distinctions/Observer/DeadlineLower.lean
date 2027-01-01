module

public import Distinctions.Observer.Deadline

@[expose] public section

/-!
# What a missed edge can cost

A perfect first repair lets the other station see either incoming law
on its next job with unchanged prior information. When both repairers
are perfect, make the one with less slack pay. The converse counts an
adversarial path. Neither controller receives a correctness signal.
-/

namespace Distinctions.Observer.Deadline
open Scheduled

private def cleanJob : Job := (false,.clean)

/-- Keep the first local challenge fixed and choose the remote flag
to exhibit a possible second loss on this side. -/
theorem force_next (c e : Local) (a b : Bool) (u : Job) (he : ¬ Fallible e.first b) :
    ∃ i j : Job, (side true c e a b (u,i) (j,cleanJob)).errors =
      (useCode c.first a u).errors + 1 := by
  obtain ⟨z,i,hi⟩ := no_common (c.later (useCode c.first a u).seen)
  obtain ⟨j,hj⟩ := both_flags he (a ^^ z)
  have hz : (a ^^ (a ^^ z)) = z := by cases a <;> cases z <;> rfl
  exact ⟨i,j,by simp only [side,block,visit,firstFlag,if_true,hj,hz,hi]⟩

private theorem initial (d : Bool) (c e : Local) (a b : Bool) (u v : Job)
    (h : (useCode c.first a u).errors = 1) :
    1 ≤ (side d c e a b (u,cleanJob) (v,cleanJob)).errors := by
  simp only [side,block,h]
  exact Nat.le_add_right _ _

/-- A block forces either a total of two losses or at least one
loss on the side with less slack. -/
theorem charge (c e : Local) (a b : Bool) (x y : ℕ) :
    ∃ u v : PairJob,
      let l := (side true c e a b u v).errors
      let r := (side true e c b a v u).errors
      2 ≤ l+r ∨ (x ≤ y ∧ 1 ≤ l) ∨ (y ≤ x ∧ 1 ≤ r) := by
  by_cases hx : Fallible c.first a
  · obtain ⟨u,hu⟩ := hx
    by_cases hy : Fallible e.first b
    · obtain ⟨v,hv⟩ := hy
      exact ⟨(u,cleanJob),(v,cleanJob),Or.inl (Nat.add_le_add
        (initial true c e a b u v hu) (initial true e c b a v u hv))⟩
    · obtain ⟨i,j,h⟩ := force_next c e a b u hy
      rw [hu] at h
      exact ⟨(u,i),(j,cleanJob),Or.inl (by rw [h]; omega)⟩
  · by_cases hy : Fallible e.first b
    · obtain ⟨v,hv⟩ := hy
      obtain ⟨i,j,h⟩ := force_next e c b a v hx
      rw [hv] at h
      exact ⟨(j,cleanJob),(v,i),Or.inl (by rw [h]; omega)⟩
    · rcases Nat.le_total x y with hxy|hyx
      · obtain ⟨i,j,h⟩ := force_next c e a b cleanJob hy
        exact ⟨(cleanJob,i),(j,cleanJob),Or.inr (Or.inl ⟨hxy,by rw [h]; omega⟩)⟩
      · obtain ⟨i,j,h⟩ := force_next e c b a cleanJob hx
        exact ⟨(j,cleanJob),(cleanJob,i),Or.inr (Or.inr ⟨hyx,by rw [h]; omega⟩)⟩

theorem lower {ds : List Bool} {A B : Strategy ds} {a b : Bool} {x y : ℕ}
    (h : Safe A B a b x y) : 2*gaps ds ≤ potential x y := by
  induction ds generalizing x y a b with
  | nil => simp [gaps]
  | cons d ds ih =>
    cases A with | step c f =>
    cases B with | step e g =>
    rw [Safe] at h
    simp only [gaps]
    cases d
    · obtain ⟨_,_,hr⟩ := h (cleanJob,cleanJob) (cleanJob,cleanJob)
      have ht := ih hr
      simp only [Bool.false_eq_true,if_false,Nat.zero_add]
      unfold potential at *
      omega
    · obtain ⟨u,v,hc⟩ := charge c e a b x y
      obtain ⟨hx,hy,hr⟩ := h u v
      have ht := ih hr
      dsimp only at hc
      simp only [if_true]
      unfold potential at *
      omega

theorem hidden_slack {d : Bool} {ds : List Bool} {A B : Strategy (d::ds)} {x y : ℕ}
    (h : ∀ a b, Safe A B a b x y) :
    1 ≤ x ∧ 1 ≤ y ∧ 2*gaps ds ≤ potential (x-1) (y-1) := by
  cases A with | step c f =>
  cases B with | step e g =>
  obtain ⟨a,u,hu⟩ := no_common c.first
  obtain ⟨b,v,hv⟩ := no_common e.first
  specialize h a b
  rw [Safe] at h
  obtain ⟨hx,hy,hr⟩ := h (u,cleanJob) (v,cleanJob)
  have h₁ := initial d c e a b u v hu
  have h₂ := initial d e c b a v u hv
  have ht := lower hr
  unfold potential at ht ⊢
  omega

theorem hidden_lower {d : Bool} {ds : List Bool} {A B : Strategy (d::ds)} {m : ℕ}
    (h : ∀ a b, Safe A B a b m m) : 1 + cap ds ≤ m := by
  obtain ⟨_,_,ht⟩ := hidden_slack h
  unfold potential at ht
  unfold cap
  omega

end Distinctions.Observer.Deadline
