module

public import Distinctions.Observer.DeadlineThree

@[expose] public section

/-!
# A last block with all credit on one side

A station with no remaining credit must be perfect. Its partner
must use a code that fails somewhere under either law. Even a code
perfect only for the counterfactual law would allow both flags under
the actual law, exposing the station with no credit to a second-job
error.
-/

namespace Distinctions.Observer.Deadline
open Scheduled

def lastCode : Strategy [true] → Code
  | .step c _ => c.first

theorem paying_zero {A B : Strategy [true]} {a b : Bool} (h : Safe A B a b 0 2) :
    ¬ Fallible (lastCode A) a := by
  cases A with | step c f =>
  cases B with | step e g =>
  rw [Safe] at h
  change ¬ Fallible c.first a
  rintro ⟨u,hu⟩
  let k : Job := (false,.clean)
  have hz := (h (u,k) (k,k)).1
  simp only [side,block,hu] at hz
  omega

/-- The flag alphabet of a perfect code is independent of the law. -/
theorem flags_under {c : Code} {z : Bool} (h : ¬ Fallible c z) (a r : Bool) :
    ∃ u, (useCode c a u).seen.flag = r := by
  obtain ⟨⟨x,f⟩,hx⟩ := both_flags h true
  have he : (c.write x).1 = (c.write x).2 := by
    exact (of_decide_eq_true hx).1
  have apart (g : Fault) :
      expose z (c.write x) g ≠ expose z (c.write (!x)) g := by
    have good (y : Bool) : c.read (expose z (c.write y) g) = y := by
      by_contra hn
      exact h ⟨(y,g),by simp [useCode,hn]⟩
    intro ha
    have ht := good x
    rw [ha,good] at ht
    cases x <;> contradiction
  have hf := apart .right
  have hg := apart .left
  simp only [expose,ne_eq,Prod.mk.injEq,and_true,true_and,he] at hf hg
  have unique_other {i j k : Bool} (h : i ≠ j) (h' : i ≠ k) : j = k := by
    revert h h'
    cases i <;> cases j <;> cases k <;> decide
  have hw : ∀ b : Bool, ∃ y, c.write y = (b,b) := by
    intro b
    by_cases hb : (c.write x).2 = b
    · exact ⟨x,Prod.ext (he.trans hb) hb⟩
    · exact ⟨!x,Prod.ext (unique_other hf hb) (unique_other hg hb)⟩
  obtain ⟨y,hy⟩ := hw (!a)
  cases r
  · exact ⟨(y,.clean),by cases a <;> simp [useCode,expose,hy]⟩
  · cases a
    · exact ⟨(y,.right),by simp [useCode,expose,hy]⟩
    · exact ⟨(y,.left),by simp [useCode,expose,hy]⟩

theorem paying_two {A B : Strategy [true]} {a b : Bool} (h : Safe A B a b 2 0)
    (z : Bool) : Fallible (lastCode A) z := by
  cases A with | step c f =>
  cases B with | step e g =>
  change Fallible c.first z
  by_contra bad
  let v : Job := (false,.clean)
  obtain ⟨t,j,hj⟩ := no_common (second e b v)
  obtain ⟨u,hu⟩ := flags_under bad a (b ^^ t)
  have ht : (b ^^ (b ^^ t)) = t := by cases b <;> cases t <;> rfl
  rw [Safe] at h
  have hb := (h (u,v) (v,j)).2.1
  unfold second at hj
  simp only [side,block,visit,firstFlag,if_true,hu,ht,hj] at hb
  omega

end Distinctions.Observer.Deadline
