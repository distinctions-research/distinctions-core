module

public import Distinctions.Observer.DeadlineFresh

@[expose] public section

/-!
# A late law can hide a wrong answer

A perfect code must write different first bits and different second
bits. Thus changing the input complements both bits and preserves
their parity. Reset opposite sites under the two laws to produce the
same received word and the same toggle flag.
-/

namespace Distinctions.Observer.Deadline
open Scheduled

theorem two_laws {c : Code} {a : Bool} (h : ¬ Fallible c a) :
    ∃ u v : Job, (useCode c a u).seen = (useCode c (!a) v).seen ∧
      (useCode c (!a) v).errors = 1 := by
  have good (x : Bool) (f : Fault) : c.read (expose a (c.write x) f) = x := by
    by_contra he
    exact h ⟨(x,f),by simp [useCode,he]⟩
  have apart (x : Bool) (f : Fault) :
      expose a (c.write x) f ≠ expose a (c.write (!x)) f := by
    intro he
    have hx := good x f
    rw [he,good] at hx
    cases x <;> contradiction
  have first (x : Bool) : (c.write (!x)).1 = !(c.write x).1 := by
    have hx := apart x .right
    simp only [expose,Prod.mk.injEq,and_true] at hx
    cases h₀ : (c.write x).1 <;> cases h₁ : (c.write (!x)).1 <;> simp [h₀,h₁] at hx ⊢
  have second (x : Bool) : (c.write (!x)).2 = !(c.write x).2 := by
    have hx := apart x .left
    simp only [expose,Prod.mk.injEq,true_and] at hx
    cases h₀ : (c.write x).2 <;> cases h₁ : (c.write (!x)).2 <;> simp [h₀,h₁] at hx ⊢
  obtain ⟨x,hx⟩ : ∃ x, (c.write x).1 = !a := by
    by_cases he : (c.write false).1 = a
    · exact ⟨!false,by rw [first,he]⟩
    · exact ⟨false,by cases a <;> cases h₀ : (c.write false).1 <;> simp_all⟩
  by_cases hy : (c.write (!x)).2 = a
  · refine ⟨(x,.right),(!x,.left),?_,?_⟩
    · have parity : (c.write (!x)).1 = (c.write (!x)).2 ↔
          (c.write x).1 = (c.write x).2 := by rw [first,second]; simp
      simp only [useCode,expose,hx,hy]
      simp [hx,hy] at parity
      simp [parity]
    · have hh := good x .right
      simp only [expose,hx] at hh
      simp [useCode,expose,hy,hh]
  · have hxy : (c.write x).2 = a := by
      rw [second] at hy
      cases a <;> cases h₀ : (c.write x).2 <;> simp_all
    have hh' := good (!x) .right
    simp only [expose,first,hx,Bool.not_not] at hh'
    have ht := good x .left
    simp only [expose,hxy] at ht
    rw [ht] at hh'
    cases x <;> contradiction

end Distinctions.Observer.Deadline
