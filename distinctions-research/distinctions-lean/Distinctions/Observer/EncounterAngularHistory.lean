module

public import Distinctions.Observer.EncounterAngularPair

@[expose] public section

/-!
# Reuse with a sequence of unrelated partners

A word of signs records the local contributions requested on one
route, with its spin and angular record traveling together. No
assumption connects successive signs. Pulling out the product of
the phases leaves the ordinary repeated conversion.
-/

noncomputable section
namespace Distinctions.Observer.EncounterAngular
open Matrix

def ready (s : Arm) : Arm := (s.1,0,s.2.2.1,0)

theorem complement {s : Arm} (h : s ∈ support) :
    ready (move s) = move (s - ready s) := by
  obtain ⟨⟨a,b,c,d⟩,rfl⟩ := h
  have hs : pack (a,b,c,d) - ready (pack (a,b,c,d)) = pack (0,b,0,d) := by
    simp [ready,pack]
  rw [hs,inside,inside]
  simp [ready,pack]

theorem orthogonal (s t : Arm) : form (project s) t = form s (project t) := by
  obtain ⟨a,b,c,m⟩ := s
  obtain ⟨d,e,f,n⟩ := t
  simp only [form,project,take,pack,LinearMap.coe_mk,AddHom.coe_mk,
    scalar,conjTranspose_smul,conjTranspose_one,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,trace_smul,smul_eq_mul,read,StarMul.star_mul,scale_real,
    trace_conjTranspose]
  ring

theorem live_iff (s : Arm) : s ∈ support ↔ project s = s := by
  exact ⟨fixes,fun h => ⟨take s,h⟩⟩

def itinerary (signs : List Bool) (s : Arm) : Arm :=
  signs.foldr (fun b x => signed b x) s

theorem retained (n : ℕ) {s : Arm} (h : s ∈ support) : move^[n] s ∈ support := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact remains ih

theorem repeated (signs : List Bool) {s : Arm} (h : s ∈ support) :
    itinerary signs s = (signs.map phase).prod • move^[signs.length] s := by
  induction signs with
  | nil => simp [itinerary]
  | cons b bs ih =>
    have hr : move^[bs.length] s ∈ support :=
      retained _ h
    have hp : itinerary bs s ∈ support := by rw [ih]; exact support.smul_mem _ hr
    change signed b (itinerary bs s) = _
    rw [signed,two_visits _ hp,ih,map_smul,List.map_cons,List.prod_cons,
      List.length_cons,Function.iterate_succ_apply',MulAction.mul_smul]

theorem recover (signs : List Bool) {s : Arm} (h : s ∈ support) (n : ℕ)
    (hn : signs.length = 2*n) : itinerary signs s = (signs.map phase).prod • s := by
  have ht : ∀ k : ℕ, move^[2*k] s = s := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2*(k+1)=2*k+2 by omega,Function.iterate_succ_apply',
        Function.iterate_succ_apply',exchange_twice,ih]
  rw [repeated signs h,hn,ht]

end Distinctions.Observer.EncounterAngular
