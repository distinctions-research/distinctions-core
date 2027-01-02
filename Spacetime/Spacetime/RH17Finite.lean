module

public import Std

@[expose] public section

/-! Exact finite annihilation for a signed functional tested against
reciprocal pencils 1/(1+l x). No measure or integral library needed. -/
namespace ReturnHome17.Finite
open Lean.Grind
set_option maxHeartbeats 1000000

structure Test (D K : Type) [Field K] where
  x : D → K
  g : K → D → K
  value : (D → K) → K
  sub : ∀ f h, value (fun t => f t - h t) = value f - value h
  mul : ∀ (l : K) f, value (fun t => l * f t) = l * value f

variable {D K : Type} [Field K] (m : Test D K)

def roots (x : K) : List K → K
  | [] => 1
  | a :: as => (x-a)*roots x as

def factors (t : D) : List K → K
  | [] => 1
  | a :: as => m.g a t*factors t as

def sample (r l : List K) (t : D) := roots (m.x t) r * factors m t l

def works (a : K) : Prop :=
  (∀ t, (1+a*m.x t)*m.g a t=1) ∧ m.value (m.g a)=0

theorem constant_peel (x a b u v : K) (ha : (1+a*x)*u=1) (hb : (1+b*x)*v=1) :
    (b-a)*u*v=b*v-a*u := by
  calc
    _ = b*((1+a*x)*u)*v-a*((1+b*x)*v)*u := by grind
    _ = _ := by rw [ha,hb]; grind

theorem linear_peel (x a b u v c : K) (ha : (1+a*x)*u=1) (hb : (1+b*x)*v=1) :
    (b-a)*(x-c)*u*v=(1+a*c)*u-(1+b*c)*v := by
  calc
    _ = (1+a*c)*u*((1+b*x)*v)-(1+b*c)*v*((1+a*x)*u) := by grind
    _ = _ := by rw [ha,hb]; grind

theorem annihilate (a b c d : K) (hab : a ≠ b) (f h k : D → K)
    (hf : m.value f=0) (hh : m.value h=0)
    (e : ∀ t, (b-a)*k t=c*f t-d*h t) : m.value k=0 := by
  have he : (fun t => (b-a)*k t)=(fun t => c*f t-d*h t) := funext e
  have v := congrArg m.value he
  rw [m.mul,m.sub,m.mul,m.mul,hf,hh] at v
  grind

theorem finite_test (tail : List K) (a : K) (r : List K)
    (len : r.length ≤ tail.length) (nd : (a :: tail).Nodup)
    (all : ∀ j ∈ (a :: tail), works m j) :
    m.value (sample m r (a :: tail))=0 := by
  induction tail generalizing a r with
  | nil =>
    have hr : r=[] := by cases r <;> simp_all
    have f : sample m [] [a]=m.g a := by
      funext t
      simp only [sample, roots, factors]
      grind
    rw [hr,f]
    exact (all a (by simp)).2
  | cons b tail ih =>
    have ab : a ≠ b := by
      have u := (List.nodup_cons.mp nd).1
      intro e
      exact u (by simp [e])
    have na : (a :: tail).Nodup :=
      List.nodup_cons.mpr ⟨fun p => (List.nodup_cons.mp nd).1
        (List.mem_cons_of_mem _ p), (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2⟩
    have nb := (List.nodup_cons.mp nd).2
    have wa : ∀ j ∈ (a :: tail), works m j := by
      intro j hj
      apply all
      simp only [List.mem_cons] at *
      exact hj.imp_right Or.inr
    have wb : ∀ j ∈ (b :: tail), works m j := by
      intro j hj
      exact all j (List.mem_cons_of_mem _ hj)
    have u := (wa a (by simp)).1
    have v := (wb b (by simp)).1
    cases r with
    | nil =>
      have fa := ih a [] (by simp) na wa
      have fb := ih b [] (by simp) nb wb
      refine annihilate m a b b a ab _ _ _ fb fa ?_
      intro t
      have e := constant_peel _ _ _ _ _ (u t) (v t)
      simp only [sample,roots,factors]
      calc
        _ = ((b-a)*m.g a t*m.g b t)*factors m t tail := by grind
        _ = _ := by rw [e]; grind
    | cons c r =>
      have ll : r.length ≤ tail.length := by simpa using len
      have fa := ih a r ll na wa
      have fb := ih b r ll nb wb
      refine annihilate m a b (1+a*c) (1+b*c) ab _ _ _ fa fb ?_
      intro t
      have e := linear_peel _ _ _ _ _ c (u t) (v t)
      simp only [sample,roots,factors]
      calc
        _ = ((b-a)*(m.x t-c)*m.g a t*m.g b t)*
               (roots (m.x t) r*factors m t tail) := by grind
        _ = _ := by rw [e]; grind

theorem witnessed (tail : List K) (a : K) (r : List K)
    (len : r.length ≤ tail.length) (nd : (a :: tail).Nodup)
    (ok : ∀ j ∈ (a :: tail), ∀ t, (1+j*m.x t)*m.g j t=1)
    (w : m.value (sample m r (a :: tail)) ≠ 0) :
    ∃ j ∈ (a :: tail), m.value (m.g j) ≠ 0 := by
  apply Classical.byContradiction
  intro contra
  apply w
  apply finite_test m tail a r len nd
  intro j hj
  exact ⟨ok j hj, Classical.byContradiction (fun e => contra ⟨j,hj,e⟩)⟩
#print axioms constant_peel
#print axioms linear_peel
#print axioms annihilate
#print axioms finite_test
#print axioms witnessed
end ReturnHome17.Finite
