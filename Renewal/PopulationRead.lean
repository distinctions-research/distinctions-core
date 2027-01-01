module

public import OneContact

@[expose] public section

/-!
# Which connected components can recover a lifted delivery?

Each site has a two-holder delivery. A local reader sees the same report
three times. A link gives a difference of second coordinates modulo N.
Some sites have a comparison against one specified root. The theorem
tests injectivity on differences. There is no traffic hypothesis here.
-/
namespace Mistake.Readings
variable {I : Type}

def linked (E : I → I → Prop) (i j : I) := E i j ∨ E j i

inductive Reach (E : I → I → Prop) (i : I) : I → Prop where
  | start : Reach E i i
  | step {j k} : Reach E i j → linked E j k → Reach E i k

structure Network (I : Type) where
  edge : I → I → Prop
  inspect : I → Prop
  probe : I → V
  legal : ∀ i, Root (probe i)

namespace Network
variable (G : Network I)

def covered := ∀ i, ∃ j, Reach G.edge i j ∧ G.inspect j ∧ usable (G.probe j) = true

structure Silent (n : Int) (v : I → V) : Prop where
  lattice : ∀ i, L (v i)
  reports : ∀ i, three n (v i)
  links : ∀ i j, G.edge i j → n ∣ (v i).b-(v j).b
  checks : ∀ i, G.inspect i → n ∣ dot (v i) (G.probe i)

def resolves (n : Int) := ∀ v, G.Silent n v → ∀ i, same n (v i) zero

theorem local_criterion {v : V} {n : Int} (a : L v) (e : three n v) :
    same n v zero ↔ n ∣ v.b := by
  have q := e
  unfold three at q
  rw [two_turns v a] at q
  constructor
  · rintro ⟨w,_,hw⟩
    exact ⟨w.b,by simpa [sub,plus,neg,zero,scale] using congrArg V.b hw⟩
  · intro h
    apply distinguish v c n a e _ (.inl rfl)
    simpa [dot,c,Int.sub_eq_add_neg] using Int.dvd_sub h q.2.2

theorem propagate {n : Int} {v : I → V} (s : G.Silent n v) {i j : I}
    (path : Reach G.edge i j) (hj : n ∣ (v j).b) : n ∣ (v i).b := by
  induction path with
  | start => exact hj
  | @step j k _ edge ih =>
    apply ih
    rcases edge with e|e
    · have h := Int.dvd_add (s.links j k e) hj
      rwa [Int.sub_add_cancel] at h
    · have h := Int.dvd_sub hj (s.links k j e)
      rwa [show (v k).b-((v k).b-(v j).b)=(v j).b by omega] at h

theorem recover_all {n : Int} (a : G.covered) : G.resolves n := by
  intro v s i
  obtain ⟨j,p,h,u⟩ := a i
  have k := distinguish (v j) _ n (s.lattice j) (s.reports j)
    (s.checks j h) (of_decide_eq_true u)
  exact (local_criterion (s.lattice i) (s.reports i)).mpr
    (G.propagate s p ((local_criterion (s.lattice j) (s.reports j)).mp k))


theorem uncovered {m : Int} (pos : 0 < m) (no : ¬ G.covered) :
    ∃ v, G.Silent (2*m) v ∧ (∃ i, ¬ same (2*m) (v i) zero) ∧
      (∀ i j, (run (v i) j).a = 0) ∧ (∀ i j, G.edge i j → v i = v j) := by
  classical
  obtain ⟨i,missing⟩ := Classical.not_forall.mp no
  let v := fun j => if Reach G.edge i j then axis m else zero
  have form (j : I) : ∃ t, v j = axis t := by
    unfold v
    split
    · exact ⟨m,rfl⟩
    · exact ⟨0,rfl⟩
  have stableAxis (t : Int) : turn (axis t) = axis t := by simp [turn,axis]; omega
  have f (j : I) (k : Nat) : (run (v j) k).a = 0 := by
    obtain ⟨t,ht⟩ := form j
    have r : run (v j) k = axis t := by
      induction k with
      | zero => exact ht
      | succ k ih => rw [run,ih,stableAxis]
    rw [r]; rfl
  have constant (j k : I) (h : G.edge j k) : v j = v k := by
    have e : Reach G.edge i j ↔ Reach G.edge i k :=
      ⟨fun p => p.step (.inl h),fun p => p.step (.inr h)⟩
    simp [v,e]
  refine ⟨v,⟨?_,?_,?_,?_⟩,⟨i,?_⟩,f,constant⟩
  · intro j
    obtain ⟨t,ht⟩ := form j
    rw [ht]; simp only [L,axis]; omega
  · intro j
    exact ⟨show 2*m ∣ (run (v j) 0).a by rw [f]; exact Int.dvd_zero _,
      show 2*m ∣ (run (v j) 1).a by rw [f]; exact Int.dvd_zero _,
      show 2*m ∣ (run (v j) 2).a by rw [f]; exact Int.dvd_zero _⟩
  · intro j k h
    simp [constant j k h]
  · intro j h
    unfold v
    split
    · rename_i g
      exact (missed _ (G.legal j) (fun ok => missing ⟨j,g,h,ok⟩) m pos).2.2.2
    · simp [zero,dot]
  · have e : v i = axis m := ite_eq_left Reach.start
    rw [e,ambiguity]
    intro p
    have h := Int.le_of_dvd pos p
    omega

theorem characterization {m : Int} (pos : 0 < m) :
    G.resolves (2*m) ↔ G.covered :=
  ⟨fun h => Classical.byContradiction fun no => by
    obtain ⟨v,s,⟨i,e⟩,_⟩ := G.uncovered pos no
    exact e (h v s i),fun a => G.recover_all a⟩

end Network
end Mistake.Readings
