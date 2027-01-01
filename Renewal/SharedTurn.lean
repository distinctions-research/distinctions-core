module

public import PopulationRead

@[expose] public section

/-!
# Obtain the edge value from the same quarter turn

Two neighboring deliveries temporarily pair their first holders. This
is a legal operation on even-sum inputs when the two holder parities
agree. Doubling the resulting first report removes dependence on the
choice of lifted representatives. The receiver can undo the turn.
-/
namespace Mistake.Readings

def pair (v w : V) : V := ⟨v.a,v.b,w.a,w.b⟩
def linkValue (v w : V) := 2*(turn (pair v w)).a
theorem allowed (v w : V) :
    L (pair v w) ↔ (v.a+v.b)%2 = (w.a+w.b)%2 := by
  simp [pair,L]; omega

theorem read_link (v w : V) (ok : L (pair v w)) :
    linkValue v w = v.a+w.a-(v.b-w.b) := by
  simp [linkValue,L,turn,pair] at *; omega

theorem keeps_periods (v w v' w' : V) (n : Int)
    (ok : L (pair v w)) (ok' : L (pair v' w'))
    (a : same n v v') (b : same n w w') :
    n ∣ linkValue v w - linkValue v' w' := by
  obtain ⟨u,_,hu⟩ := a
  obtain ⟨t,_,ht⟩ := b
  rw [read_link _ _ ok, read_link _ _ ok']
  refine ⟨u.a+t.a-(u.b-t.b),?_⟩
  simp [sub,plus,neg,scale,Int.mul_add,Int.mul_sub] at *
  omega

theorem equivalence (v w : V) (ok : L (pair v w)) {n : Int}
    (a : n ∣ v.a) (b : n ∣ w.a) :
    n ∣ linkValue v w ↔ n ∣ v.b-w.b := by
  rw [read_link _ _ ok]
  constructor
  · intro h
    have e := Int.dvd_sub (Int.dvd_add a b) h
    rwa [show v.a+w.a-(v.a+w.a-(v.b-w.b))=v.b-w.b by omega] at e
  · exact fun h => Int.dvd_sub (Int.dvd_add a b) h

theorem restore_pair (v : V) (a : L v) : turn (turn (turn (turn v))) = v := by
  rw [two_turns _ (stable _ (stable _ a)),two_turns _ a]


namespace Network
variable {I : Type} (G : Network I)

/-- The additional link output is a doubled report. Inputs are
differences between two deliveries for which the scheduled links are legal. -/
def fromTurns (n : Int) :=
  ∀ v : I → V, (∀ i, L (v i)) → (∀ i, three n (v i)) →
    (∀ i j, G.edge i j → L (pair (v i) (v j)) ∧ n ∣ linkValue (v i) (v j)) →
    (∀ i, G.inspect i → n ∣ dot (v i) (G.probe i)) →
    ∀ i, same n (v i) zero

theorem turns_suffice {n : Int} (g : G.covered) : G.fromTurns n := by
  intro v h f links checks
  refine G.recover_all g v ⟨h,f,?_,checks⟩
  intro i j e
  obtain ⟨p,q⟩ := links i j e
  exact (equivalence _ _ p (f i).1 (f j).1).mp q

theorem price {m : Int} (pos : 0 < m) : G.fromTurns (2*m) ↔ G.covered := by
  refine ⟨?_,fun g => G.turns_suffice g⟩
  intro works
  apply Classical.byContradiction
  intro no
  obtain ⟨v,s,⟨i,fail⟩,_,equal⟩ := G.uncovered pos no
  apply fail
  refine works v s.lattice s.reports ?_ s.checks i
  intro j k e
  rw [equal j k e]
  have ok := (allowed (v k) (v k)).mpr rfl
  have a := (s.reports k).1
  exact ⟨ok,(equivalence _ _ ok a a).mpr (by simp)⟩

end Network
end Mistake.Readings
