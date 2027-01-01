module

public import Distinctions.Observer.RallyTransferTurn
public import Distinctions.Observer.RallyTransferAncestry

@[expose] public section

/-!
# The two possible parents at a crossing

At an exit Y,Z there are two tests for an incoming edge. A transfer
uses A,B,X. For a straight edge B was the most recent visitor to Y,Z,
so only its key is needed. We count the exits that pass neither test.
-/

namespace Distinctions.Observer.RallyTransfer

open Finset

/-- Inverting the last two contacts turns the safe-output test into
a statement about the actual incoming pair and the visitor. -/
theorem straight_parent_iff (p : Pair) (x : Particle) {r : Bool}
    (hw : carries ((visit p.1 p.2 x).1,(visit p.1 p.2 x).2.1) r) :
    (carries p r ∧ safe p x.1) ↔
      safe ((visit p.1 p.2 x).1,(visit p.1 p.2 x).2.1) (visit p.1 p.2 x).2.2.1 := by
  constructor
  · rintro ⟨hp,hx⟩
    rw [safe_visit hp x hx]
    exact hx
  · intro hout
    let t := visit p.1 p.2 x
    let w := (t.1,t.2.1)
    let y := reply w r t.2.2
    have swap : visit w.1 w.2 y = t := by
      rw [safe_visit (w := w) hw y hout]
      have twice (a : Particle) : reply w r (reply w r a) = a := by
        simp only [reply]
        split <;> simp
      exact congrArg (fun z => (t.1,t.2.1,z)) (twice t.2.2)
    have inv : (w.1,w.2,y) = (p.1,p.2,x) := by
      have e := unvisit_visit w.1 w.2 y
      dsimp only at e
      rw [swap] at e
      exact e.symm.trans (unvisit_visit p.1 p.2 x)
    have ew : w = p := congrArg (fun z => (z.1,z.2.1)) inv
    have ey : y = x := congrArg (fun z => z.2.2) inv
    rw [← ew, ← ey]
    exact ⟨hw,hout⟩

def roots (w : Pair) : Finset Triple :=
  (univ.filter fun t : Triple => safe w t.2.1 = false).erase (residue w.1.1)

/-- A member of the root set has the required exact pair at exit.
There was neither a safe predecessor on these rays nor a transfer. -/
theorem root_iff (w : Pair) {r : Bool} (hw : carries w r) (u : Boundary) :
    u ∈ observation w (roots w) ↔
      (circuit u).1 = w ∧ safe w (circuit u).2.1.2.1 = false ∧ relay u = false := by
  simp only [observation,mem_filter,mem_univ,true_and,roots,mem_erase]
  by_cases h : (circuit u).1 = w
  · rw [← Bool.not_eq_true, ← Bool.not_eq_true (b := relay u),
      relay_iff u (h.symm ▸ hw : carries (circuit u).1 r),h]
    simp [and_comm]
  · simp [h]

theorem root_keys (w : Pair) : (roots w).card = 319 := by
  have blocked : residue w.1.1 ∈ (univ.filter fun t : Triple => safe w t.2.1 = false) := by
    have table : ∀ k : Key, safe ((k,false),(k,false)) k = false := by decide
    exact mem_filter.mpr ⟨mem_univ _,table w.1.1⟩
  have inner : #{t : Key × Key | safe w t.1 = false} = 40 := by
    have table : ∀ k : Key,
        #{t : Key × Key | safe ((k,false),(k,false)) t.1 = false} = 40 := by decide
    exact table w.1.1
  unfold roots
  rw [card_erase_of_mem blocked,card_filter,Fintype.sum_prod_type]
  rw [card_filter] at inner
  simp [inner,Key]

/-- Conditional on any working exit, the root fraction is 319/512.
There are eight free sign choices for each of the 319 key triples. -/
theorem root_count (w : Pair) :
    (observation w (roots w)).card = 319 * 8 := by
  rw [observation_count,root_keys]


/-- Reorder the two commuting middle contacts to view B as the visitor
to Y and Z. The state here is just before that two-contact visit. -/
def previous (u : Boundary) : Pair × Particle :=
  let (w,(x,y,z),(c,d,e)) := u
  let (a,b,_) := visit w.1 w.2 (x,c)
  let (a₁,y₁) := gate a (y,d)
  let (_,z₁) := gate a₁ (z,e)
  ((y₁,z₁),b)

theorem previous_visit (u : Boundary) :
    visit (previous u).1.1 (previous u).1.2 (previous u).2 =
    ((circuit u).1.1,(circuit u).1.2,((circuit u).2.1.2.1,(circuit u).2.2.2.1)) := by
  let y := (u.2.1.2.1,u.2.2.2.1)
  let z := (u.2.1.2.2,u.2.2.2.2)
  let t := visit u.1.1 u.1.2 (u.2.1.1,u.2.2.1)
  let p := (gate t.1 y).2
  let q := (gate (gate t.1 y).1 z).2
  let b := t.2.1
  change visit p q b = ((gate b p).2,(gate (gate b p).1 q).2,(gate (gate b p).1 q).1)
  unfold visit
  rw [exchange p b]
  dsimp only [Prod.swap]
  rw [exchange q (gate p b).2]
  rfl

theorem actual_parent (u : Boundary) {r : Bool} (hw : carries (circuit u).1 r) :
    (carries (previous u).1 r ∧ safe (previous u).1 (previous u).2.1) ↔
    safe (circuit u).1 (circuit u).2.1.2.1 := by
  have test := straight_parent_iff (previous u).1 (previous u).2 (r := r)
  rw [previous_visit] at test
  exact test hw


/-- Probability per oriented placement for a test counted in disjoint
fibres of exact working successor states. Sum both orientations by linearity. -/
noncomputable def intensity (event : Pair → Finset Boundary) : ℝ :=
  2 * (∑ w ∈ univ.filter (fun w : Pair => working (0,w.1.1,w.2.1)),
         ((event w).card : ℝ)) / Fintype.card Boundary

/-- The sum over orientations counts occurrences, not a union probability. -/
theorem local_intensities :
    intensity (fun w => observation w univ) = 1/8 ∧
    intensity (fun w => observation w (roots w)) = 319/4096 := by
  have count : (univ.filter (fun w : Pair => working (0,w.1.1,w.2.1))).card = 16 := by
    decide
  have observations (w : Pair) : (observation w univ).card = 4096 := by
    rw [observation_count]
    simp [Triple,Key,Fintype.card_prod]
  unfold intensity
  simp only [observations,root_count,sum_const,count,nsmul_eq_mul]
  norm_num [Boundary,Pair,Triple,Visitors,Particle,Key,Fintype.card_prod]

/-- The two finite densities and the tail sum give equality in the
stationary accounting formula for this choice of continuation. -/
theorem accounting (sign : Cut → Bool) (signs : Cut → Visitors)
    (s : Cut) {r : Bool} (hs : carries s.pair r) :
    intensity (fun w => observation w (roots w)) *
      (∑' j : ℕ, (edge sign signs)^[j] (fun _ => 1) s) =
    intensity (fun w => observation w univ) := by
  rw [local_intensities.2,(mean_nodes sign signs s hs).tsum_eq,local_intensities.1]
  norm_num

end Distinctions.Observer.RallyTransfer
