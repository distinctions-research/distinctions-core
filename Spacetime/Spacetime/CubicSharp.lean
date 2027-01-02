module

public import Spacetime.CubicGrid
public import Spacetime.D28Turns

@[expose] public section

/-!
# The sixteen-vertex exception

The four-dimensional binary cube passes both graph tests. Every two-edge
turn closes a unique square. In a four-step bypass the first and last
changes must use the same one of the other two coordinates.
-/

namespace Turns.Q4

open Finset SimpleGraph

abbrev Vertex := Fin 4 → Bool

def step (x : Vertex) (i : Fin 4) : Vertex :=
  fun j => if j = i then !x j else x j

theorem undo (x : Vertex) (i : Fin 4) : step (step x i) i = x := by
  funext j
  by_cases h : j = i <;> simp [step, h]

theorem commute (x : Vertex) (i j : Fin 4) :
    step (step x i) j = step (step x j) i := by
  funext k
  simp only [step]
  split_ifs <;> rfl

theorem axes (x : Vertex) : Function.Injective (step x) := by
  intro i j h
  by_contra ne
  simpa [step, ne] using congrFun h i

def cube : SimpleGraph Vertex where
  Adj x y := ∃ i, step x i = y
  symm := by
    constructor
    rintro x y ⟨i, rfl⟩
    exact ⟨i, undo x i⟩
  loopless := by
    constructor
    rintro x ⟨i, h⟩
    simpa [step] using congrFun h i

instance cubeAdj : DecidableRel cube.Adj := by
  intro x y
  change Decidable (∃ i, step x i = y)
  infer_instance

local notation "N" => cube.neighborFinset
local notation "D" => diag cube

theorem degree (x : Vertex) : (N x).card = 4 := by
  have e : N x = univ.image (step x) := by
    ext y
    rw [cube.mem_neighborFinset]
    change (∃ i, step x i = y) ↔ _
    simp
  rw [e, card_image_of_injective _ (axes x)]
  simp

theorem connected : cube.Connected := by
  refine SimpleGraph.Connected.mk ?_
  intro x y
  let changeTo (s : Finset (Fin 4)) : Vertex := fun i => if i ∈ s then y i else x i
  have reach (s : Finset (Fin 4)) : cube.Reachable x (changeTo s) := by
    induction s using Finset.induction_on with
    | empty => simp [changeTo]
    | @insert i s h ih =>
      by_cases eq : x i = y i
      · have e : changeTo (insert i s) = changeTo s := by
          funext j
          by_cases ji : j = i
          · subst j; simp [changeTo, eq]
          · simp [changeTo, ji]
        exact e.symm ▸ ih
      · have e : step (changeTo s) i = changeTo (insert i s) := by
          funext j
          by_cases ji : j = i
          · subst j; simp [step, changeTo, h, Bool.eq_not_of_ne eq]
          · simp [step, changeTo, ji]
        exact ih.trans (SimpleGraph.Adj.reachable (show cube.Adj _ _ from ⟨i, e⟩))
  simpa [changeTo] using reach univ

/-- A common neighbor leaves any third coordinate unchanged between the endpoints. -/
theorem direction {x z : Vertex} {i j k l : Fin 4}
    (ne : i ≠ j) (di : x i ≠ z i) (dj : x j ≠ z j)
    (e : step x k = step z l) : (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
  have hit (r : Fin 4) (diff : x r ≠ z r) : r = k ∨ r = l := by
    by_cases rk : r = k
    · exact Or.inl rk
    right
    by_contra rl
    exact diff (by simpa [step, rk, rl] using congrFun e r)
  rcases hit i di with hi|hi <;> rcases hit j dj with hj|hj <;> grind

theorem off_axis {x z w : Vertex} {i j k : Fin 4}
    (ne : i ≠ j) (di : x i ≠ z i) (dj : x j ≠ z j)
    (hw : w ∈ D x z) (ki : k ≠ i) (kj : k ≠ j) : x k = z k := by
  obtain ⟨u, hu⟩ := (cube.mem_neighborFinset _ _).mp (mem_inter.mp hw).1
  obtain ⟨v, hv⟩ := (cube.mem_neighborFinset _ _).mp (mem_inter.mp hw).2
  have e := hu.trans hv.symm
  rcases direction ne di dj e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simpa [step, ki, kj] using congrFun e k

/-- The two common neighbors of opposite vertices of a square. -/
theorem square {x z b : Vertex} (xz : x ≠ z) (hb : b ∈ D x z) :
    ∃ i j, i ≠ j ∧ x i ≠ z i ∧ x j ≠ z j ∧
      step x i = b ∧ step z j = b ∧ step x j = step z i ∧
      D x z = {b, step x j} := by
  obtain ⟨i, hi⟩ := (cube.mem_neighborFinset _ _).mp (mem_inter.mp hb).1
  obtain ⟨j, hj⟩ := (cube.mem_neighborFinset _ _).mp (mem_inter.mp hb).2
  have back : step b j = z := by rw [← hj, undo]
  have ne : i ≠ j := by
    rintro rfl
    apply xz
    rw [← back, ← hi, undo]
  have e := hi.trans hj.symm
  have di : x i ≠ z i := by
    intro h
    simpa [step, ne, h] using congrFun e i
  have dj : x j ≠ z j := by
    intro h
    simpa [step, ne.symm, ← h] using (congrFun e j).symm
  have other : step x j = step z i := by
    rw [← back, ← hi, commute x i j, undo]
  refine ⟨i,j,ne,di,dj,hi,hj,other,?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨u, hu⟩ := (cube.mem_neighborFinset _ _).mp (mem_inter.mp hv).1
    obtain ⟨w, hw⟩ := (cube.mem_neighborFinset _ _).mp (mem_inter.mp hv).2
    rcases direction ne di dj (hu.trans hw.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mem_insert.mpr (Or.inl (hu.symm.trans hi))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr hu.symm))
  · intro hv
    rcases mem_insert.mp hv with rfl|hv
    · exact hb
    rw [mem_singleton.mp hv]
    exact mem_inter.mpr ⟨(cube.mem_neighborFinset _ _).mpr ⟨j, rfl⟩,
      (cube.mem_neighborFinset _ _).mpr ⟨i,other.symm⟩⟩

theorem diagonal_card {x z b : Vertex} (xz : x ≠ z) (hb : b ∈ D x z) :
    (D x z).card = 2 := by
  obtain ⟨i,j,ne,-,-,hi,-,-,e⟩ := square xz hb
  rw [e,← hi]
  simp [show step x i ≠ step x j from fun h => ne (axes x h)]

theorem margin : A3 cube := by
  intro b _ x hx
  have twoOn (z : Vertex) (hz : z ∈ row cube b x) : (D x z).card = 2 := by
    obtain ⟨zx,hz⟩ := mem_erase.mp hz
    apply diagonal_card (b := b) zx.symm
    exact mem_inter.mpr ⟨(cube.mem_neighborFinset _ _).mpr
      ((cube.mem_neighborFinset _ _).mp hx).symm, (cube.mem_neighborFinset _ _).mpr
      ((cube.mem_neighborFinset _ _).mp hz).symm⟩
  have r1 : one cube b x = ∅ := filter_false_of_mem (by
    intro z hz; rw [twoOn z hz]; decide)
  have r2 : two cube b x = row cube b x := filter_true_of_mem twoOn
  have r3 : extra cube b x = ∅ := filter_false_of_mem (by
    intro z hz; rw [twoOn z hz]; decide)
  have r4 : four cube b x = ∅ := filter_false_of_mem (by
    intro z hz; rw [twoOn z hz]; decide)
  rw [r1,r2,r3,r4,row,card_erase_of_mem hx, degree, card_empty]
  decide

/-- If a bypass starts with coordinate k, the final step must use k as well.
The two middle steps are already needed to change coordinates i and j. -/
theorem delivered : Delivered cube := by
  intro x z xz b hb a ha ab
  obtain ⟨i,j,ne,di,dj,hi,hj,other,e⟩ := square xz hb
  have ax : a = step x j := mem_singleton.mp
    ((mem_insert.mp (e ▸ ha : a ∈ ({b, step x j} : Finset Vertex))).resolve_left ab)
  let S := ((univ : Finset (Fin 4)).erase i).erase j
  have size : S.card = 2 := by
    have h : j ∈ (univ : Finset (Fin 4)).erase i :=
      mem_erase.mpr ⟨ne.symm,mem_univ j⟩
    unfold S
    rw [card_erase_of_mem h, card_erase_of_mem (mem_univ i)]
    simp
  refine ⟨S.image (fun k => (step x k,step z k)), card_image_le.trans size.le, ?_, ?_⟩
  · intro v hv vb va
    rw [e, ← ax] at hv
    exact False.elim (va (mem_singleton.mp ((mem_insert.mp hv).resolve_left vb)))
  · intro _ c hc d hd cb ca db da _ w hw _ _
    obtain ⟨k,rfl⟩ := (cube.mem_neighborFinset _ _).mp hc
    obtain ⟨l,rfl⟩ := (cube.mem_neighborFinset _ _).mp hd
    have ki : k ≠ i := by rintro rfl; exact cb hi
    have kj : k ≠ j := by rintro rfl; exact ca ax.symm
    have li : l ≠ i := by rintro rfl; exact da (ax.trans other).symm
    have lj : l ≠ j := by rintro rfl; exact db hj
    have ei : step x k i ≠ step z l i := by simpa [step,ki.symm,li.symm] using di
    have ej : step x k j ≠ step z l j := by simpa [step,kj.symm,lj.symm] using dj
    have kl : k = l := by
      by_contra diff
      have same := off_axis ne di dj hb ki kj
      simpa [step, diff, same] using off_axis ne ei ej hw ki kj
    subst l
    exact mem_image.mpr ⟨k, mem_erase.mpr ⟨kj, mem_erase.mpr ⟨ki, mem_univ k⟩⟩,rfl⟩

theorem no_grid : ¬ GridCover cube := by
  rintro ⟨f, -, h⟩
  have cap : (univ : Finset Dir).card ≤ (N (f 0)).card := by
    apply card_le_card_of_injOn (fun i : Dir => f (0 + delta i))
    · intro i _
      exact (cube.mem_neighborFinset _ _).mpr (((h 0).2 _).mpr ⟨i,rfl⟩)
    · exact (h 0).1.injOn
  rw [degree] at cap
  simp [Dir] at cap

/-- The strict cutoff above sixteen cannot be decreased. -/
theorem sharp : Fintype.card Vertex = 16 ∧ cube.Connected ∧
    Delivered cube ∧ A3 cube ∧ ¬ GridCover cube := by
  refine ⟨?_,connected,delivered,margin,no_grid⟩
  simp [Vertex]

end Turns.Q4

#print axioms Turns.Q4.sharp
