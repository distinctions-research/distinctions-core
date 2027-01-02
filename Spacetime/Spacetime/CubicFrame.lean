module

public import Spacetime.D28Turns
public import Spacetime.CubicGrid
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Local axis labels

At a six-valent vertex each arm has exactly one opposite. Label three
mutually transverse arms and use their unique opposites for the other
three labels. These choices are made at one vertex only.
-/

open Finset SimpleGraph

namespace Turns

theorem dir_split {i j : Dir} (e : i.1 = j.1) : j = i ∨ j = rev i := by
  obtain ⟨i,a⟩ := i
  obtain ⟨j,b⟩ := j
  change i = j at e
  subst j
  cases a <;> cases b <;> simp [rev]

@[simp] theorem rev_rev (i : Dir) : rev (rev i) = i := by simp [rev]

@[simp] theorem rev_ne (i : Dir) : rev i ≠ i := by
  obtain ⟨i,a⟩ := i
  cases a <;> simp [rev]

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

local notation "N" => G.neighborFinset
local notation "K" => kept G

/-- Local labels with the required turns. Distinctness and coverage
of the six neighbors are consequences of these fields. -/
structure Frame where
  base : V
  arm : Dir → V
  mem : ∀ i, arm i ∈ N base
  diff : ∀ i, arm (rev i) ≠ arm i
  cross : ∀ i j : Dir, i.1 ≠ j.1 → arm j ∈ K base (arm i)

noncomputable def antipode (b x : V) : V := by
  classical
  exact if h : ∃ z, z ∈ N b ∧ z ≠ x ∧ z ∉ K b x then h.choose else x

theorem transverse_symm (h : Delivered G) (t : A3 G) {b x z : V}
    (hx : x ∈ N b) (hz : z ∈ K b x) : x ∈ K b z := by
  obtain ⟨-,zx,sz,-⟩ := kept_data G hx hz
  rw [link_eq G h t]
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨zx.symm,hx⟩, by rw [diag, inter_comm]; exact sz⟩

theorem anti_spec (h : Delivered G) (t : A3 G) (six : ∀ b, (N b).card = 6)
    {b x : V} (hx : x ∈ N b) :
    antipode G b x ∈ N b ∧ antipode G b x ≠ x ∧ antipode G b x ∉ K b x := by
  classical
  have ex := (opposite G h t (six b) hx).exists
  unfold antipode
  rw [dite_eq_left ex]
  exact ex.choose_spec

theorem anti_transverse (h : Delivered G) (t : A3 G) (six : ∀ b, (N b).card = 6)
    {b x z : V} (hx : x ∈ N b) (hz : z ∈ K b x) : z ∈ K b (antipode G b x) := by
  obtain ⟨ha,ax,an⟩ := anti_spec G h t six hx
  have xa : x ∉ K b (antipode G b x) := fun hx' => an (transverse_symm G h t ha hx')
  obtain ⟨nz,zx,-⟩ := kept_data G hx hz
  by_contra bad
  have za : z ≠ antipode G b x := by rintro rfl; contradiction
  exact zx ((opposite G h t (six b) ha).unique ⟨nz,za,bad⟩ ⟨hx,ax.symm,xa⟩)

theorem frame_injective (f : Frame G) : Function.Injective f.arm := by
  intro i j eq
  by_cases e : i.1 = j.1
  · rcases dir_split e with rfl | rfl
    · rfl
    · exact (f.diff i eq.symm).elim
  exact ((kept_data G (f.mem i) (f.cross i j e)).2.1 eq.symm).elim

theorem frame_range (six : ∀ b, (N b).card = 6) (f : Frame G) (v : V) :
    G.Adj f.base v ↔ ∃ i, f.arm i = v := by
  have sub : univ.image f.arm ⊆ N f.base := by
    intro v hv
    obtain ⟨i,-,rfl⟩ := mem_image.mp hv
    exact f.mem i
  have eq : univ.image f.arm = N f.base := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injective _ (frame_injective G f),six,card_univ]
    decide
  rw [← G.mem_neighborFinset, ← eq]
  simp

theorem frame_rev (h : Delivered G) (t : A3 G) (six : ∀ b, (N b).card = 6)
    (f : Frame G) (i : Dir) : f.arm (rev i) = antipode G f.base (f.arm i) := by
  obtain ⟨ha,ax,an⟩ := anti_spec G h t six (f.mem i)
  obtain ⟨j,hj⟩ := (frame_range G six f _).mp ((G.mem_neighborFinset _ _).mp ha)
  have e : i.1 = j.1 := by
    by_contra ne
    exact an (hj ▸ f.cross i j ne)
  rcases dir_split e with rfl | rfl
  · exact (ax hj.symm).elim
  exact hj

/-- Any vertex may serve as the origin. -/
theorem initial_frame (h : Delivered G) (t : A3 G) (six : ∀ b, (N b).card = 6)
    (b : V) : ∃ f : Frame G, f.base = b := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (N b).card by rw [six]; decide)
  obtain ⟨sz,sw⟩ := link_six G h t (six b) hx
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (K b x).card by rw [sz]; decide)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (K b x ∩ K b z).card by rw [sw z hz]; decide)
  obtain ⟨wx,wz⟩ := mem_inter.mp hw
  have nz := (kept_data G hx hz).1
  have nw := (kept_data G hx wx).1
  have xz := transverse_symm G h t hx hz
  have xw := transverse_symm G h t hx wx
  have zw := transverse_symm G h t nz wz
  let u (k : Fin 3) := if k = 0 then x else if k = 1 then z else w
  have mem (k : Fin 3) : u k ∈ N b := by
    fin_cases k <;> simp [u,hx,nz,nw]
  have pair (k l : Fin 3) (e : k ≠ l) : u l ∈ K b (u k) := by
    fin_cases k <;> fin_cases l <;> simp [u,hz,wx,wz,xz,xw,zw] at e ⊢
  let arm (i : Dir) := if i.2 then u i.1 else antipode G b (u i.1)
  have mem' (i : Dir) : arm i ∈ N b := by
    obtain ⟨k,a⟩ := i
    cases a
    · exact (anti_spec G h t six (mem k)).1
    · exact mem k
  have diff (i : Dir) : arm (rev i) ≠ arm i := by
    obtain ⟨k,a⟩ := i
    have ne := (anti_spec G h t six (mem k)).2.1
    cases a
    · exact ne.symm
    · exact ne
  have cross (i j : Dir) (e : i.1 ≠ j.1) : arm j ∈ K b (arm i) := by
    obtain ⟨k,a⟩ := i
    obtain ⟨l,c⟩ := j
    have pos : u l ∈ K b (arm (k,a)) := by
      cases a
      · exact anti_transverse G h t six (mem k) (pair k l e)
      · exact pair k l e
    cases c
    · apply transverse_symm G h t (mem' (l,false))
      exact anti_transverse G h t six (mem l) (transverse_symm G h t (mem' (k,a)) pos)
    · exact pos
  exact ⟨⟨b,arm,mem',diff,cross⟩,rfl⟩

end Turns

#print axioms Turns.initial_frame
#print axioms Turns.frame_rev
#print axioms Turns.anti_transverse
