module

public import Spacetime.D28Turns

@[expose] public section

/-!
# Transport across a square

A pair of kept arms at b determines the other corner of its square.
Completing three pairwise kept arms in either order gives the same
vertex by agreement of the replies allowed at the two diagonal sites.
-/

open Finset SimpleGraph

namespace Turns

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

local notation "N" => G.neighborFinset
local notation "D" => diag G
local notation "K" => kept G

/-- On a kept turn, the unique other common neighbor. -/
noncomputable def corner (b x z : V) : V := by
  classical
  exact if h : ∃ a, a ≠ b ∧ D x z = {b, a} then h.choose else b

private theorem corner_of_diag {b x z a : V} (ab : a ≠ b) (hd : D x z = {b,a}) :
    corner G b x z = a := by
  classical
  have ex : ∃ c, c ≠ b ∧ D x z = {b,c} := ⟨a, ab, hd⟩
  unfold corner
  rw [dite_eq_left ex]
  have eq : ({b,ex.choose} : Finset V) = {b,a} := ex.choose_spec.2.symm.trans hd
  have mem : ex.choose ∈ ({b,a} : Finset V) := by rw [← eq]; simp
  simpa [ex.choose_spec.1] using mem

private theorem corner_spec {b x z : V} (hx : x ∈ N b) (hz : z ∈ K b x) :
    corner G b x z ≠ b ∧ D x z = {b,corner G b x z} ∧ D b (corner G b x z) = {x,z} := by
  obtain ⟨-,-,-,a,ab,ha,hba⟩ := kept_data G hx hz
  rw [corner_of_diag G ab ha]
  exact ⟨ab,ha,hba⟩

theorem corner_info (h : Delivered G) (t : A3 G)
    {b x z : V} (hx : x ∈ N b) (hz : z ∈ K b x) :
    corner G b x z ∈ K x b ∧ corner G b x z = corner G b z x ∧
      corner G x b (corner G b x z) = z := by
  obtain ⟨ab,ha,hba⟩ := corner_spec G hx hz
  have zx := (kept_data G hx hz).2.1
  refine ⟨?_, ?_, corner_of_diag G zx hba⟩
  · have ax : corner G b x z ∈ D x z := by rw [ha]; simp
    rw [link_eq G h t]
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ab, (mem_inter.mp ax).1⟩,
      by rw [hba]; simp [zx.symm]⟩
  · exact (corner_of_diag G ab (show D z x = {b,corner G b x z} by
      rw [diag, inter_comm]; exact ha)).symm

/-- The replies determine their corners. In particular, neither endpoint of
a reply can be the base vertex because self-intersection has size six. -/
private theorem reply_corner {b x w c : V} (hb : (N b).card = 6) (hx : x ∈ N b)
    (hw : w ∈ K b x) (hd : D b c = {x,w}) : c = corner G b x w := by
  have cb : c ≠ b := by
    rintro rfl
    have d := congrArg Finset.card hd
    have wx := (kept_data G hx hw).2.1
    simp [diag, hb, wx.symm] at d
  have m := flip G (show x ∈ D b c by rw [hd]; simp) (show w ∈ D b c by rw [hd]; simp)
  obtain ⟨ab,ha,-⟩ := corner_spec G hx hw
  simpa [ha, cb] using m.2

theorem corner_cube (h : Delivered G) (t : A3 G) (six : ∀ v, (N v).card = 6)
    {b x z w : V} (hx : x ∈ N b) (hz : z ∈ K b x)
    (hw : w ∈ K b x) (hwz : w ∈ K b z) :
    corner G b x w ∈ K x (corner G b x z) ∧
      corner G x (corner G b x z) (corner G b x w) =
        corner G z (corner G b z x) (corner G b z w) := by
  let a := corner G b x z
  obtain ⟨ab,ha,hba⟩ := corner_spec G hx hz
  have nb := (kept_data G hx hz).1
  have na : x ∈ N a ∧ z ∈ N a := by
    have axz : a ∈ D x z := by rw [ha]; simp [a]
    have f {u v : V} (e : u ∈ N v) :=
      (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp e).symm
    exact ⟨f (mem_inter.mp axz).1, f (mem_inter.mp axz).2⟩
  obtain ⟨P,-,cp,agree⟩ := agreement G h t (six b) (six a) hx hz ha ab
  obtain ⟨p,hp⟩ := witness_exists G hx hz ha hba cp w
  obtain ⟨pin,pc,pd⟩ := hp (mem_inter.mpr ⟨hw,hwz⟩)
  obtain ⟨u,hu,hac,had⟩ := (agree p pin).2
  have ux := (kept_data G na.1 (mem_inter.mp hu).1).2.1
  have uz := (kept_data G na.2 (mem_inter.mp hu).2).2.1
  rw [← (corner_info G h t hx hz).2.1, ← reply_corner G (six b) hx hw pc,
    ← reply_corner G (six b) nb hwz pd]
  refine ⟨?_, (corner_of_diag G ux hac).trans (corner_of_diag G uz had).symm⟩
  have ca : p.1 ≠ a := by
    intro eq
    have hm : w ∈ D b a := by rw [← eq,pc]; simp
    have wx := (kept_data G hx hw).2.1
    have wz := (kept_data G nb hwz).2.1
    simp [a,hba,wx,wz] at hm
  have hm : x ∈ D b p.1 := by rw [pc]; simp
  have cx := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp
    (mem_inter.mp hm).2).symm
  rw [link_eq G h t]
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨ca,cx⟩, by rw [hac]; simp [ux.symm]⟩

end Turns

#print axioms Turns.corner_info
#print axioms Turns.corner_cube
