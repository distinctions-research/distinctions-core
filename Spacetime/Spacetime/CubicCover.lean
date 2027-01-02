module

public import Spacetime.CubicCorner
public import Spacetime.CubicFrame
public import Spacetime.CubicSmall
public import Spacetime.DeliveredCapacity

@[expose] public section

/-!
# From third returns to a cubic lattice cover

At a six-arm junction, carry the labels over an edge. Reverse goes back,
forward goes to its opposite, and a transverse direction follows the unique
square. Three-arm agreement gives a commuting square of *frames*, which is
stronger than saying the two-step paths end at the same vertex.
-/

namespace Turns
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

local notation "N" => G.neighborFinset
local notation "K" => kept G

noncomputable def carried (i : Dir) (f : Frame G) (j : Dir) : V :=
  if j = i then antipode G (f.arm i) f.base
  else if j = rev i then f.base
  else corner G f.base (f.arm i) (f.arm j)

theorem carried_same (i : Dir) (f : Frame G) :
    carried G i f i = antipode G (f.arm i) f.base := ite_eq_left rfl

theorem carried_back (i : Dir) (f : Frame G) :
    carried G i f (rev i) = f.base := by simp [carried]

theorem carried_side (f : Frame G) {i j : Dir} (e : i.1 ≠ j.1) :
    carried G i f j = corner G f.base (f.arm i) (f.arm j) := by
  have a : j ≠ i := fun q => e (congrArg Prod.fst q.symm)
  have b : j ≠ rev i := fun q => e (by rw [q]; rfl)
  simp [carried,a,b]

theorem back_mem (f : Frame G) (i : Dir) : f.base ∈ N (f.arm i) :=
  (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (f.mem i)).symm

variable (h : Delivered G) (t : A3 G) (six : ∀ b : V, (G.neighborFinset b).card = 6)

include h t in
theorem side_link (f : Frame G) {i j : Dir} (e : i.1 ≠ j.1) :
    carried G i f j ∈ K (f.arm i) f.base := by
  rw [carried_side G f e]
  exact (corner_info G h t (f.mem i) (f.cross i j e)).1

include h t six in
theorem carried_mem (i : Dir) (f : Frame G) (j : Dir) :
    carried G i f j ∈ N (f.arm i) := by
  by_cases eq : i.1 = j.1
  · rcases dir_split eq with q|q <;> subst j
    · rw [carried_same]; exact (anti_spec G h t six (back_mem G f i)).1
    rw [carried_back]; exact back_mem G f i
  exact (kept_data G (back_mem G f i) (side_link G h t f eq)).1

include h t six in
theorem carried_diff (i : Dir) (f : Frame G) (j : Dir) :
    carried G i f (rev j) ≠ carried G i f j := by
  by_cases eq : i.1 = j.1
  · have ne := (anti_spec G h t six (back_mem G f i)).2.1
    rcases dir_split eq with q|q <;> subst j
    · rw [carried_back,carried_same]; exact ne.symm
    rw [rev_rev,carried_same,carried_back]; exact ne
  have eq' : i.1 ≠ (rev j).1 := eq
  rw [carried_side G f eq',carried_side G f eq]
  intro q
  apply f.diff j
  have a := (corner_info G h t (f.mem i) (f.cross i (rev j) eq')).2.2
  rw [q] at a
  exact a.symm.trans (corner_info G h t (f.mem i) (f.cross i j eq)).2.2

include h t six in
theorem axial_link (i : Dir) (f : Frame G) {j k : Dir} (ij : i.1 = j.1)
    (ik : i.1 ≠ k.1) : carried G i f k ∈ K (f.arm i) (carried G i f j) := by
  have side := side_link G h t f ik
  rcases dir_split ij with q|q <;> subst j
  · rw [carried_same]; exact anti_transverse G h t six (back_mem G f i) side
  rw [carried_back]; exact side

include h t six in
theorem carried_cross (i : Dir) (f : Frame G) (j k : Dir) (jk : j.1 ≠ k.1) :
    carried G i f k ∈ K (f.arm i) (carried G i f j) := by
  by_cases ij : i.1 = j.1
  · exact axial_link G h t six i f ij (fun e => jk (ij.symm.trans e))
  by_cases ik : i.1 = k.1
  · exact transverse_symm G h t (carried_mem G h t six i f k)
      (axial_link G h t six i f ik ij)
  rw [carried_side G f ik,carried_side G f ij]
  exact (corner_cube G h t six (f.mem i) (f.cross i j ij) (f.cross i k ik)
    (f.cross j k jk)).1

noncomputable def advance (h : Delivered G) (t : A3 G) (six : ∀ b : V, (N b).card = 6)
    (i : Dir) (f : Frame G) : Frame G :=
  ⟨f.arm i, carried G i f, carried_mem G h t six i f, carried_diff G h t six i f,
    carried_cross G h t six i f⟩

theorem frame_ext {f g : Frame G} (eq : f.base = g.base)
    (arms : ∀ i, f.arm i = g.arm i) : f = g := by
  cases f
  cases g
  congr
  exact funext arms

local notation "S" => advance G h t six

include h t six in
theorem advance_inv (i : Dir) (f : Frame G) : S (rev i) (S i f) = f := by
  apply frame_ext
  · exact carried_back G i f
  intro k
  change carried G (rev i) (S i f) k = f.arm k
  by_cases c : i.1 = k.1
  · rcases dir_split c with q|q <;> subst k
    · have back := carried_back G (rev i) (S i f)
      rw [rev_rev] at back
      exact back
    rw [carried_same]
    change antipode G (carried G i f (rev i)) (f.arm i) = f.arm (rev i)
    rw [carried_back, frame_rev G h t six]
  rw [carried_side G (S i f) (show (rev i).1 ≠ k.1 from c)]
  change corner G (f.arm i) (carried G i f (rev i)) (carried G i f k) = f.arm k
  rw [carried_back, carried_side G f c]
  exact (corner_info G h t (f.mem i) (f.cross i k c)).2.2

include h t six in
theorem end_square (f : Frame G) {i j : Dir} (ij : i.1 ≠ j.1) :
    (S j (S i f)).base = (S i (S j f)).base := by
  change carried G i f j = carried G j f i
  rw [carried_side G f ij, carried_side G f ij.symm]
  exact (corner_info G h t (f.mem i) (f.cross i j ij)).2.1

/- The incoming edge of the first step is transported to the incoming
edge of the other route. Their opposites then agree by uniqueness. -/
include h t six in
theorem in_plane (f : Frame G) {i j k : Dir} (ij : i.1 ≠ j.1) (ik : i.1 = k.1) :
    (S j (S i f)).arm k = (S i (S j f)).arm k := by
  have back : (S j (S i f)).arm (rev i) = (S i (S j f)).arm (rev i) := by
    change carried G j (S i f) (rev i) = carried G i (S j f) (rev i)
    rw [carried_back, carried_side G (S i f) (show j.1 ≠ (rev i).1 from ij.symm)]
    change corner G (f.arm i) (carried G i f j) (carried G i f (rev i)) = f.arm j
    rw [carried_back, carried_side G f ij]
    have a := corner_info G h t (f.mem i) (f.cross i j ij)
    exact ((corner_info G h t (back_mem G f i) a.1).2.1.symm.trans a.2.2)
  rcases dir_split ik with q|q <;> subst k
  · have a := frame_rev G h t six (S j (S i f)) (rev i)
    have b := frame_rev G h t six (S i (S j f)) (rev i)
    rw [rev_rev, back, end_square G h t six f ij] at a
    rw [rev_rev] at b
    exact a.trans b.symm
  exact back

/- The third axis is where matching of the two reply sets is essential. -/
include h t six in
theorem advance_comm (i j : Dir) (f : Frame G) : S i (S j f) = S j (S i f) := by
  by_cases eq : i.1 = j.1
  · rcases dir_split eq with q|q <;> subst j
    · rfl
    simpa only [rev_rev, advance_inv G h t six i f] using advance_inv G h t six (rev i) f
  symm
  apply frame_ext G (end_square G h t six f eq)
  intro k
  by_cases ik : i.1 = k.1
  · exact in_plane G h t six f eq ik
  by_cases jk : j.1 = k.1
  · exact (in_plane G h t six f (Ne.symm eq) jk).symm
  change carried G j (S i f) k = carried G i (S j f) k
  rw [carried_side G (S i f) jk, carried_side G (S j f) ik]
  change corner G (f.arm i) (carried G i f j) (carried G i f k) =
    corner G (f.arm j) (carried G j f i) (carried G j f k)
  rw [carried_side G f eq, carried_side G f ik, carried_side G f (Ne.symm eq),
    carried_side G f jk]
  exact (corner_cube G h t six (f.mem i) (f.cross i j eq) (f.cross i k ik)
    (f.cross j k jk)).2

/-- In the six-arm case, transport integrates to a locally bijective map
from the full cubic grid. No injectivity radius is assumed. -/
theorem cover_of_six (h : Delivered G) (t : A3 G) (hc : G.Connected)
    (at_one : ∃ x, (G.neighborFinset x).card = 6) : GridCover G := by
  obtain ⟨x,hx⟩ := at_one
  have deg (v : V) : (G.neighborFinset v).card = 6 := by
    rw [component_type G h t ((reachable_iff_reflTransGen v x).mp (hc v x)),hx]
  obtain ⟨f,-⟩ := initial_frame G h t deg x
  exact of_steps G hc Frame.base (advance G h t deg) f
    (advance_inv G h t deg) (advance_comm G h t deg)
    (frame_injective G) (frame_range G deg)

/-- D28 with a sharp order cutoff. The alternative to a grid cover has
at most sixteen vertices. No degree bound or bipartition is supplied. -/
theorem cubic_cover (h : Delivered G) (t : A3 G) (hc : G.Connected)
    (big : 16 < Fintype.card V) : GridCover G := by
  obtain ⟨x⟩ := hc.nonempty
  exact cover_of_six G h t hc ⟨x,large_degree G h t hc big x⟩

/-- The same cover follows without postulating the two-assignment cap.
The score inequalities on a common input, the list of delivered pairs and
the third-return margins are still inputs. -/
theorem cover_of_scores {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : ScoredDelivery G E) (t : A3 G) (hc : G.Connected)
    (big : 16 < Fintype.card V) : GridCover G :=
  cubic_cover G (delivered_of_scores G s) t hc big

end Turns

#print axioms Turns.advance_comm
#print axioms Turns.cover_of_six
#print axioms Turns.cubic_cover
#print axioms Turns.cover_of_scores
