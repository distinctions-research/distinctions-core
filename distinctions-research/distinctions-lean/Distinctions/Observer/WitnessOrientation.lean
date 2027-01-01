module

public import Distinctions.Observer.WitnessDimension

@[expose] public section

/-!
# One relative orientation

In three axes each volume operator commutes with its own generators.
The product of the two volumes is sharp and retained. In each sign sector,
all listed answers except the constant are unbiased.
-/
namespace Distinctions.Observer.Witness.Pair
open Matrix
noncomputable section
variable {n ι κ : Type} [Fintype n] [DecidableEq n]
variable (F : Pair ι κ n) {i a c : ι} {b j d : κ} {T : Channel n}

def volume (i a c : ι) (b j d : κ) : Mat n :=
  F.model.W i a b j * (F.G c * F.L d)

theorem retain_volume (k : F.Keeps T) (p : Third i a c) (q : Third b j d) :
    Sharp (F.volume i a c b j d) ∧ T.Q (F.volume i a c b j d) = F.volume i a c b j d := by
  have comm : Com (F.G c * F.L d) (F.model.W i a b j) := by
    rw [← F.reorder]
    exact F.model.com_com (F.crosses p.2.1.symm q.2.1.symm)
      (F.crosses p.2.2.1.symm q.2.2.1.symm)
  obtain ⟨s,u⟩ := F.retain k p.1 q.1
  exact ⟨s.product (F.sharp_cross c d) (Eq.symm comm),
    T.preserve s (F.sharp_cross c d) (Eq.symm comm) u (F.cross k c d)⟩

omit [DecidableEq n] in
theorem central (M : Model ι κ (Mat n) ℝ) (p : Third i a c) (b j d : κ) (t : ι) :
    Com (M.G t) (M.W i a b j * (M.G c * M.L d)) := by
  rcases p.2.2.2 t with rfl|rfl|rfl
  · exact M.anti_anti (M.first_minus p.1 _ _) (M.anti_com (M.GG p.2.1) (M.GL _ _))
  · exact M.anti_anti (M.second_minus p.1 _ _) (M.anti_com (M.GG p.2.2.1) (M.GL _ _))
  · exact M.com_com (M.others_plus p.2.1.symm p.2.2.1.symm _ _) (M.com_com rfl (M.GL _ _))

theorem central_right (q : Third b j d) (i a c : ι) (t : κ) :
    Com (F.L t) (F.volume i a c b j d) := by
  have e := central F.model.swap q i a c t
  rw [F.model.swap_W] at e
  change Com (F.L t) (F.model.W i a b j * (F.L d * F.G c)) at e
  rw [← show F.G c * F.L d = F.L d * F.G c from F.gl c d] at e
  exact e

include F in
theorem vanish {X Y Z : Mat n} (s : Sharp X) (u : Com X Z) (v : Anti X Y) :
    (normState (1+Z) * Y).trace = 0 ∧ (normState (1+ -Z) * Y).trace = 0 := by
  have z : Y.trace = 0 := F.model.anti_trace s.sq v
  have w : (Z*Y).trace = 0 := F.model.anti_trace s.sq (F.model.com_anti u v)
  constructor <;> apply norm_zero <;> simp [add_mul, z, w]

theorem other {α : Type} {x y : α} (ne : x ≠ y) (t : α) : ∃ s, s ≠ t := by
  by_cases e : x = t
  · exact ⟨y, e ▸ ne.symm⟩
  · exact ⟨x,e⟩

theorem blind_volume (p : Third i a c) (q : Third b j d) (z : Sharp (F.volume i a c b j d))
    (yes : F.volume i a c b j d ≠ 1) (no : F.volume i a c b j d ≠ -1) :
    F.Agree (normState (1+F.volume i a c b j d)) (normState (1+ -F.volume i a c b j d)) := by
  let C := F.volume i a c b j d
  have blank {X Y : Mat n} (s : Sharp X) (u : Com X C) (v : Anti X Y) :
      (normState (1+C)*Y).trace = (normState (1+ -C)*Y).trace := by
    obtain ⟨l,r⟩ := F.vanish s u v
    exact l.trans r.symm
  intro Y h
  induction h with
  | one =>
    change (normState (1+C)*1).trace = (normState (1+ -C)*1).trace
    rw [mul_one, mul_one, (sector_answers z no).1.2,
      (sector_answers z.neg (fun e => yes (neg_injective e))).1.2]
  | g t =>
    obtain ⟨s,st⟩ := other p.1 t
    exact blank (F.g s) (central F.model p b j d s) (F.gg st)
  | l t =>
    obtain ⟨s,st⟩ := other q.1 t
    exact blank (F.l s) (F.central_right q i a c s) (F.ll st)
  | gl t u =>
    obtain ⟨s,st⟩ := other p.1 t
    exact blank (F.g s) (central F.model p b j d s) (F.model.anti_com (F.gg st) (F.gl s u))
  | add _ _ hx hy => rw [mul_add, mul_add, trace_add, trace_add, hx, hy]
  | scale r _ hx =>
    change (normState (1+C) * (r • _)).trace = (normState (1+ -C) * (r • _)).trace
    rw [Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul, hx]

theorem orientation (k : F.Keeps T) (p : Third i a c) (q : Third b j d) (closed : ¬ F.Hidden T) :
    F.volume i a c b j d = 1 ∨ F.volume i a c b j d = -1 := by
  obtain ⟨s,h⟩ := F.retain_volume k p q
  by_contra! bad
  exact closed (F.hide s h bad.1 bad.2 (F.blind_volume p q s bad.1 bad.2))

theorem dichotomy [Nonempty n] (k : F.Keeps T) (p : i ≠ a) (q : b ≠ j) :
    F.Hidden T ∨ ∃ i a c b j d, Third i a c ∧ Third b j d ∧
      (F.volume i a c b j d = 1 ∨ F.volume i a c b j d = -1) := by
  by_cases h : F.Hidden T
  · exact Or.inl h
  obtain ⟨⟨u,v,w,hg⟩,⟨r,s,t,hl⟩⟩ := F.three k p q h
  exact Or.inr ⟨u,v,w,r,s,t,hg,hl,F.orientation k hg hl h⟩

end
end Distinctions.Observer.Witness.Pair
