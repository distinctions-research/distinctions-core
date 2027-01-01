module

public import Distinctions.Observer.WitnessOrientation

@[expose] public section

/-!
# Balancing the two orientations

Even if the relative volume is transient, the product of four retained
axes is sharp. Weight both volume sectors equally at launch. Within this
balanced ensemble the product is invisible to every listed report.
-/
namespace Distinctions.Observer.Witness.Pair
open Matrix
noncomputable section
variable {n ι κ : Type} [Fintype n] [DecidableEq n]
variable (F : Pair ι κ n) {i a c : ι} {b j d : κ} {T : Channel n}

def balance (C : Mat n) := normState (1+C) + normState (1+ -C)

theorem balance_comm {X C : Mat n} (h : Com X C) : Com X (balance C) := by
  unfold Com at *
  simp only [balance, normState, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul,
    mul_one, one_mul, mul_neg, neg_mul, h]

theorem balance_pos {C W : Mat n} (c : Sharp C) (w : Sharp W) (e : Com C W)
    (yes : C ≠ 1) (no : C ≠ -1) :
    PosSemidef (balance C * (1+W)) := by
  have pc := trace_pos c.sector (show 1+C ≠ 0 by
    rw [add_comm, Ne, add_eq_zero_iff_eq_neg]; exact no)
  have nc := trace_pos c.neg.sector (show 1+ -C ≠ 0 by
    rw [add_comm, Ne, add_eq_zero_iff_eq_neg]; exact fun h => yes (neg_injective h))
  unfold Com at e
  rw [balance, add_mul, normState, normState, Matrix.smul_mul, Matrix.smul_mul]
  exact (positive_scale (joint c w e) _ (inv_nonneg.mpr pc.le)).add
    (positive_scale (joint c.neg w (by rw [neg_mul, mul_neg, e])) _ (inv_nonneg.mpr nc.le))

theorem balance_trace {C : Mat n} (s : Sharp C) (yes : C ≠ 1) (no : C ≠ -1) :
    (balance C).trace = 2 ∧ (balance C * C).trace = 0 := by
  obtain ⟨u,h⟩ := sector_answers s no
  obtain ⟨v,g⟩ := sector_answers s.neg (fun e => yes (neg_injective e))
  rw [mul_neg, trace_neg] at g
  unfold balance
  rw [add_mul, trace_add, trace_add, u.2, v.2, h]
  constructor <;> linarith

/-- The balancing density need only commute with the four tested axes. -/
theorem orthogonal (p : Third i a c) (q : Third b j d)
    (S : Mat n) (g : ∀ t, Com (F.G t) S) (l : ∀ u, Com (F.L u) S)
    (zero : (S * F.volume i a c b j d).trace = 0) :
    ∀ Y, F.model.Span Y → (S * F.model.W i a b j * Y).trace = 0 := by
  let D := S * F.model.W i a b j
  have gi : Anti (F.G i) D := F.model.com_anti (g i) (F.model.first_minus p.1 _ _)
  have ga : Anti (F.G a) D := F.model.com_anti (g a) (F.model.second_minus p.1 _ _)
  have lb : Anti (F.L b) D := by
    unfold D
    rw [← F.model.swap_W]
    exact F.model.com_anti (l b) (F.model.swap.first_minus q.1 _ _)
  have lj : Anti (F.L j) D := by
    unfold D
    rw [← F.model.swap_W]
    exact F.model.com_anti (l j) (F.model.swap.second_minus q.1 _ _)
  have vanish {X Y : Mat n} (h : Sharp X) (d : Anti X D) (y : Com X Y) :
      (D*Y).trace = 0 := F.model.anti_trace h.sq (F.model.anti_com d y)
  intro Y span
  induction span with
  | one => exact vanish (F.g i) gi (by change F.G i * 1 = 1 * F.G i; simp)
  | g t => exact vanish (F.l b) lb (Eq.symm (F.gl t b))
  | l t => exact vanish (F.g i) gi (F.gl i t)
  | gl t u =>
    rcases p.2.2.2 t with rfl|rfl|rfl
    · exact vanish (F.g _) gi (F.model.com_com rfl (F.gl _ _))
    · exact vanish (F.g _) ga (F.model.com_com rfl (F.gl _ _))
    rcases q.2.2.2 u with rfl|rfl|rfl
    · exact vanish (F.l _) lb (F.model.com_com (Eq.symm (F.gl _ _)) rfl)
    · exact vanish (F.l _) lj (F.model.com_com (Eq.symm (F.gl _ _)) rfl)
    rw [mul_assoc]; exact zero
  | add _ _ hx hy => rw [mul_add, trace_add, hx, hy, zero_add]
  | scale r _ hx =>
    change (D * (r • _)).trace = _
    rw [Matrix.mul_smul, trace_smul, hx, smul_zero]

end
end Distinctions.Observer.Witness.Pair
