module

public import Distinctions.Observer.RenewalUpdate
public import Distinctions.Observer.RenewalLocal

@[expose] public section

/-!
# Moving the origin of a prepared row

The marker at the start of a block can lie up to 68 sites to the left.
The last trit probe lies 57 sites to its right. Together these give a
uniform observation window, even when the two rows use different origins.
-/

noncomputable section
namespace Distinctions.Observer.Renewal.Sweep

theorem locate_shift (v : ℤ → Cell) (r i k : ℤ) :
    covers (shift r (row v)).1 i k ↔ r+k = 69*((r+i)/69) := by
  rw [← locate v (r+i) (r+k)]
  simp only [covers, start, shift, add_assoc, add_le_add_iff_left, add_lt_add_iff_left]

theorem load_shift (x : Line) (r k : ℤ) :
    loadCell (shift r x) k = loadCell x (r+k) := by
  simp only [loadCell, sample, shift, add_assoc]

theorem applyAt_shifted_row (v : ℤ → Cell) (f : Law) (r i k : ℤ)
    (h : covers (shift r (row v)).1 i k) :
    applyAt f (shift r (row v)) i =
      (word (f k (loadCell (shift r (row v)) k)).2 (i-k),
        if i = k then (f k (loadCell (shift r (row v)) k)).1
        else (shift r (row v)).2 i) := by
  have e : ∃ j, covers (shift r (row v)).1 i j := ⟨k,h⟩
  have eq : e.choose = k := add_left_cancel
    (((locate_shift v r i _).mp e.choose_spec).trans ((locate_shift v r i _).mp h).symm)
  rw [applyAt,dif_pos e]
  simp only [eq]

/-- Both the line and the spatially varying rule move together. -/
theorem update_shift (v : ℤ → Cell) (f : Law) (r : ℤ) :
    update (fun i => f (r+i)) (shift r (row v)) = shift r (update f (row v)) := by
  have eq (i : ℤ) :
      applyAt (fun j => f (r+j)) (shift r (row v)) i = applyAt f (row v) (r+i) := by
    let k := 69*((r+i)/69)-r
    have h : covers (shift r (row v)).1 i k :=
      (locate_shift v r i k).mpr (by unfold k; omega)
    have e : ∃ j, covers (row v).1 (r+i) j := ⟨_,(locate v (r+i) _).mpr rfl⟩
    have p : e.choose = r+k :=
      ((locate v (r+i) _).mp e.choose_spec).trans ((locate_shift v r i k).mp h).symm
    rw [applyAt_shifted_row v _ r i k h, applyAt, dif_pos e]
    simp only [p,load_shift,add_sub_add_left_eq_sub,add_right_inj]
    rfl
  exact Prod.ext (funext fun i => congrArg Prod.fst (eq i))
    (funext fun i => congrArg Prod.snd (eq i))

/-- A fixed laboratory rule is sampled at the shifted block starts. -/
theorem update_shifted_row (v : ℤ → Cell) (f : Law) (r : ℤ) :
    update f (shift r (row v)) = shift r (row (fun n => f (69*n-r) (v n))) := by
  simpa only [add_sub_cancel_left,update_row] using
    update_shift v (fun j => f (j-r)) r

/-- No phase information is needed beyond the window. The two rows
may have independent shifts and independent rules outside it. -/
theorem local_applyAt {v w : ℤ → Cell} {r s i : ℤ} {f g : Law}
    (h : ∀ j, i-68 ≤ j → j ≤ i+57 →
      (shift r (row v)).1 j = (shift s (row w)).1 j ∧
      (shift r (row v)).2 j = (shift s (row w)).2 j ∧ f j = g j) :
    applyAt f (shift r (row v)) i = applyAt g (shift s (row w)) i := by
  obtain ⟨k, hk⟩ : ∃ k, covers (shift r (row v)).1 i k :=
    ⟨69*((r+i)/69)-r,(locate_shift v r i _).mpr (by omega)⟩
  obtain ⟨hs,lo,hi⟩ := hk
  have p := h k (by omega) (by omega)
  have ht : start (shift s (row w)).1 k := by
    refine ⟨p.1.symm.trans hs.1,?_⟩
    intro j
    rw [← (h (k + (j.val+1 : ℕ)) (by omega) (by omega)).1]
    exact hs.2 j
  have hl : loadCell (shift r (row v)) k = loadCell (shift s (row w)) k := by
    unfold loadCell sample
    rw [p.2.1,(h (k+12) (by omega) (by omega)).1,(h (k+27) (by omega) (by omega)).1,
      (h (k+42) (by omega) (by omega)).1,(h (k+57) (by omega) (by omega)).1]
  rw [applyAt_shifted_row v f r i k ⟨hs,lo,hi⟩,applyAt_shifted_row w g s i k ⟨ht,lo,hi⟩,
    hl,p.2.2,(h i (by omega) (by omega)).2.1]

/-- Forward and inverse updates cancel at every origin, with fields
indexed in the laboratory coordinates. -/
theorem undo_shifted_row (u s : Tape) (v : ℤ → Cell) (r : ℤ) :
    update (undo u s) (update (event u s) (shift r (row v))) = shift r (row v) ∧
    update (event u s) (update (undo u s) (shift r (row v))) = shift r (row v) := by
  obtain ⟨h,g⟩ := undo_row (fun j => u (j-r)) (fun j => s (j-r)) v
  simp only [update_row] at h g
  simp only [update_shifted_row]
  exact ⟨congrArg (shift r) h,congrArg (shift r) g⟩

end Distinctions.Observer.Renewal.Sweep
