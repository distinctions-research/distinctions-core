module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
The finite bookkeeping behind the odd circular lift.
Signs use additive parity. A word of sheets p contributes p_i - ∑ p.
Ranks are zero-based. Seam and crossing hypotheses describe elementary
changes of the physical and lifted orders, separately from continuity
of any continuous trajectories or the law of an observation time.
-/
namespace OddRing

abbrev Bit := ZMod 2
abbrev Word (n : ℕ) := Fin n → Bit
abbrev Order (n : ℕ) := Equiv.Perm (Fin n)

variable {n : ℕ}

theorem twice (x : Bit) : x + x = 0 := by
  rw [← two_mul, show (2 : Bit) = 0 by decide, zero_mul]

theorem odd_bit (h : Odd n) : (n : Bit) = 1 := by
  obtain ⟨k,rfl⟩ := h
  simp [two_mul, twice]

def total (p : Word n) : Bit := ∑ i, p i
def shift (p : Word n) (c : Bit) : Word n := fun i => p i + c

theorem total_shift (h : Odd n) (p : Word n) (c : Bit) :
    total (shift p c) = total p + c := by
  simp [total, shift, Finset.sum_add_distrib, nsmul_eq_mul, odd_bit h]

def base (r : Order n) (ε : Bit) : Word n := fun i => ε + ((r i).val : Bit)
def sign (r : Order n) (ε : Bit) (p : Word n) : Word n :=
  fun i => base r ε i + p i - total p

theorem parity (h : Odd n) (r : Order n) (ε : Bit) (p : Word n) :
    total (sign r ε p) = total (base r ε) := by
  simp [total, sign, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    nsmul_eq_mul, odd_bit h]

theorem shift_iff (h : Odd n) (r : Order n) (ε : Bit) (p q : Word n) :
    sign r ε p = sign r ε q ↔ ∃ c : Bit, q = shift p c := by
  constructor
  · intro e
    refine ⟨total q - total p, ?_⟩
    funext i
    have t := congrFun e i
    simp only [sign] at t
    unfold shift
    calc
      q i = (base r ε i + q i - total q) - base r ε i + total q := by abel
      _ = _ := by rw [← t]; abel
  · rintro ⟨c,rfl⟩
    funext i
    simp only [sign, total_shift h, shift]
    abel


theorem base_parity (h : Odd n) (r : Order n) (ε : Bit) :
    total (base r ε) = ε + ∑ i : Fin n, (i.val : Bit) := by
  have s := Equiv.sum_comp r (fun i : Fin n => (i.val : Bit))
  simp [base, total, Finset.sum_add_distrib, nsmul_eq_mul, odd_bit h, s]

/-- The spare bit is exactly the choice of both sheets together. -/
def sheetEquiv (h : Odd n) (r : Order n) (ε : Bit) :
    Word n ≃ ({s : Word n // total s = total (base r ε)} × Bit) where
  toFun p := (⟨sign r ε p, parity h r ε p⟩, total p)
  invFun z := shift (fun i => z.1.val i - base r ε i) z.2
  left_inv p := by
    funext i
    simp only [shift, sign]
    abel
  right_inv z := by
    have s : total (fun i => z.1.val i - base r ε i) = 0 := by
      unfold total
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr z.1.property
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simp only [sign, total_shift h, s, zero_add, shift]
      abel
    · simp only [total_shift h, s, zero_add]

/-- A bit for each body's winding, reduced modulo two. -/
theorem winding (h : Odd n) (r : Order n) (ε : Bit) (p w : Word n) (i : Fin n) :
    sign r ε (fun j => p j + w j) i =
      (ε + p i - total p) + ((r i).val : Bit) + (n : Bit) * w i - total w := by
  simp only [sign, base, odd_bit h, one_mul, total, Finset.sum_add_distrib]
  abel

theorem opposite (s t : Bit) : s ≠ t ↔ t = s + 1 := by
  revert s t
  decide

/-- At a base crossing the first body is immediately left of the second. -/
def Adjacent (r : Order n) (i j : Fin n) : Prop :=
  (r j).val = (r i).val + 1

theorem meet_iff (r : Order n) (ε : Bit) (p : Word n) (i j : Fin n)
    (adj : Adjacent r i j) :
    sign r ε p i ≠ sign r ε p j ↔ p i = p j := by
  unfold Adjacent at adj
  rw [opposite]
  simp only [sign, base, adj, Nat.cast_add, Nat.cast_one]
  constructor
  · intro e
    apply add_left_cancel (a := ε + ((r i).val : Bit) - total p + 1)
    calc
      _ = ε + ↑(r i).val + p i - total p + 1 := by abel
      _ = _ := by rw [← e]; abel
  · intro e
    rw [e]
    abel


def toggle (p : Word n) (i : Fin n) : Word n :=
  fun j => p j + if j = i then 1 else 0

theorem total_toggle (p : Word n) (i : Fin n) :
    total (toggle p i) = total p + 1 := by
  simp [total, toggle, Finset.sum_add_distrib]

/-- One carrier goes from last to first. No collision occurs at the seam. -/
def Seam (r r' : Order n) (i : Fin n) : Prop :=
  (r i).val + 1 = n ∧ (r' i).val = 0 ∧
    ∀ j, j ≠ i → (r' j).val = (r j).val + 1

theorem seam_sign (h : Odd n) (r r' : Order n) (ε : Bit) (p : Word n)
    (i : Fin n) (move : Seam r r' i) :
    sign r' ε (toggle p i) = sign r ε p := by
  funext j
  simp only [sign, total_toggle, base]
  by_cases e : j = i
  · subst j
    have t : ((r i).val : Bit) + 1 = 1 := by
      rw [← Nat.cast_add_one, move.1, odd_bit h]
    have z : ((r i).val : Bit) = 0 := by
      apply add_right_cancel (b := (1 : Bit))
      simpa using t
    simp [toggle, move.2.1, z, ← add_assoc]
  · simp only [toggle, ite_eq_right e, move.2.2 j e, Nat.cast_add, Nat.cast_one]
    abel

def slot (r : Order n) (w : ZMod n) (i : Fin n) : ZMod n :=
  ((r i).val : ZMod n) - w

theorem seam_slot (r r' : Order n) (w : ZMod n)
    (i : Fin n) (move : Seam r r' i) :
    slot r' (w+1) = slot r w := by
  funext j
  have u : ((r' j).val : ZMod n) = ↑(r j).val + 1 := by
    by_cases e : j = i
    · subst j
      rw [← Nat.cast_add_one, move.1, move.2.1, Nat.cast_zero, ZMod.natCast_self]
    · rw [move.2.2 j e, Nat.cast_add_one]
  simp only [slot, u]
  abel

/-- For a fixed cover order and tracked body, the winding is the only
remaining choice. Every marker slot has a unique winding. -/
theorem slot_winding (r : Order n) (i : Fin n) (a : ZMod n) :
    ∃! w, slot r w i = a := by
  refine ⟨↑(r i).val - a, ?_, ?_⟩
  · unfold slot
    abel
  · intro w eq
    unfold slot at eq
    rw [← eq]
    abel


/-- The physical crossing swaps adjacent zero-based ranks. -/
def cross (r : Order n) (i j : Fin n) : Order n := (Equiv.swap i j).trans r

theorem cross_sign (r : Order n) (ε : Bit) (p : Word n) (i j : Fin n)
    (adj : Adjacent r i j) :
    sign (cross r i j) ε p i = sign r ε p i + 1 ∧
    sign (cross r i j) ε p j = sign r ε p j + 1 ∧
    ∀ k, k ≠ i → k ≠ j → sign (cross r i j) ε p k = sign r ε p k := by
  unfold Adjacent at adj
  constructor
  · simp only [sign, base, cross, Equiv.trans_apply, Equiv.swap_apply_left,
      adj, Nat.cast_add_one]
    abel
  constructor
  · simp only [sign, base, cross, Equiv.trans_apply, Equiv.swap_apply_right,
      adj, Nat.cast_add_one]
    have h : ∀ a b c : Bit, a + b - c = a + 1 + b - c + 1 := by decide
    rw [← add_assoc, h]
  · intro k u v
    simp only [sign, base, cross, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne u v]

/-- Stable sorting by sheet, with the base rank as tie breaker. -/
def key (r : Order n) (p : Word n) (i : Fin n) : ℕ :=
  (r i).val + if p i = 0 then 0 else n

def rank (r : Order n) (p : Word n) (i : Fin n) : ℕ :=
  ∑ j : Fin n, if key r p j < key r p i then 1 else 0

theorem key_inj (r : Order n) (p : Word n) : Function.Injective (key r p) := by
  intro i j eq
  apply r.injective
  apply Fin.ext
  unfold key at eq
  split at eq <;> split at eq <;> omega

theorem rank_bound (r : Order n) (p : Word n) (i : Fin n) :
    rank r p i < n := by
  have s : rank r p i < ∑ _j : Fin n, (1 : ℕ) := by
    apply Finset.sum_lt_sum
    · intro j _
      split <;> omega
    · exact ⟨i, Finset.mem_univ _, by simp⟩
  simpa using s

theorem rank_strict (r : Order n) (p : Word n) (i j : Fin n)
    (h : key r p i < key r p j) : rank r p i < rank r p j := by
  apply Finset.sum_lt_sum
  · intro k _
    split <;> split <;> omega
  · exact ⟨i, Finset.mem_univ _, by simp [h]⟩

noncomputable def lifted (r : Order n) (p : Word n) : Order n :=
  Equiv.ofBijective (fun i => (⟨rank r p i, rank_bound r p i⟩ : Fin n))
    (Finite.injective_iff_bijective.mp (by
      intro i j e
      have eq : rank r p i = rank r p j := congrArg Fin.val e
      rcases lt_trichotomy (key r p i) (key r p j) with h|h|h
      · have := rank_strict r p i j h
        omega
      · exact key_inj r p h
      · have := rank_strict r p j i h
        omega))


theorem cross_meet (r : Order n) (p : Word n) (i j : Fin n)
    (same : p i = p j) :
    lifted (cross r i j) p = cross (lifted r p) i j := by
  have e : ∀ k, p k = p (Equiv.swap i j k) := by
    intro k
    by_cases a : k = i
    · simpa [a]
    by_cases b : k = j
    · simpa [b] using same.symm
    · rw [Equiv.swap_apply_of_ne_of_ne a b]
  have f : ∀ k, key (cross r i j) p k = key r p (Equiv.swap i j k) := by
    intro k
    simp only [key, cross, Equiv.trans_apply, ← e]
  apply Equiv.ext
  intro k
  apply Fin.ext
  change rank (cross r i j) p k = rank r p (Equiv.swap i j k)
  simp only [rank, f]
  exact Equiv.sum_comp (Equiv.swap i j)
    (fun b => if key r p b < key r p (Equiv.swap i j k) then 1 else 0)

theorem cross_away (r : Order n) (i j a b : Fin n)
    (adj : Adjacent r i j)
    (h1 : ¬(a = i ∧ b = j)) (h2 : ¬(a = j ∧ b = i)) :
    (cross r i j a).val < (cross r i j b).val ↔ (r a).val < (r b).val := by
  unfold Adjacent at adj
  have hi : (r a).val = (r i).val ↔ a = i := Fin.val_inj.trans r.injective.eq_iff
  have hj : (r a).val = (r j).val ↔ a = j := Fin.val_inj.trans r.injective.eq_iff
  have ki : (r b).val = (r i).val ↔ b = i := Fin.val_inj.trans r.injective.eq_iff
  have kj : (r b).val = (r j).val ↔ b = j := Fin.val_inj.trans r.injective.eq_iff
  simp only [cross, Equiv.trans_apply, Equiv.swap_apply_def]
  repeat' split
  all_goals omega


theorem cross_miss (r : Order n) (p : Word n) (i j : Fin n)
    (adj : Adjacent r i j) (diff : p i ≠ p j) :
    lifted (cross r i j) p = lifted r p := by
  have before : ∀ a b, key (cross r i j) p a < key (cross r i j) p b ↔
      key r p a < key r p b := by
    intro a b
    by_cases h : p a = p b
    · have h1 : ¬(a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact diff h
      have h2 : ¬(a = j ∧ b = i) := by
        rintro ⟨rfl, rfl⟩
        exact diff h.symm
      simp only [key, h, add_lt_add_iff_right]
      exact cross_away r i j a b adj h1 h2
    · have x : ∀ c d : Bit, c ≠ 0 → d ≠ 0 → c = d := by decide
      unfold key
      split <;> split <;> first | omega | (exfalso; apply h; exact Eq.trans (by assumption : p a = 0) (by assumption : p b = 0).symm) | (exfalso; apply h; apply x <;> assumption)
  apply Equiv.ext
  intro k
  apply Fin.ext
  change rank (cross r i j) p k = rank r p k
  simp only [rank, before]

/-- At a base crossing, exactly the unlike pair swaps roles. All other
payloads keep their slots. No order assumption on the lifted points. -/
theorem cross_jobs (r : Order n) (p : Word n) (ε : Bit) (w : ZMod n)
    (i j : Fin n) (adj : Adjacent r i j) :
    slot (lifted (cross r i j) p) w =
      if sign r ε p i ≠ sign r ε p j then
        (slot (lifted r p) w) ∘ Equiv.swap i j
      else slot (lifted r p) w := by
  by_cases h : p i = p j
  · rw [ite_eq_left ((meet_iff r ε p i j adj).mpr h), cross_meet r p i j h]
    rfl
  · rw [ite_eq_right (mt (meet_iff r ε p i j adj).mp h), cross_miss r p i j adj h]


theorem key_step (r r' : Order n) (p : Word n) (i : Fin n)
    (move : Seam r r' i) (j : Fin n) (ne : j ≠ i) :
    key r' (toggle p i) j = key r p j + 1 := by
  simp only [key, toggle, ite_eq_right ne, add_zero, move.2.2 j ne]
  omega

theorem first_sheet (r r' : Order n) (p : Word n) (i : Fin n)
    (move : Seam r r' i) (zero : p i = 0) :
    lifted r' (toggle p i) = lifted r p := by
  have step : ∀ j, key r' (toggle p i) j = key r p j + 1 := by
    intro j
    by_cases e : j = i
    · subst j
      simp [key, toggle, move.2.1, zero, move.1]
    · exact key_step r r' p i move j e
  apply Equiv.ext
  intro j
  apply Fin.ext
  change rank r' (toggle p i) j = rank r p j
  simp [rank, step]

theorem second_sheet (r r' : Order n) (p : Word n) (i : Fin n)
    (move : Seam r r' i) (one : p i ≠ 0) :
    Seam (lifted r p) (lifted r' (toggle p i)) i := by
  have least : key r' (toggle p i) i = 0 := by
    have f : ∀ b : Bit, b ≠ 0 → b+1=0 := by decide
    simp [key, toggle, move.2.1, f _ one]
  have most : ∀ j, j ≠ i → key r p j < key r p i := by
    intro j ne
    have d : (r j).val ≠ (r i).val := fun e => ne (r.injective (Fin.ext e))
    have := move.1
    simp only [key, ite_eq_right one]
    split <;> omega
  have single : (1 : ℕ) = ∑ j : Fin n, if j = i then 1 else 0 := by simp
  constructor
  · change rank r p i + 1 = n
    unfold rank
    rw [single, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _j : Fin n, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases e : j = i
        · simp [e]
        · simp [e, most j e]
      _ = _ := by simp
  constructor
  · change rank r' (toggle p i) i = 0
    simp [rank, least]
  · intro j ne
    change rank r' (toggle p i) j = rank r p j + 1
    unfold rank
    rw [single, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have jstep := key_step r r' p i move j ne
    by_cases eq : k = i
    · subst k
      have t := not_lt.mpr (most j ne).le
      simp [least, jstep, t]
    · simp [eq, key_step r r' p i move k eq, jstep]


/-- A base seam is silent on signs and jobs. Increment net winding exactly
when the selected point passes the seam of the double cover. -/
theorem seam (h : Odd n) (r r' : Order n) (ε : Bit) (p : Word n)
    (i : Fin n) (move : Seam r r' i) (w : ZMod n) :
    sign r' ε (toggle p i) = sign r ε p ∧
    slot (lifted r' (toggle p i)) (if p i = 0 then w else w+1) =
      slot (lifted r p) w := by
  refine ⟨seam_sign h r r' ε p i move, ?_⟩
  by_cases e : p i = 0
  · rw [ite_eq_left e, first_sheet r r' p i move e]
  · rw [ite_eq_right e]
    exact seam_slot _ _ w i (second_sheet r r' p i move e)

/-- Relative winding changes by one between two successive passages.
This is its finite parity consequence for the pair. -/
theorem alternate (r r' : Order n) (ε : Bit) (p q : Word n) (i j : Fin n)
    (before : Adjacent r i j) (after : Adjacent r' i j)
    (oddStep : q i - q j = p i - p j + 1) :
    sign r' ε q i ≠ sign r' ε q j ↔ sign r ε p i = sign r ε p j := by
  have e : (sign r ε p i = sign r ε p j) ↔ p i ≠ p j :=
    not_not.symm.trans (not_congr (meet_iff r ε p i j before))
  rw [e, meet_iff r' ε q i j after]
  have f : ∀ a b c d : Bit, c - d = a - b + 1 → (c = d ↔ a ≠ b) := by decide
  exact f _ _ _ _ oddStep

theorem slot_unique (r : Order n) (w : ZMod n) (i j : Fin n)
    (e : slot r w i = slot r w j) : i = j := by
  have h : (↑(r i).val : ZMod n) = ↑(r j).val := sub_left_injective e
  have t := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (r i).isLt, ZMod.val_natCast_of_lt (r j).isLt] at t
  exact r.injective (Fin.ext t)


theorem slot_onto (r : Order n) (w : ZMod n) (a : ZMod n) (nz : n ≠ 0) :
    ∃! i, slot r w i = a := by
  let _ : NeZero n := ⟨nz⟩
  let b : Fin n := ⟨(a+w).val, ZMod.val_lt _⟩
  refine ⟨r.symm b, ?_, ?_⟩
  · change ((r (r.symm b)).val : ZMod n) - w = a
    rw [r.apply_symm_apply]
    change ((a+w).val : ZMod n) - w = a
    rw [ZMod.natCast_zmod_val, add_sub_cancel_right]
  · intro i e
    apply r.injective
    rw [r.apply_symm_apply]
    apply Fin.ext
    change (r i).val = (a+w).val
    unfold slot at e
    rw [← e, sub_add_cancel, ZMod.val_natCast_of_lt (r i).isLt]

/-- Every parity-legal word and every specified marker site have exactly
one sheet and winding pair after fixing the common sheet bit c. -/
theorem chamber (h : Odd n) (r : Order n) (ε : Bit) (s : Word n)
    (legal : total s = total (base r ε)) (i : Fin n) (c : Bit) :
    ∃! z : Word n × ZMod n, sign r ε z.1 = s ∧ total z.1 = c ∧
      slot (lifted r z.1) z.2 i = 0 := by
  obtain ⟨p, ep⟩ := (sheetEquiv h r ε).surjective (⟨s,legal⟩,c)
  obtain ⟨w, ew, unique⟩ := slot_winding (lifted r p) i 0
  have e₁ : sign r ε p = s := congrArg (fun x => x.1.val) ep
  have e₂ : total p = c := congrArg Prod.snd ep
  refine ⟨(p,w), ⟨e₁,e₂,ew⟩, ?_⟩
  rintro ⟨q,u⟩ ⟨sq,tq,su⟩
  have eq : q = p := by
    apply (sheetEquiv h r ε).injective
    rw [ep]
    exact Prod.ext (Subtype.ext sq) tq
  subst q
  exact Prod.ext rfl (unique u su)


end OddRing

#print axioms OddRing.parity
#print axioms OddRing.base_parity
#print axioms OddRing.shift_iff
#print axioms OddRing.sheetEquiv
#print axioms OddRing.winding
#print axioms OddRing.meet_iff
#print axioms OddRing.cross_sign
#print axioms OddRing.cross_jobs
#print axioms OddRing.seam
#print axioms OddRing.alternate
#print axioms OddRing.slot_onto
#print axioms OddRing.chamber
