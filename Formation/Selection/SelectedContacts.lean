module

public import Std

@[expose] public section

/-!
Finite contact geometry and the information in changes of the permanent records.
Cells have labels 0,...,n-1 and the two colors each use these labels.
The table coordinate k is a natural representative on the vacancy orbit.
The argument does not require the spectral or dynamical estimates.
-/
namespace SelectedContacts

/-- A mobile edge moves by the quotient or one more on the suffix. -/
def partner (n k i : Nat) : Nat :=
  (i + k / (n - 1) + if i + k % (n - 1) ≥ n then 1 else 0) % n

/-- A black claimant other than zero repeats one of its permanent edges. -/
def Duplicate (n k : Nat) : Prop :=
  ∃ i, 1 ≤ i ∧ i < n ∧ (partner n k i = i ∨ partner n k i = (i + 1) % n)

/-- Incidence between black i and white j. Parallel edges give one neighbor. -/
def Edge (n k i j : Nat) : Prop :=
  i < n ∧ j < n ∧ (j = i ∨ j = (i + 1) % n ∨ (1 ≤ i ∧ j = partner n k i))

/-- Same-color part of the closed radius-two ball, including the center.
    White roots share a black neighbor. Black roots share a white neighbor. -/
def WithinTwo (n k : Nat) (white : Bool) (x y : Nat) : Prop :=
  x < n ∧ y < n ∧ (x = y ∨ ∃ z,
    if white then Edge n k z x ∧ Edge n k z y
    else Edge n k x z ∧ Edge n k y z)

variable {n k i j x y : Nat}

/-- Integer form of the vacancy formula, including wraparound. -/
theorem mobile_offset (n k i : Nat) :
    ∃ b : Int, 0 ≤ b ∧ b ≤ 1 ∧
      (partner n k i : Int) = ((i : Int) + ↑(k / (n - 1)) + b) % (n : Int) := by
  unfold partner
  split
  · exact ⟨1, by decide, by decide, by simp [Int.natCast_emod]⟩
  · exact ⟨0, by decide, by decide, by simp [Int.natCast_emod]⟩

theorem permanent_offset (hi : i < n) (h : j = i ∨ j = (i + 1) % n) :
    ∃ t : Int, 0 ≤ t ∧ t ≤ 1 ∧
      (j : Int) = ((i : Int) + t) % (n : Int) := by
  rcases h with rfl | rfl
  · exact ⟨0, by decide, by decide, by rw [Int.add_zero, Int.emod_eq_of_lt (by omega) (by omega)]⟩
  · exact ⟨1, by decide, by decide, by simp [Int.natCast_emod]⟩

/-- A duplicate fixes a representative of the quotient in {-1,0,1}. -/
theorem duplicate_shift (dup : Duplicate n k) :
    ∃ s : Int, -1 ≤ s ∧ s ≤ 1 ∧
      (↑(k / (n - 1)) : Int) % (n : Int) = s % (n : Int) := by
  obtain ⟨a, _, ha, h⟩ := dup
  obtain ⟨b, b0, b1, hb⟩ := mobile_offset n k a
  obtain ⟨t, t0, t1, ht⟩ := permanent_offset ha h
  refine ⟨t - b, by omega, by omega, ?_⟩
  have e := hb.symm.trans ht
  rw [Int.add_assoc, Int.emod_add_cancel_left] at e
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at e ⊢
  rw [show (↑(k / (n - 1)) : Int) - (t - b) = ↑(k / (n - 1)) + b - t by omega]
  exact e

/-- One common run of *three* consecutive offsets covers the entire table. -/
theorem three_offsets (dup : Duplicate n k) :
    ∃ a : Int, -1 ≤ a ∧ a ≤ 0 ∧ ∀ i j, Edge n k i j →
      ∃ d : Int, a ≤ d ∧ d ≤ a + 2 ∧ (j : Int) = ((i : Int) + d) % (n : Int) := by
  obtain ⟨s, sl, sh, hs⟩ := duplicate_shift dup
  let a := min s 0
  have lo : -1 ≤ a := by unfold a; omega
  have hi : a ≤ 0 := by unfold a; omega
  refine ⟨a, lo, hi, ?_⟩
  rintro u v ⟨hu, _, h⟩
  rcases or_assoc.mpr h with hp | ⟨_, rfl⟩
  · obtain ⟨t, t0, t1, ht⟩ := permanent_offset hu hp
    exact ⟨t, by omega, by omega, ht⟩
  obtain ⟨b, b0, b1, hb⟩ := mobile_offset n k u
  refine ⟨s+b, by unfold a; omega, by unfold a; omega, ?_⟩
  rw [hb, Int.add_assoc, Int.emod_add_cancel_left, ← Int.emod_add_emod, hs,
    Int.emod_add_emod]

/-- Two successive contacts change the index by the difference of their offsets. -/
theorem two_step (dup : Duplicate n k) {white : Bool} (path : WithinTwo n k white x y) :
    ∃ d : Int, -2 ≤ d ∧ d ≤ 2 ∧ (y : Int) = ((x : Int) + d) % (n : Int) := by
  obtain ⟨a, _, _, ha⟩ := three_offsets dup
  obtain ⟨_, hy, s⟩ := path
  have red : (y : Int) % (n : Int) = y := Int.emod_eq_of_lt (by omega) (by omega)
  rcases s with rfl | ⟨z, h⟩
  · exact ⟨0, by decide, by decide, by rw [Int.add_zero, red]⟩
  split at h
  · obtain ⟨d, dl, dh, hd⟩ := ha _ _ h.1
    obtain ⟨e, el, eh, he⟩ := ha _ _ h.2
    refine ⟨e-d, by omega, by omega, ?_⟩
    rw [hd, Int.emod_add_emod, show (z : Int) + d + (e-d) = z + e by omega, he]
  · obtain ⟨d, dl, dh, hd⟩ := ha _ _ h.1
    obtain ⟨e, el, eh, he⟩ := ha _ _ h.2
    have pe := he.symm.trans hd
    refine ⟨d-e, by omega, by omega, ?_⟩
    calc
      _ = ((y : Int) + e + -e) % (n : Int) := by rw [Int.add_neg_cancel_right, red]
      _ = ((x : Int) + d + -e) % (n : Int) := by
        rw [← Int.emod_add_emod, pe, Int.emod_add_emod]
      _ = _ := by rw [Int.add_assoc, Int.sub_eq_add_neg]

/-- A list of candidate labels need not itself be free of repetitions. -/
private theorem length_bound {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a l ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have ma : a ∈ ys := sub (by simp)
    have tail := ih (ys := ys.erase a) rest (by
      intro b mb
      have ne : b ≠ a := by rintro rfl; exact fresh mb
      rw [List.mem_erase_of_ne ne]
      exact sub (List.mem_cons.mpr (Or.inr mb)))
    rw [List.length_erase_of_mem ma] at tail
    have := List.length_pos_of_mem ma
    rw [List.length_cons]
    omega

/-- In either color there are at most five distinct sites, counting the root. -/
theorem at_most_five (dup : Duplicate n k) {white : Bool} {xs : List Nat}
    (nd : xs.Nodup) (near : ∀ y ∈ xs, WithinTwo n k white x y) : xs.length ≤ 5 := by
  let labels := (List.range 5).map fun b => (((x : Int) + (↑b - 2)) % (n : Int)).toNat
  have len : labels.length = 5 := by simp [labels]
  rw [← len]
  apply length_bound nd
  intro y hy
  obtain ⟨d, dl, dh, hd⟩ := two_step dup (near y hy)
  refine List.mem_map.mpr ⟨(d+2).toNat, List.mem_range.mpr (by omega), ?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ d + 2),
      show d + 2 - 2 = d by omega, ← hd]
  omega

/-- A necessary property of any isometric radius-two honeycomb chart is the
    existence of its seven distinct same-color vertices in this ball. -/
theorem seven_excludes_duplicates {white : Bool} {xs : List Nat} (nd : xs.Nodup)
    (near : ∀ y ∈ xs, WithinTwo n k white x y) (seven : 7 ≤ xs.length) :
    ¬ Duplicate n k := by
  intro dup
  have := at_most_five dup nd near
  omega

/-! The permanent record comparison cancels its black endpoint. -/

/-- Differential signal associated to a word of white occupation changes. -/
def comparisons (n : Nat) (w : Nat → Bool) (i : Nat) : Bool := w i ^^ w ((i+1) % n)

/-- Allow arbitrary initial records p,q and black change b. -/
theorem local_change (p q b left right : Bool) :
    (((p ^^ (b ^^ left)) ^^ (q ^^ (b ^^ right))) ^^ (p ^^ q)) = (left ^^ right) := by
  cases p <;> cases q <;> cases b <;> cases left <;> cases right <;> rfl

private theorem xor_step (a b c d g : Bool) (h : (a ^^ b) = (c ^^ d)) (e : c = (a ^^ g)) :
    d = (b ^^ g) := by
  subst c
  cases a <;> cases b <;> cases d <;> cases g <;> first | rfl | contradiction

private theorem xor_both (a b g : Bool) : (a ^^ b) = ((a ^^ g) ^^ (b ^^ g)) := by
  cases a <;> cases b <;> cases g <;> rfl

/-- On a connected permanent ring, the complete record of comparison changes
    identifies the white changes exactly up to a common complement. -/
theorem same_comparisons_iff (n : Nat) (u v : Nat → Bool) :
    (∀ i, i < n → comparisons n u i = comparisons n v i) ↔
    ∃ g : Bool, ∀ i, i < n → v i = (u i ^^ g) := by
  constructor
  · intro eq
    refine ⟨u 0 ^^ v 0, ?_⟩
    intro i
    induction i with
    | zero => intro _; cases u 0 <;> cases v 0 <;> rfl
    | succ i ih =>
      intro hi
      have h := eq i (by omega)
      unfold comparisons at h
      rw [Nat.mod_eq_of_lt hi] at h
      exact xor_step _ _ _ _ _ h (ih (by omega))
  · rintro ⟨g, hg⟩ i hi
    unfold comparisons
    rw [hg i hi, hg _ (Nat.mod_lt _ (by omega))]
    exact xor_both _ _ _

/-- One measured change at any white site breaks the complement ambiguity. -/
theorem fix_one_site {u v : Nat → Bool}
    (same : ∀ i, i < n → comparisons n u i = comparisons n v i)
    (hi : i < n) (pin : u i = v i) : ∀ j, j < n → u j = v j := by
  obtain ⟨g, hg⟩ := (same_comparisons_iff n u v).mp same
  have h := hg i hi
  rw [← pin] at h
  have zero : g = false := by
    cases g
    · rfl
    · cases e : u i <;> rw [e] at h <;> contradiction
  intro j hj
  rw [hg j hj, zero]
  simp

/-- The two full endpoint disagreements at every black holder. -/
def permanentRecords (n : Nat) (b w : Nat → Bool) (i : Nat) : Bool × Bool :=
  (b i ^^ w i, b i ^^ w ((i + 1) % n))

/-- Taking the parity of the local pair removes the black endpoint. -/
theorem permanent_parity (n : Nat) (b w : Nat → Bool) (i : Nat) :
    ((permanentRecords n b w i).1 ^^ (permanentRecords n b w i).2) =
      comparisons n w i := by
  unfold permanentRecords comparisons
  cases b i <;> cases w i <;> cases w ((i+1) % n) <;> rfl

/-- Two words of occupations give identical pairs of permanent disagreements
    at every cell exactly when the same global bit acts on both colors.
    All pairs are compared at the same labels and in the same port order. -/
theorem same_permanent_records_iff (n : Nat) (b w c v : Nat → Bool) :
    (∀ i, i < n → permanentRecords n b w i = permanentRecords n c v i) ↔
    ∃ g : Bool, ∀ i, i < n → c i = (b i ^^ g) ∧ v i = (w i ^^ g) := by
  constructor
  · intro eq
    have hw : ∀ i, i < n → comparisons n w i = comparisons n v i := by
      intro i hi
      rw [← permanent_parity n b w, ← permanent_parity n c v, eq i hi]
    obtain ⟨g, hg⟩ := (same_comparisons_iff n w v).mp hw
    refine ⟨g, ?_⟩
    intro i hi
    have h : (b i ^^ w i) = (c i ^^ v i) := congrArg Prod.fst (eq i hi)
    rw [Bool.xor_comm (b i), Bool.xor_comm (c i)] at h
    exact ⟨xor_step _ _ _ _ _ h (hg i hi), hg i hi⟩
  · rintro ⟨g, hg⟩ i hi
    unfold permanentRecords
    rw [(hg i hi).1, (hg i hi).2, (hg _ (Nat.mod_lt _ (by omega))).2]
    exact Prod.ext (xor_both _ _ _) (xor_both _ _ _)

end SelectedContacts
