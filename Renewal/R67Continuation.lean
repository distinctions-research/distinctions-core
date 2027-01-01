module

public import Std

@[expose] public section

/-!
# Recursion LXVII. Finite memory of an encounter

The matrix input below is the five-register identity of LXVI, section V.
All index sets have a supplied duplicate-free finite enumeration. The proof
uses matrix entries, so it does not require diagonalization. The abstract
scalar laws, physical input equation, and choice of square root are explicit
hypotheses. No analytic or Hamiltonian limit is inferred here.
-/
namespace R67

section Matrices

/-- Multiplication and the additive rules needed for matrix multiplication. -/
class ScalarRules (K : Type) [OfNat K 0] [OfNat K 1] [Mul K] [Add K] : Prop where
  assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  comm : ∀ a b : K, a * b = b * a
  timesZero : ∀ a : K, a * 0 = 0
  timesOne : ∀ a : K, a * 1 = a
  addZero : ∀ a : K, a + 0 = a
  zeroAdd : ∀ a : K, 0 + a = a
  distrib : ∀ a b c : K, a * (b + c) = a * b + a * c

variable {K I : Type} [OfNat K 0] [OfNat K 1] [Mul K] [Add K] [ScalarRules K]

open ScalarRules

abbrev Mat (I K : Type) := I → I → K

def mm : List I → Mat I K → Mat I K → Mat I K
  | [], _, _, _, _ => 0
  | k :: ks, A, B, i, j => A i k * B k j + mm ks A B i j

def scale (c : K) (A : Mat I K) : Mat I K := fun i j => c * A i j

theorem mm_scale (ks : List I) (U : Mat I K) (b : K) :
    mm ks (scale b U) (scale b U) = scale (b * b) (mm ks U U) := by
  funext i j
  induction ks with
  | nil => simp only [mm, scale, timesZero]
  | cons k ks ih =>
    simp only [mm, ih, scale, distrib]
    rw [assoc b (U i k), ← assoc (U i k) b, comm (U i k) b,
        assoc b (U i k)]
    simp only [assoc]

variable [DecidableEq I]

def diagonal (c : K) : Mat I K := fun i j => if i = j then c else 0

theorem diagonal_square_entry (ks : List I) (hks : ks.Nodup) (z : K) (i j : I) :
    mm ks (diagonal z) (diagonal z) i j =
      if i = j ∧ i ∈ ks then z * z else 0 := by
  induction ks with
  | nil => simp [mm]
  | cons k ks ih =>
    obtain ⟨hk, ht⟩ := List.nodup_cons.mp hks
    rw [mm, ih ht]
    by_cases he : i = k
    · subst i
      by_cases he' : k = j
      · subst j
        simp [diagonal, hk, addZero]
      · simp [diagonal, he', timesZero, addZero]
    · have hz : ∀ a : K, 0 * a = 0 := fun a => (comm 0 a).trans (timesZero a)
      simp [diagonal, he, hz, zeroAdd]

theorem diagonal_square (ks : List I) (hn : ks.Nodup) (ha : ∀ i, i ∈ ks) (z : K) :
    mm ks (diagonal z) (diagonal z) = diagonal (z * z) := by
  funext i j
  rw [diagonal_square_entry ks hn]
  simp [ha, diagonal]

/-- For A = U², four separate bonds contribute A and the shared bond contributes A².
Both sides are indexed by two arbitrary 5-tuples in the ordinary product basis. -/
def FiveSlot (ks : List I) (A : Mat I K) : Prop :=
  ∀ i j k l m n p q r s,
    A i j * (A k l * (A m n * (A p q * mm ks A A r s))) =
      if i = j ∧ k = l ∧ m = n ∧ p = q ∧ r = s then 1 else 0

def cube (z : K) := z * (z * z)
def SixthRoot (z : K) : Prop := cube z * cube z = 1

/-- One diagonal coefficient supplies the inverse of the common four-slot tail.
This argument also works in the presence of scalar zero-divisors. -/
theorem fiveSlot_forces_diagonal (ks : List I) (A : Mat I K) (a : I)
    (h : FiveSlot ks A) : A = diagonal (A a a) := by
  let t := A a a * (A a a * (A a a * mm ks A A a a))
  have ht : A a a * t = 1 := by simpa [t] using h a a a a a a a a a a
  have ht' : t * A a a = 1 := (comm t _).trans ht
  funext i j
  have hij : A i j * t = if i = j then 1 else 0 := by
    simpa [t] using h i j a a a a a a a a
  calc
    A i j = A i j * (t * A a a) := by rw [ht', timesOne]
    _ = (if i = j then 1 else 0) * A a a := by rw [← assoc, hij]
    _ = diagonal (A a a) i j := by
      rw [comm]
      by_cases he : i = j <;> simp [diagonal, he, timesOne, timesZero]

theorem fiveSlot_phase (ks : List I) (hn : ks.Nodup) (ha : ∀ i, i ∈ ks)
    (z : K) (a : I) (h : FiveSlot ks (diagonal z)) : SixthRoot z := by
  have hh := h a a a a a a a a a a
  rw [diagonal_square ks hn ha] at hh
  simpa [SixthRoot, cube, assoc, diagonal] using hh

theorem fiveSlot_of_phase (ks : List I) (hn : ks.Nodup) (ha : ∀ i, i ∈ ks)
    (z : K) (h : SixthRoot z) : FiveSlot ks (diagonal z) := by
  have hz : ∀ a : K, 0 * a = 0 := fun a => (comm 0 a).trans (timesZero a)
  intro i j k l m n p q r s
  rw [diagonal_square ks hn ha]
  simp only [SixthRoot, cube, assoc] at h
  unfold diagonal
  split <;> simp_all only [hz, timesZero, ite_false, false_and, ite_true, true_and]
  all_goals split <;> simp_all only [hz, timesZero, ite_false, false_and, ite_true, true_and]
  all_goals split <;> simp_all only [hz, timesZero, ite_false, false_and, ite_true, true_and]
  all_goals split <;> simp_all only [hz, timesZero, ite_false, false_and, ite_true, true_and]
  all_goals split <;> simp_all only [hz, timesZero, ite_false, false_and, ite_true, true_and]

/-- The product-register identity is equivalent to a projective involution
whose phase has sixth power one. No eigenbasis is among the hypotheses. -/
theorem projective_square_iff (ks : List I) (hn : ks.Nodup) (ha : ∀ i, i ∈ ks)
    (a : I) (U : Mat I K) :
    FiveSlot ks (mm ks U U) ↔
      ∃ z : K, mm ks U U = diagonal z ∧ SixthRoot z := by
  constructor
  · intro h
    have hd := fiveSlot_forces_diagonal ks _ a h
    refine ⟨_, hd, ?_⟩
    apply fiveSlot_phase ks hn ha _ a
    rw [← hd]
    exact h
  · rintro ⟨z, hz, hr⟩
    rw [hz]
    exact fiveSlot_of_phase ks hn ha z hr

/-- Given an inverse square root b of the scalar square, bU is involutive. -/
theorem normalize_involution (ks : List I) (U : Mat I K) (z b : K)
    (hu : mm ks U U = diagonal z) (hb : (b * b) * z = 1) :
    mm ks (scale b U) (scale b U) = diagonal 1 := by
  rw [mm_scale, hu]
  funext i j
  by_cases he : i = j <;> simp [diagonal, scale, he, hb, timesZero]


/-- Unsquared handover on four single registers and one double register. -/
def handover (ks : List I) (U : Mat I K) (i j : I × I × I × I × I) : K :=
  U i.1 j.1 * (U i.2.1 j.2.1 * (U i.2.2.1 j.2.2.1 *
    (U i.2.2.2.1 j.2.2.2.1 * mm ks U U i.2.2.2.2 j.2.2.2.2)))

private theorem four_scales (v w x y z b : K) (hb : b * b * z = 1) :
    v * (w * (x * (y * z))) =
      cube z * ((b * v) * ((b * w) * ((b * x) * (b * y)))) := by
  letI : Std.Associative (α := K) (· * ·) := ⟨ScalarRules.assoc⟩
  letI : Std.Commutative (α := K) (· * ·) := ⟨ScalarRules.comm⟩
  calc
    _ = (v * (w * (x * (y * z)))) * (b * b * z) * (b * b * z) := by rw [hb, timesOne, timesOne]
    _ = _ := by unfold cube; ac_rfl

/-- In the original unsquared action only the common scalar z³ remains.
The shared register in the normalized action has identity matrix. -/
theorem handover_phase (ks : List I) (U : Mat I K) (z b : K)
    (hu : mm ks U U = diagonal z) (hb : (b * b) * z = 1) :
    handover ks U = scale (cube z) (handover ks (scale b U)) := by
  funext i j
  unfold scale
  change handover ks U i j = cube z * handover ks (scale b U) i j
  unfold handover
  rw [hu, normalize_involution ks U z b hu hb]
  by_cases he : i.2.2.2.2 = j.2.2.2.2
  · simp only [diagonal, he, ite_true, timesOne, scale]
    exact four_scales _ _ _ _ z b hb
  · simp [diagonal, he, timesZero]

end Matrices

section Parity

variable {M X V E : Type}

/-- Apply a memory transformation when the Boolean flag is true. -/
def gated (r : M → M) (b : Bool) (m : M) : M := if b then r m else m

theorem gated_xor (r : M → M) (hr : ∀ x, r (r x) = x) (u v : Bool) (m : M) :
    gated r v (gated r u m) = gated r (u ^^ v) m := by
  cases u <;> cases v <;> simp [gated, hr]

/-- A single edge receives one register action for each endpoint revision. -/
def revise (r : M → M) (a b c d : Bool) (m : M) :=
  gated r (b ^^ d) (gated r (a ^^ c) m)

/-- Endpoint flips give exactly the change of disagreement, including two
simultaneous flips at the same bond. -/
theorem revision_is_parity (r : M → M) (hr : ∀ x, r (r x) = x) (a b c d : Bool) (m : M) :
    revise r a b c d m = gated r ((a ^^ b) ^^ (c ^^ d)) m := by
  rw [revise, gated_xor r hr]
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Relocation keeps the holder, so only the old and new recipient signs enter. -/
theorem claim_relocation (r : M → M) (holder old new : Bool) (m : M) :
    revise r holder old holder new m = gated r (old ^^ new) m := by
  simp [revise, gated]

/-- W acts on each register independently. States X can contain signs and
claim assignments. Equal register types here suffice for arbitrary bond sets. -/
def dress (r : E → M → M) (d : X → E → Bool) (x : X) (m : E → M) : E → M :=
  fun e => gated (r e) (d x e) (m e)

theorem dress_involutive (r : E → M → M) (hr : ∀ e m, r e (r e m) = m)
    (d : X → E → Bool) (x : X) (m : E → M) : dress r d x (dress r d x m) = m := by
  funext e
  unfold dress
  rw [gated_xor (r e) (hr e), Bool.xor_self]
  rfl

def edit (r : E → M → M) (d : X → E → Bool) (x y : X) (m : E → M) : E → M :=
  fun e => gated (r e) (d x e ^^ d y e) (m e)

theorem edit_is_conjugation (r : E → M → M) (hr : ∀ e m, r e (r e m) = m)
    (d : X → E → Bool) (x y : X) (m : E → M) :
    edit r d x y m = dress r d y (dress r d x m) := by
  funext e
  exact (gated_xor (r e) (hr e) _ _ _).symm

/-- Revisions in chronological order. The list begins after the initial state x. -/
def follow (r : E → M → M) (d : X → E → Bool) : X → List X → (E → M) → E → M
  | _, [], m => m
  | x, y :: ys, m => follow r d y ys (edit r d x y m)

/-- Every finite history, on all claims at once, reduces to the endpoint change. -/
theorem history_parity (r : E → M → M) (hr : ∀ e m, r e (r e m) = m)
    (d : X → E → Bool) (x : X) (xs : List X) (m : E → M) :
    follow r d x xs m = edit r d x (xs.getLastD x) m := by
  induction xs generalizing x m with
  | nil =>
    funext e
    simp [follow, edit, List.getLastD, gated]
  | cons y ys ih =>
    rw [follow, ih, List.getLastD_cons, edit_is_conjugation r hr,
      edit_is_conjugation r hr, edit_is_conjugation r hr, dress_involutive r hr]

theorem closed_history_idle (r : E → M → M) (hr : ∀ e m, r e (r e m) = m)
    (d : X → E → Bool) (x : X) (xs : List X) (m : E → M)
    (hc : d (xs.getLastD x) = d x) : follow r d x xs m = m := by
  rw [history_parity r hr]
  funext e
  unfold edit
  rw [hc, Bool.xor_self]
  rfl

end Parity

/-! ## Two involutive calls and a four-step product

Slots 0 through 3 denote (AB)ⁱ. Slots 4 through 7 denote (AB)ⁱA.
The product is the dihedral law on a turn and a reflection bit.
All finite checks below use kernel reduction.
-/
namespace D4

abbrev Slot := Fin 8

def mul (g h : Slot) : Slot :=
  ⟨(g.val + (if g.val < 4 then h.val % 4 else 4 - h.val % 4)) % 4 +
    (if (g.val < 4) = (h.val < 4) then 0 else 4), by split <;> split <;> omega⟩

def inv (g : Slot) : Slot :=
  if g.val < 4 then ⟨(4 - g.val) % 4, by omega⟩ else g

set_option maxHeartbeats 1000000 in
theorem d4_assoc : ∀ g h k, mul (mul g h) k = mul g (mul h k) := by decide

theorem unit : ∀ g, mul g 0 = g ∧ mul 0 g = g := by decide
theorem inverse : ∀ g, mul g (inv g) = 0 ∧ mul (inv g) g = 0 := by decide
theorem left_diff : ∀ g h, g ≠ h → mul (inv g) h ≠ 0 := by decide
theorem central_half_turn : ∀ g, mul 2 g = mul g 2 := by decide

/-- Any nonidentity class in a kernel forces the half-turn into that kernel.
For a reflection, multiplying by the quarter-turn and squaring suffices
when the reflection itself acts trivially. -/
theorem kernel_test : ∀ g : Slot, g ≠ 0 →
    g = 2 ∨ mul g g = 2 ∨ mul (mul 1 g) (mul 1 g) = 0 := by decide

def gen (b : Bool) : Slot := if b then 7 else 4

def word (g : Slot) : List Bool :=
  match g.val with
  | 0 => []
  | 1 => [false,true]
  | 2 => [false,true,false,true]
  | 3 => [true,false]
  | 4 => [false]
  | 5 => [false,true,false]
  | 6 => [true,false,true]
  | _ => [true]

def reduce : List Bool → Slot
  | [] => 0
  | b :: bs => mul (gen b) (reduce bs)

theorem all_reached : ∀ g, reduce (word g) = g := by decide

theorem reduce_append (xs ys : List Bool) :
    reduce (xs ++ ys) = mul (reduce xs) (reduce ys) := by
  induction xs with
  | nil => exact (unit _).2.symm
  | cons b bs ih => rw [List.cons_append, reduce, ih, reduce, d4_assoc]

variable {M : Type} (A B : M → M)

/-- The leftmost letter acts last in the product of transformations. -/
def run : List Bool → M → M
  | [], m => m
  | b :: bs, m => (if b then B else A) (run bs m)

def act (g : Slot) := run A B (word g)

theorem run_append (xs ys : List Bool) (m : M) :
    run A B (xs ++ ys) m = run A B xs (run A B ys m) := by
  induction xs with
  | nil => rfl
  | cons b bs ih => rw [List.cons_append, run, ih, run]

variable (hA : ∀ m, A (A m) = m) (hB : ∀ m, B (B m) = m)
  (h4 : ∀ m, A (B (A (B (A (B (A (B m))))))) = m)

include hA hB h4

theorem opposite_square (m : M) : A (B (A (B m))) = B (A (B (A m))) := by
  have h := congrArg (fun x => B (A (B (A x)))) (h4 m)
  simpa only [hA, hB] using h

omit hA hB h4 in
private theorem eight (g : Slot) :
    g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 := by
  revert g
  decide

theorem action_on_generator (b : Bool) (g : Slot) (m : M) :
    (if b then B else A) (act A B g m) = act A B (mul (gen b) g) m := by
  have hop := opposite_square A B hA hB h4
  cases b <;> rcases eight g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rfl | exact hA _ | exact hB _ | exact hop _ | exact (hop _).symm
                 | change B (A (B (A (B m)))) = A (B (A m))
                   rw [hop, hB]

theorem normal_form (xs : List Bool) (m : M) :
    run A B xs m = act A B (reduce xs) m := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [run, ih, reduce, action_on_generator A B hA hB h4]

theorem action_product (g h : Slot) (m : M) :
    act A B (mul g h) m = act A B g (act A B h m) := by
  have he := normal_form A B hA hB h4 (word g ++ word h) m
  rw [run_append, reduce_append, all_reached, all_reached] at he
  exact he.symm

/-- If any nonidentity slot acts trivially, the product has order at most two. -/
theorem collapse_to_half_turn (g : Slot) (hg : g ≠ 0) (hid : ∀ m, act A B g m = m)
    (m : M) : A (B (A (B m))) = m := by
  have hp := action_product A B hA hB h4
  change act A B 2 m = m
  rcases kernel_test g hg with he|he|he
  · exact he ▸ hid m
  · rw [← he, hp, hid, hid]
  · have ht := hp (mul 1 g) (mul 1 g) m
    rw [he, hp, hp, hid, hid] at ht
    exact ht.symm

/-- If (AB)² is nontrivial then distinct slots are distinct transformations.
A single prepared pointer need not distinguish all eight. -/
theorem faithful (hne : ∃ m, A (B (A (B m))) ≠ m)
    (g h : Slot) (he : act A B g = act A B h) : g = h := by
  apply Decidable.byContradiction
  intro hd
  obtain ⟨m, hm⟩ := hne
  apply hm
  apply collapse_to_half_turn A B hA hB h4 _ (left_diff g h hd)
  intro x
  rw [action_product A B hA hB h4, ← he, ← action_product A B hA hB h4, (inverse g).2]
  rfl

/-- A complete decision criterion for equality of arbitrary finite histories. -/
theorem same_history_iff (hne : ∃ m, A (B (A (B m))) ≠ m) (xs ys : List Bool) :
    run A B xs = run A B ys ↔ reduce xs = reduce ys := by
  have h : ∀ xs, run A B xs = act A B (reduce xs) :=
    fun xs => funext (normal_form A B hA hB h4 xs)
  rw [h xs, h ys]
  exact ⟨faithful A B hA hB h4 hne _ _, fun he => congrArg (act A B) he⟩

/-- In particular both letters appearing twice can be distinguished from no call. -/
theorem order_witness (hne : ∃ m, A (B (A (B m))) ≠ m) :
    run A B [false,true,false,true] ≠ run A B [false,false,true,true] := by
  rw [Ne, same_history_iff A B hA hB h4 hne]
  decide

/-- An actual pointer collision produces a stabilizer of its initial state. -/
theorem collision (m : M) (g h : Slot) (he : act A B g m = act A B h m) :
    act A B (mul (inv g) h) m = m := by
  rw [action_product A B hA hB h4, ← he, ← action_product A B hA hB h4, (inverse g).2]
  rfl

omit hA hB h4 in
private theorem turn_test : ∀ g : Slot, g.val < 4 → g ≠ 0 →
    g = 2 ∨ mul g g = 2 := by decide

/-- Half-turn response forces all four rotation outcomes to be distinct. -/
theorem turn_moves (m : M) (hm : A (B (A (B m))) ≠ m)
    (g : Slot) (ht : g.val < 4) (hg : g ≠ 0) : act A B g m ≠ m := by
  intro hfix
  apply hm
  change act A B 2 m = m
  rcases turn_test g ht hg with h|h
  · exact h ▸ hfix
  · rw [← h, action_product A B hA hB h4, hfix, hfix]

omit hA hB h4 in
private theorem turn_difference : ∀ g h : Slot,
    g.val < 4 → h.val < 4 → (mul (inv g) h).val < 4 := by decide

theorem four_outcomes (m : M) (hm : A (B (A (B m))) ≠ m)
    (g h : Slot) (hg : g.val < 4) (hh : h.val < 4)
    (he : act A B g m = act A B h m) : g = h := by
  apply Decidable.byContradiction
  intro hd
  exact turn_moves A B hA hB h4 m hm _ (turn_difference g h hg hh) (left_diff g h hd)
    (collision A B hA hB h4 m g h he)

omit hA hB h4 in
private theorem reflection_product : ∀ g h : Slot,
    4 ≤ g.val → 4 ≤ h.val → (mul g h).val < 4 := by decide

/-- If one reflection fixes m, every observation is one of the rotations. -/
theorem only_turns (m : M) (u : Slot) (hu : 4 ≤ u.val) (hf : act A B u m = m)
    (g : Slot) : ∃ t : Slot, t.val < 4 ∧ act A B g m = act A B t m := by
  by_cases ht : g.val < 4
  · exact ⟨g, ht, rfl⟩
  · refine ⟨mul g u, reflection_product g u (by omega) hu, ?_⟩
    rw [action_product A B hA hB h4, hf]

/-- At a pointer moved by the half-turn there are eight distinct outcomes
exactly when no reflection fixes that pointer. Otherwise there are four. -/
theorem eight_outcomes_iff (m : M) (hm : A (B (A (B m))) ≠ m) :
    (∀ g h : Slot, act A B g m = act A B h m → g = h) ↔
      (∀ u : Slot, 4 ≤ u.val → act A B u m ≠ m) := by
  constructor
  · intro hi u hu hfix
    have he := hi u 0 hfix
    subst u
    exact (by decide : ¬4 ≤ (0 : Slot).val) hu
  · intro hmove g h he
    apply Decidable.byContradiction
    intro hd
    have hc := collision A B hA hB h4 m g h he
    by_cases ht : (mul (inv g) h).val < 4
    · exact turn_moves A B hA hB h4 m hm _ ht (left_diff g h hd) hc
    · exact hmove _ (by omega) hc

omit hA hB h4

/-- A square vertex sees four possibilities although the action is faithful. -/
def mirrorA (j : Fin 4) : Fin 4 := 0 - j
def mirrorB (j : Fin 4) : Fin 4 := 3 - j

theorem vertex_example :
    (∀ j, mirrorA (mirrorA j) = j) ∧
    (∀ j, mirrorB (mirrorB j) = j) ∧
    (∀ j, act mirrorA mirrorB 1 j = j + 1) ∧
    (∀ j, act mirrorA mirrorB 1 (act mirrorA mirrorB 1
      (act mirrorA mirrorB 1 (act mirrorA mirrorB 1 j))) = j) ∧
    act mirrorA mirrorB 2 0 ≠ 0 ∧ act mirrorA mirrorB 4 0 = 0 := by decide

/-- The regular action attains eight outcomes on one initial pointer. -/
theorem regular_example :
    (∀ j, mul 4 (mul 4 j) = j) ∧ (∀ j, mul 7 (mul 7 j) = j) ∧
    (∀ j, mul 1 (mul 1 (mul 1 (mul 1 j))) = j) ∧
    (∀ g, act (mul 4) (mul 7) g 0 = g) := by decide

end D4
end R67

/-! ## Cyclic compatibility of three contact calls

This is the cyclic case of LXIII, section C. The hypotheses here are the
three involution identities and equality of the three cyclic orders on all
states. The separate capacity argument is outside this result. Arbitrary
further words are allowed. Freeness of the individual calls is unnecessary.
-/
namespace R67.Cyclic
open D4

variable {M : Type} (A B C : M → M)
variable (hA : ∀ m, A (A m) = m) (hB : ∀ m, B (B m) = m) (hC : ∀ m, C (C m) = m)
  (hf : ∀ m, A (B (C m)) = B (C (A m))) (hg : ∀ m, A (B (C m)) = C (A (B m)))

include hB hf in
theorem crossA (m : M) : C (A m) = B (A (B (C m))) := by rw [hf, hB]

include hA hB hC hf hg in
theorem crossB (m : M) : C (B m) = A (B (A (C m))) := by
  have h := (hf (B (A (C m)))).symm.trans (hg (B (A (C m))))
  simpa only [hB,hA,hC] using (congrArg (fun x => C (B x)) h).symm

include hA hB hC hf hg

/-- The two selected contacts have product order dividing four. -/
theorem fourth (m : M) : A (B (A (B (A (B (A (B m))))))) = m := by
  have h := hg (C m)
  rw [hC, crossA A B C hB hf, crossB A B C hA hB hC hf hg, hC] at h
  simpa only [hB,hA] using congrArg (fun x => A (B (A (B (A (B x)))))) h

/-- Here the list is chronological. None denotes C. -/
def walk : List (Option Bool) → M → M
  | [], x => x
  | none :: xs, x => walk xs (C x)
  | some b :: xs, x => walk xs ((if b then B else A) x)

def code : List (Option Bool) → Slot × Bool
  | [] => (0,false)
  | none :: xs => ((code xs).1, !(code xs).2)
  | some b :: xs =>
    let (g, t) := code xs
    (mul g (if t then (if b then 5 else 6) else gen b), t)

/-- At most sixteen transformations. A canonical word is a D₄ word,
possibly with C on its right. -/
theorem sixteen (xs : List (Option Bool)) (m : M) :
    walk A B C xs m = act A B (code xs).1 (if (code xs).2 then C m else m) := by
  have hp := action_product A B hA hB (fourth A B C hA hB hC hf hg)
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none =>
      simp only [walk, ih, code]
      by_cases ht : (code xs).2 = true <;> simp [hC, ht]
    | some b =>
      simp only [walk, ih, code, hp]
      by_cases ht : (code xs).2 = true <;> cases b <;> simp only [ht, ite_true, ite_false, Bool.false_eq_true, not_false_eq_true]
      · exact congrArg (act A B (code xs).1) (crossA A B C hB hf m)
      · exact congrArg (act A B (code xs).1) (crossB A B C hA hB hC hf hg m)
      · rfl
      · rfl

/-- This is the bound as a map out of exactly eight slots and a bit,
simultaneously for the entire component rooted at m. -/
theorem component_bound (m : M) :
    ∃ f : Slot × Bool → M, ∀ xs, walk A B C xs m = f (code xs) :=
  ⟨fun s => act A B s.1 (if s.2 then C m else m), fun xs => sixteen A B C hA hB hC hf hg xs m⟩

omit hA hB hC hf hg

/- A sharp example on sixteen states. C conjugates a reflection to
its opposite and interchanges the two layers. -/
abbrev Body := Slot × Bool
def leftA (x : Body) : Body := (mul 4 x.1, x.2)
def leftB (x : Body) : Body := (mul 7 x.1, x.2)
def leftC (x : Body) : Body :=
  (if x.1.val < 4 then x.1 else mul 2 x.1, !x.2)

def cyclicConditions (x : Body) : Prop :=
    leftA (leftA x) = x ∧ leftB (leftB x) = x ∧ leftC (leftC x) = x ∧
    leftA (leftB (leftC x)) = leftB (leftC (leftA x)) ∧
    leftA (leftB (leftC x)) = leftC (leftA (leftB x)) ∧
    leftA x ≠ x ∧ leftB x ≠ x ∧ leftC x ≠ x ∧
    leftA x ≠ leftB x ∧ leftA x ≠ leftC x ∧ leftB x ≠ leftC x ∧
    leftA (leftB (leftC x)) ≠ x ∧ leftC (leftB (leftA x)) ≠ x

theorem example_valid : ∀ x : Body, cyclicConditions x := by
  rintro ⟨g,t⟩
  revert t g
  unfold cyclicConditions
  decide

def path (x : Body) : List (Option Bool) :=
  (if x.2 then [none] else []) ++ (word x.1).reverse.map some

/-- Every one of the sixteen bodies is reached from the same root. -/
theorem bound_attained : ∀ x : Body, walk leftA leftB leftC (path x) (0,false) = x := by
  rintro ⟨g,t⟩
  revert t g
  decide

end R67.Cyclic
