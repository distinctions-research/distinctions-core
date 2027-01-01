module

public import Distinctions.Emergence.HalfWindow
public import Mathlib.Logic.Relation

@[expose] public section

/-!
# A common context for a three-direction witness

Finite content of Return_and_record.md §§3–5, Corollaries 4 and 5.
The witness uses the corrected statistic from the leading-order model and
an actual common word of changes, each in a parent of the readout other
than the receiver. Neither continuous-time path probabilities nor positive
asymptotic frequencies are asserted here.
-/

namespace Distinctions.Emergence

variable {ι : Type*} [DecidableEq ι]

/-- Flip one coordinate of a Boolean state. -/
def flip (i : ι) (x : ι → Bool) : ι → Bool :=
  fun d => if d = i then !(x d) else x d

@[simp] theorem flip_twice (i : ι) (x : ι → Bool) : flip i (flip i x) = x := by
  funext d
  by_cases h : d = i <;> simp [flip, h]

/-- Apply a word of coordinate changes in chronological order. -/
def runWord : List ι → (ι → Bool) → (ι → Bool)
  | [], x => x
  | d :: w, x => runWord w (flip d x)

theorem runWord_apply {w : List ι} (hw : w.Nodup) (x : ι → Bool) (i : ι) :
    runWord w x i = if i ∈ w then !(x i) else x i := by
  induction w generalizing x with
  | nil => simp [runWord]
  | cons d w ih =>
    obtain ⟨hd, h⟩ := List.nodup_cons.mp hw
    rw [runWord, ih h]
    by_cases he : i = d
    · subst i
      simp [hd, flip]
    · simp [he, flip]

theorem runWord_flip {w : List ι} (hw : w.Nodup) (x : ι → Bool) (j : ι) :
    runWord w (flip j x) = flip j (runWord w x) := by
  funext i
  rw [runWord_apply hw, flip, flip, runWord_apply hw]
  by_cases h : i = j
  · subst i
    by_cases hm : j ∈ w <;> simp [hm]
  · simp [h]

variable (c : ι → (ι → Bool) → ℝ)

/-- An essential argument of a rate table. -/
def Influences (i j : ι) : Prop := ∃ x, c j (flip i x) ≠ c j x

private theorem runWord_invariant (k : ι) {w : List ι}
    (h : ∀ d ∈ w, ¬ Influences c d k) (x : ι → Bool) : c k (runWord w x) = c k x := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    rw [runWord, ih (fun e he => h e (List.mem_cons_of_mem _ he))]
    by_contra hne
    exact h d (by simp) ⟨x, hne⟩

private theorem not_eq_of_ne {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

variable [Fintype ι]

/-- The table depends only on its parents. Flip exactly the differing
coordinates of two states that already agree on the parents. -/
theorem rate_eq_of_agree (k : ι) {x y : ι → Bool}
    (h : ∀ d, Influences c d k → x d = y d) : c k x = c k y := by
  let S := Finset.univ.filter fun d => x d ≠ y d
  have mem (d : ι) : d ∈ S.toList ↔ x d ≠ y d := by simp [S]
  have he : runWord S.toList x = y := by
    funext d
    simp only [runWord_apply S.nodup_toList, mem]
    split
    · exact not_eq_of_ne (by assumption)
    · exact not_not.mp (by assumption)
  rw [← he]
  exact (runWord_invariant c k (w := S.toList)
    (fun d hd hi => (mem d).mp hd (h d hi)) x).symm

/-- Any incoming context can be moved to a readout contrast using the
same word on both parity alternatives, without touching the receiver. -/
theorem transport {j k : ι} (h : Influences c j k) (x : ι → Bool) :
    ∃ w : List ι, w.Nodup ∧ (∀ d ∈ w, d ≠ j ∧ Influences c d k) ∧
      c k (runWord w (flip j x)) ≠ c k (runWord w x) := by
  classical
  obtain ⟨y, hy, hside⟩ : ∃ y, c k (flip j y) ≠ c k y ∧ y j = x j := by
    obtain ⟨z, hz⟩ := h
    by_cases he : z j = x j
    · exact ⟨z, hz, he⟩
    · exact ⟨flip j z, by rw [flip_twice]; exact hz.symm, by simpa [flip] using not_eq_of_ne he⟩
  let S := Finset.univ.filter fun d => Influences c d k ∧ x d ≠ y d
  have mem (d : ι) : d ∈ S.toList ↔ Influences c d k ∧ x d ≠ y d := by simp [S]
  refine ⟨S.toList, S.nodup_toList, ?_, ?_⟩
  · intro d hd
    obtain ⟨hi, hne⟩ := (mem d).mp hd
    exact ⟨fun he => hne (he ▸ hside.symm), hi⟩
  · have hagree (d : ι) (hi : Influences c d k) : runWord S.toList x d = y d := by
      simp only [runWord_apply S.nodup_toList, mem, and_iff_right hi]
      split
      · exact not_eq_of_ne (by assumption)
      · exact not_not.mp (by assumption)
    have hflip (d : ι) (hi : Influences c d k) :
        flip j (runWord S.toList x) d = flip j y d := by
      simp only [flip, hagree d hi]
    rw [runWord_flip S.nodup_toList, rate_eq_of_agree c k hflip, rate_eq_of_agree c k hagree]
    exact hy

/-- Apply the correction to the three predicted slopes at a fixed
calibrated state. The source can itself respond to the receiver. -/
noncomputable def response (C : ℝ) (i j : ι) (x : ι → Bool) : ℝ :=
  let g := slopes C (c j x) (c j (flip i x)) (c i (flip j x) / c i x)
  let q := unmix.mulVec g
  q 1 / Real.sqrt (q 0 * q 2)

omit [Fintype ι] in
theorem response_ne_one_iff (hc : ∀ d x, 0 < c d x) {C : ℝ} (hC : 0 < C)
    (i j : ι) (x : ι → Bool) : response c C i j x ≠ 1 ↔ c j (flip i x) ≠ c j x := by
  have h := (recover_ratios (v := c j (flip i x)) hC (hc j x) (hc i x)
    (hc i (flip j x)) rfl).1
  unfold response
  dsimp only
  rw [h, ne_eq, div_eq_one_iff_eq (hc j x).ne']

/-- Distinct source, receiver and downstream readout, with a corrected
response at one context and a readout contrast after common changes. -/
def Witness (C : ℝ) (i j k : ι) : Prop :=
  i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
  ∃ (x : ι → Bool) (w : List ι), response c C i j x ≠ 1 ∧ w.Nodup ∧
    (∀ d ∈ w, d ≠ j ∧ Influences c d k) ∧
    c k (runWord w (flip j x)) ≠ c k (runWord w x)

/-- Algebraic and Boolean content of Corollary 4. The initial state
witnessing the incoming influence need not witness the outgoing one. -/
theorem witness_iff_path (hc : ∀ d x, 0 < c d x) {C : ℝ} (hC : 0 < C)
    (i j k : ι) : Witness c C i j k ↔
      i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ Influences c i j ∧ Influences c j k := by
  constructor
  · rintro ⟨hij, hjk, hik, x, w, hresp, hw, _, hread⟩
    rw [runWord_flip hw] at hread
    exact ⟨hij, hjk, hik, ⟨x, (response_ne_one_iff c hc hC i j x).mp hresp⟩,
      ⟨runWord w x, hread⟩⟩
  · rintro ⟨hij, hjk, hik, ⟨x, hx⟩, hread⟩
    obtain ⟨w, hw⟩ := transport c hread x
    exact ⟨hij, hjk, hik, x, w, (response_ne_one_iff c hc hC i j x).mpr hx, hw⟩

/-- Connectedness after forgetting arrow directions. -/
def SkeletonConnected (D : ι → ι → Prop) : Prop :=
  ∀ a b, Relation.ReflTransGen (fun x y => D x y ∨ D y x) a b

/-- Every direction can be carried to every other by a dependency-graph
automorphism. This does not require a particular naming of the cube. -/
def VertexTransitive (D : ι → ι → Prop) : Prop :=
  ∀ a b, ∃ σ : Equiv.Perm ι, σ a = b ∧ ∀ x y, D x y ↔ D (σ x) (σ y)

omit [DecidableEq ι] in
/-- If a center has no distinct predecessor and successor, transitivity
forces this at every vertex. Every edge must then be reciprocal and its
two endpoints form a whole component. -/
theorem path_of_transitive {D : ι → ι → Prop} (hn : 3 ≤ Fintype.card ι)
    (hconn : SkeletonConnected D) (htrans : VertexTransitive D) (j : ι) :
    ∃ i k, D i j ∧ D j k ∧ i ≠ k := by
  classical
  obtain ⟨a, b, hab⟩ : ∃ a b, D a b := by
    obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card ι by omega)
    obtain h | ⟨z, h | h, _⟩ := (hconn x y).cases_head
    · exact (hxy h).elim
    · exact ⟨x, z, h⟩
    · exact ⟨z, x, h⟩
  have outgoing (x : ι) : ∃ y, D x y := by
    obtain ⟨σ, he, hd⟩ := htrans a x
    exact ⟨σ b, he ▸ (hd a b).mp hab⟩
  by_contra hno
  have pin {x y z : ι} (h : D x y) (h' : D y z) : x = z := by
    obtain ⟨σ, he, hd⟩ := htrans y j
    by_contra hne
    exact hno ⟨σ x, σ z, he ▸ (hd x y).mp h, he ▸ (hd y z).mp h', σ.injective.ne hne⟩
  have rev {x y : ι} (h : D x y) : D y x := by
    obtain ⟨z, hz⟩ := outgoing y
    rw [pin h hz]
    exact hz
  have onlyNeighbor {x y z : ι} (h : D x y) (h' : D x z ∨ D z x) : z = y :=
    pin (h'.elim rev id) h
  have stays {x : ι} (p : Relation.ReflTransGen (fun u v => D u v ∨ D v u) a x) :
      x = a ∨ x = b := by
    induction p with
    | refl => exact Or.inl rfl
    | tail _ edge ih =>
      rcases ih with he | he
      · exact Or.inr (onlyNeighbor hab (he ▸ edge))
      · exact Or.inl (onlyNeighbor (rev hab) (he ▸ edge))
  have hs : Finset.univ ⊆ ({a, b} : Finset ι) := by
    intro x _
    simpa using stays (hconn a x)
  have hle := (Finset.card_le_card hs).trans Finset.card_le_two
  rw [Finset.card_univ] at hle
  omega

/-- Corollary 5 in the finite model. The symmetry of opposite rates on
one edge forbids self-influence. No injectivity of a local table is needed. -/
theorem every_direction_witness (hc : ∀ d x, 0 < c d x)
    (hsym : ∀ d x, c d (flip d x) = c d x) {C : ℝ} (hC : 0 < C)
    (hn : 3 ≤ Fintype.card ι) (hconn : SkeletonConnected (Influences c))
    (htrans : VertexTransitive (Influences c)) (j : ι) :
    ∃ i k, Witness c C i j k := by
  have distinct {u v : ι} (h : Influences c u v) : u ≠ v := by
    rintro rfl
    obtain ⟨x, hx⟩ := h
    exact hx (hsym _ x)
  obtain ⟨i, k, hij, hjk, hik⟩ := path_of_transitive hn hconn htrans j
  exact ⟨i, k, (witness_iff_path c hc hC i j k).mpr
    ⟨distinct hij, distinct hjk, hik, hij, hjk⟩⟩

end Distinctions.Emergence
