module

public import Spacetime.Probes

/-!
# Probing records when refusals can change them

Deleting common refusals from an idle separating word yields an accepted
prefix and one last offer. This new word works even if the two refusal
mechanisms are unrelated. Exact readable receipts therefore force orthogonal
representations without a preservation condition on a refused memory.

For the lower bound, a refusal may change phases while preserving the
underlying graph. The phase on a pair must be determined by its two rows and
the offer. This allows joint remappings of both signs at the refusing center.
-/

@[expose] public section
namespace PhaseProbe.Active

variable {V A : Type} [DecidableEq V] [AddGroup A]
variable {G H : Table V A} {w : List (Request V A)}

/-- Both records accept each offer before the final, separating offer. -/
inductive Clean : Table V A → Table V A → List (Request V A) → Prop where
  | last {S T} (t : Request V A) (different : ¬ (Allows S t.x t.y ↔ Allows T t.x t.y)) :
      Clean S T [t]
  | more {S T ts} (t : Request V A) (a : Allows S t.x t.y) (b : Allows T t.x t.y)
      (next : Clean (edit S t.x t.y t.d) (edit T t.x t.y t.d) ts) : Clean S T (t :: ts)

theorem prune (h : receipts G w ≠ receipts H w) :
    ∃ v, v.length ≤ w.length ∧ Clean G H v := by
  induction w generalizing G H with
  | nil => exact (h rfl).elim
  | cons t w ih =>
    by_cases e : Allows G t.x t.y ↔ Allows H t.x t.y
    · by_cases a : Allows G t.x t.y
      · have b := e.mp a
        simp only [receipts, ite_eq_left a, ite_eq_left b, ne_eq, List.cons.injEq, true_and] at h
        obtain ⟨v, l, c⟩ := ih h
        exact ⟨t :: v, Nat.succ_le_succ l, .more t a b c⟩
      · have b := mt e.mpr a
        simp only [receipts, ite_eq_right a, ite_eq_right b, ne_eq, List.cons.injEq, true_and] at h
        obtain ⟨v, l, c⟩ := ih h
        exact ⟨v, l.trans (Nat.le_succ _), c⟩
    exact ⟨[t], by simp, .last t e⟩

theorem first_difference [Fintype V] (size : 4 ≤ Fintype.card V)
    (g : Legal G) (b : Legal H) (diff : G ≠ H) :
    ∃ w, w.length ≤ 4 ∧ Clean G H w := by
  obtain ⟨_, l, h⟩ := four_probes size g b diff
  obtain ⟨v, k, c⟩ := prune h
  exact ⟨v, k.trans l, c⟩

abbrev Policy (V A : Type) [Zero A] := Table V A → Request V A → Table V A

open scoped Classical in
noncomputable def trace (R : Policy V A) (G : Table V A) :
    List (Request V A) → List Bool
  | [] => []
  | t :: ts =>
    if Allows G t.x t.y then true :: trace R (edit G t.x t.y t.d) ts
    else false :: trace R (R G t) ts

theorem Clean.separates (h : Clean G H w) (R U : Policy V A) :
    trace R G w ≠ trace U H w := by
  induction h with
  | @last S T t e =>
    by_cases a : Allows S t.x t.y
    · have b : ¬ Allows T t.x t.y := fun b => e (iff_of_true a b)
      simp [trace, a, b]
    · have b : Allows T t.x t.y := by
        by_contra c
        exact e (iff_of_false a c)
      simp [trace, a, b]
  | more t a b _ ih => simpa [trace, a, b] using ih

/-- One pair-dependent word, chosen before specifying either refusal law. -/
theorem four [Fintype V] (size : 4 ≤ Fintype.card V)
    (g : Legal G) (b : Legal H) (diff : G ≠ H) :
    ∃ w, w.length ≤ 4 ∧ ∀ R U : Policy V A, trace R G w ≠ trace U H w := by
  obtain ⟨w, l, h⟩ := first_difference size g b diff
  exact ⟨w,l,h.separates⟩

section Memory
variable {M K : Type} [Zero M] [AddZeroClass K]
  {B : M → M → K} {post : Request V A → M → Bool → M}
  {rep : Table V A → M → Prop} {x y : M}

/-- The refused branch need not represent any table. -/
structure Readout (B : M → M → K) (post : Request V A → M → Bool → M)
    (rep : Table V A → M → Prop) : Prop where
  left : ∀ y, B 0 y = 0
  right : ∀ x, B x 0 = 0
  preserve : ∀ t x y, B x y =
    B (post t x true) (post t y true) + B (post t x false) (post t y false)
  accept : ∀ {G x}, rep G x → ∀ t : Request V A, Allows G t.x t.y →
    post t x false = 0 ∧ rep (edit G t.x t.y t.d) (post t x true)
  refuse : ∀ {G x}, rep G x → ∀ t : Request V A, ¬ Allows G t.x t.y → post t x true = 0

theorem of_readable (r : Readable B post rep) : Readout B post rep :=
  ⟨r.left, r.right, r.preserve, r.accept, fun u t a => (r.refuse u t a).1⟩

theorem Clean.zero (h : Clean G H w) (r : Readout B post rep)
    (u : rep G x) (v : rep H y) : B x y = 0 := by
  induction h generalizing x y with
  | @last S T t e =>
    rw [r.preserve t]
    by_cases a : Allows S t.x t.y
    · have b : ¬ Allows T t.x t.y := fun b => e (iff_of_true a b)
      rw [(r.accept u t a).1, r.refuse v t b, r.left, r.right, add_zero]
    · have b : Allows T t.x t.y := by
        by_contra c
        exact e (iff_of_false a c)
      rw [r.refuse u t a, (r.accept v t b).1, r.left, r.right, add_zero]
  | more t a b _ ih =>
    obtain ⟨z,u'⟩ := r.accept u t a
    rw [r.preserve t, z, r.left, add_zero]
    exact ih u' (r.accept v t b).2

theorem orthogonal [Fintype V] (size : 4 ≤ Fintype.card V)
    (g : Legal G) (b : Legal H) (diff : G ≠ H)
    (r : Readout B post rep) (u : rep G x) (v : rep H y) : B x y = 0 := by
  obtain ⟨_, _, h⟩ := first_difference size g b diff
  exact h.zero r u v

end Memory

/-! ## Four can be necessary even for active refusals -/

section Delay

/-- A failed request may rewrite signs. It preserves the occupied edges,
and equal endpoint rows produce the same new phase on that edge. -/
structure Local (R : Policy V A) : Prop where
  legal : ∀ {S}, Legal S → ∀ t, ¬ Allows S t.x t.y → Legal (R S t)
  support : ∀ {S}, Legal S → ∀ t, ¬ Allows S t.x t.y →
    ∀ i j, R S t i j = 0 ↔ S i j = 0
  pair : ∀ {S T}, Legal S → Legal T → ∀ t, ¬ Allows S t.x t.y →
    ¬ Allows T t.x t.y → ∀ i j, S i = T i → S j = T j → R S t i j = R T t i j

variable {R : Policy V A}

def Same (R : Policy V A) (G H : Table V A) (n : ℕ) :=
  ∀ w : List (Request V A), w.length ≤ n → trace R G w = trace R H w

omit [DecidableEq V] in
theorem Local.allows (r : Local R) (g : Legal G) (t : Request V A)
    (stop : ¬ Allows G t.x t.y) (i j : V) :
    Allows (R G t) i j ↔ Allows G i j := by
  simp only [Allows, Room, ne_eq, r.support g t stop]

theorem decide_head {n : ℕ} (e : Agree G H (n+1)) (t : Request V A) :
    Allows G t.x t.y ↔ Allows H t.x t.y :=
  ⟨fun a => (e.step t.diff t.nz a).1,
    fun b => (Agree.step (G := H) (H := G) (n := n)
      (fun w hw => (e w hw).symm) t.diff t.nz b).1⟩

theorem singleton (eq : ∀ t : Request V A, Allows G t.x t.y ↔ Allows H t.x t.y) :
    Same R G H 1 := by
  intro w hw
  cases w with
  | nil => rfl
  | cons t w =>
    have h : w = [] := by simpa using hw
    rw [h]
    by_cases a : Allows G t.x t.y
    · simp [trace, a, (eq t).mp a]
    · simp [trace, a, mt (eq t).mpr a]

theorem two (r : Local R) (g : Legal G) (b : Legal H) (e : Agree G H 2) :
    Same R G H 2 := by
  intro w hw
  cases w with
  | nil => rfl
  | cons t w =>
    have len : w.length ≤ 1 := Nat.le_of_succ_le_succ hw
    by_cases a : Allows G t.x t.y
    · obtain ⟨a',e'⟩ := e.step t.diff t.nz a
      simpa [trace, a, a'] using singleton (R := R) (decide_head e') w len
    · have a' := mt (decide_head e t).mpr a
      have f : Same R (R G t) (R H t) 1 := by
        apply singleton
        intro u
        rw [r.allows g t a, r.allows b t a']
        exact decide_head e _
      simpa [trace, a, a'] using f w len

omit [DecidableEq V] in
theorem common_after {P : V → Prop} (r : Local R) (g : Legal G) (b : Legal H)
    (c : Cut P G) (e : Common P G H)
    (t : Request V A) (a : ¬ Allows G t.x t.y) (a' : ¬ Allows H t.x t.y) :
    Common P (R G t) (R H t) := by
  intro i j out
  by_cases z : G i j = 0
  · exact ((r.support g t a _ _).mpr z).trans
      ((r.support b t a' _ _).mpr ((e _ _ out).symm.trans z)).symm
  have off : ¬ P i ∧ ¬ P j := by
    constructor
    · intro h
      exact z (c i j h (fun k => out ⟨h,k⟩))
    · intro h
      exact z ((g.sym i j).trans (c j i h (fun k => out ⟨k,h⟩)))
  exact r.pair g b t a a' i j (funext fun k => e _ _ (fun f => off.1 f.1))
    (funext fun k => e _ _ (fun f => off.2 f.1))

theorem three {P : V → Prop} (r : Local R) (p : PairSide P)
    (g : Legal G) (b : Legal H) (e : Common P G H) (c : Cut P G)
    (u : Unchanged P G H) (s : Jam P G) : Same R G H 3 := by
  have eq := delay_three P p g b e c u s
  intro w hw
  cases w with
  | nil => rfl
  | cons t w =>
    have len : w.length ≤ 2 := Nat.le_of_succ_le_succ hw
    by_cases a : Allows G t.x t.y
    · obtain ⟨a',eq'⟩ := eq.step t.diff t.nz a
      simpa [trace, a, a'] using
        two r (g.after t.diff a _) (b.after t.diff a' _) eq' w len
    · have a' := mt (decide_head eq t).mpr a
      have g' := r.legal g t a
      have b' := r.legal b t a'
      have f : Agree (R G t) (R H t) 2 := by
        refine delay_two P p g' b' (common_after r g b c e t a a') ?_ (.inl ?_)
        · exact fun i j v v' => (r.support g t a i j).mpr (c i j v v')
        · intro i j v v'
          rw [r.support g t a i j, r.support b t a' i j]
          exact u i j v v'
      simpa [trace, a, a'] using two r g' b' f w len

/-- The same two initial candidates witness the lower bound for every
local support-preserving refusal policy, even a policy chosen afterwards. -/
theorem sharp :
    ∃ G H : Table (Fin 5) (ZMod 3), Legal G ∧ Legal H ∧ G ≠ H ∧
      ∀ R, Local R → Same R G H 3 := by
  refine ⟨exampleGraph 1, exampleGraph 2, example_legal _, example_legal _, ?_, ?_⟩
  · intro h
    exact (by decide : exampleGraph 1 0 1 ≠ exampleGraph 2 0 1)
      (congrFun (congrFun h 0) 1)
  intro R r
  apply three (P := inside) r _ (example_legal _) (example_legal _)
  · unfold Common inside
    decide
  · unfold Cut inside
    decide
  · unfold Unchanged inside
    decide
  · unfold Jam Room inside
    decide
  · unfold PairSide inside
    decide

end Delay

/-- An active response negates the phases incident on the initiator. -/
def reverseSigns (G : Table V A) (t : Request V A) : Table V A :=
  fun i j => if i = t.x ∨ j = t.x then -G i j else G i j

theorem reverse_support (G : Table V A) (t : Request V A) (i j : V) :
    reverseSigns G t i j = 0 ↔ G i j = 0 := by
  unfold reverseSigns
  split <;> simp

theorem reverse_local : Local (reverseSigns (V := V) (A := A)) := by
  constructor
  · intro S s t _
    constructor
    · intro i j
      simp only [reverseSigns, s.sym i j, or_comm]
    · exact fun i => (reverse_support S t i i).mpr (s.loop i)
    · intro i j k l
      simp only [ne_eq, reverse_support]
      exact s.bound i j k l
  · exact fun _ t _ => reverse_support _ t
  · intro S T _ _ t _ _ i j eq _
    simp only [reverseSigns,eq]

theorem active_example :
    ∃ (G : Table (Fin 5) (ZMod 3)) (t : Request (Fin 5) (ZMod 3)),
      Legal G ∧ ¬ Allows G t.x t.y ∧ reverseSigns G t ≠ G := by
  let t : Request (Fin 5) (ZMod 3) := ⟨2,0,1,by decide,by decide⟩
  refine ⟨exampleGraph 1, t, example_legal _, ?_, ?_⟩
  · unfold Allows Room
    unfold t
    decide
  · intro eq
    have ne : reverseSigns (exampleGraph 1) t 2 3 ≠ exampleGraph 1 2 3 := by
      unfold t
      decide
    exact ne (congrFun (congrFun eq 2) 3)

end PhaseProbe.Active
