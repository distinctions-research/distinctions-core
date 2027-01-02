module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel

/-!
# Moving loop constraints

An operation crosses a pair of names with equal and opposite internal
translations. It is transported by conjugation. A potential assigns a local
zero at each name. Its existence is invariant under all legal transfers.

There is a quantifier subtlety for three parallel copies. Given nonconstant
offsets one can choose a move that changes a second permission. A fixed
active move need not change any other permission.
-/

@[expose] public section

namespace LoopBit

variable {X V G I : Type*}

def carry (x y : X → X) : X → X := fun s => y (x (y s))

def active (x y : X → X) : Prop := carry x y ≠ x

theorem transport_forced (x y x' : X → X) (hy : Function.Involutive y)
    (h : ∀ s, x' (y s) = y (x s)) : x' = carry x y := by
  funext s
  simpa only [carry, hy s] using h (y s)

theorem undo (x y : X → X) (hy : Function.Involutive y) :
    carry (carry x y) y = x := by
  funext s
  simp only [carry, hy _]

theorem closed (x y : X → X) (hx : Function.Involutive x) (hy : Function.Involutive y) :
    Function.Involutive (carry x y) := by
  intro s
  simp only [carry, hy _, hx _]


def respects (p : V → G) (op : V × G → V × G) : Prop :=
  ∀ v : V, (op (v,p v)).2 = p (op (v,p v)).1

theorem respects_carry (p : V → G) (x y : V × G → V × G)
    (hx : respects p x) (hy : respects p y) : respects p (carry x y) := by
  intro v
  let t := y (v,p v)
  have ht : t = (t.1,p t.1) := Prod.ext rfl (hy v)
  let u := x t
  have hu : u = (u.1,p u.1) := by
    refine Prod.ext rfl ?_
    change (x t).2 = p (x t).1
    rw [ht]
    exact hx _
  change (y u).2 = p (y u).1
  rw [hu]
  exact hy _

/-- Failure to find a consistent local zero is the physical bit. -/
def charged (F : I → V × G → V × G) : Prop := ¬ ∃ p, ∀ i, respects p (F i)

section Dynamics
variable [DecidableEq I]

def pivot (F : I → X → X) (i j : I) :=
  fun k => if k = i then carry (F i) (F j) else F k

theorem respects_pivot (F : I → V × G → V × G) (i j : I)
    (hij : i ≠ j) (hy : Function.Involutive (F j)) (p : V → G) :
    (∀ k, respects p (pivot F i j k)) ↔ ∀ k, respects p (F k) := by
  constructor
  · intro h k
    by_cases hk : k = i
    · subst k
      have hj : respects p (F j) := by simpa [pivot, hij.symm] using h j
      have hi : respects p (carry (F i) (F j)) := by simpa [pivot] using h i
      rw [← undo (F i) (F j) hy]
      exact respects_carry p _ _ hi hj
    · simpa [pivot, hk] using h k
  · intro h k
    unfold pivot
    split
    · exact respects_carry p _ _ (h i) (h j)
    · exact h k

/-- Only distinct slots with a productive encounter are allowed to fire. -/
inductive History : (I → X → X) → (I → X → X) → Prop
  | empty (F) : History F F
  | step {F H} (h : History F H) (i j : I) (hne : i ≠ j)
      (hinv : Function.Involutive (H j)) (ha : active (H i) (H j)) :
    History F (pivot H i j)

theorem invariant {F H : I → V × G → V × G} (h : History F H) :
    charged H ↔ charged F := by
  induction h with
  | empty => rfl
  | @step H _ i j hij hy _ ih =>
    refine Iff.trans ?_ ih
    exact not_congr (exists_congr (respects_pivot H i j hij hy))

end Dynamics

variable [DecidableEq V] [AddCommGroup G]

def wire (a b : V) (r : G) (s : V × G) : V × G :=
  if s.1 = a then (b,s.2 + r) else if s.1 = b then (a,s.2 - r) else s

theorem involutive (a b : V) (r : G) (hab : a ≠ b) : Function.Involutive (wire a b r) := by
  rintro ⟨v,t⟩
  by_cases ha : v = a
  · subst v
    simp [wire, hab.symm]
  by_cases hb : v = b
  · subst v
    simp [wire, hab.symm]
  simp [wire, ha, hb]

theorem wire_respects (a b : V) (r : G) (p : V → G) :
    respects p (wire a b r) ↔ p a + r = p b := by
  constructor
  · intro h
    simpa [wire] using h a
  · intro h v
    by_cases ha : v = a
    · subst v
      simpa [wire] using h
    by_cases hb : v = b
    · subst v
      simp [wire, ha, ← h]
    simp [wire, ha, hb]

def rebase (p : V → G) (s : V × G) := (s.1,s.2 + p s.1)

/-- Local changes of zero translate an offset by a coboundary. -/
theorem gauge (a b : V) (r : G) (p : V → G) (s : V × G) :
    rebase p (wire a b r s) = wire a b (r + p b - p a) (rebase p s) := by
  rcases s with ⟨v,t⟩
  by_cases ha : v = a
  · subst v
    simp [rebase, wire]
    abel
  by_cases hb : v = b
  · subst v
    simp [rebase, wire, ha]
    abel
  simp [rebase, wire, ha, hb]

theorem slide {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (r s : G) : carry (wire a b r) (wire b c s) = wire a c (r+s) := by
  funext ⟨v,t⟩
  by_cases ha : v = a
  · subst v
    simp [carry, wire, hab, hac, add_assoc]
  by_cases hb : v = b
  · subst v
    simp [carry, wire, hab.symm, hbc.symm, hac.symm, hbc]
  by_cases hc : v = c
  · subst v
    simp [carry, wire, hbc.symm, hab.symm, hac.symm, hab, hac]
    abel
  simp [carry, wire, ha, hb, hc]

theorem parallel {a b : V} (hab : a ≠ b) (r s : G) :
    carry (wire a b r) (wire a b s) = wire a b (s+s-r) := by
  funext ⟨v,t⟩
  by_cases ha : v = a
  · subst v
    simp [carry, wire, hab.symm]
    abel
  by_cases hb : v = b
  · subst v
    simp [carry, wire, hab.symm]
    abel
  simp [carry, wire, ha, hb]

theorem active_parallel {a b : V} (hab : a ≠ b) (r s : G) :
    active (wire a b r) (wire a b s) ↔ (s-r) + (s-r) ≠ 0 := by
  rw [active, parallel hab]
  apply not_congr
  constructor
  · intro h
    have he := congrArg (fun f : V × G → V × G => (f (a,0)).2) h
    simp [wire] at he
    calc
      _ = s+s-r-r := by abel
      _ = 0 := by rw [he, sub_self]
  · intro h
    have he : s+s-r = r := sub_eq_zero.mp (by convert h using 1; abel)
    rw [he]


/-- The oriented difference flips. Its zero/nonzero test is unchanged. -/
theorem difference_flip (r s : G) : (s+s-r) - s = -(r-s) := by abel

theorem binary_blind {a b : V} (hab : a ≠ b) (r s : ZMod 2) :
    ¬ active (wire a b r) (wire a b s) := by
  rw [active_parallel hab]
  exact (by decide : ∀ r s : ZMod 2, ¬ ((s-r)+(s-r) ≠ 0)) r s

theorem ternary_detects {a b : V} (hab : a ≠ b) (r s : ZMod 3) :
    active (wire a b r) (wire a b s) ↔ r ≠ s := by
  rw [active_parallel hab]
  exact (by decide : ∀ r s : ZMod 3, (s-r)+(s-r) ≠ 0 ↔ r ≠ s) r s

/-- If the helper and third copy coincide, moving a distinct offset
around the helper changes none of the three pair permissions. -/
theorem third_switch (r s t : ZMod 3) (hrs : r ≠ s) :
    ((r ≠ t ↔ ¬ (s+s-r ≠ t)) ↔ s ≠ t) := by
  exact (by decide : ∀ r s t : ZMod 3, r ≠ s → ((r ≠ t ↔ ¬ (s+s-r ≠ t)) ↔ s ≠ t)) r s t hrs

theorem choice_of_direction (r s t : ZMod 3) (hrs : r ≠ s) :
    (r ≠ t ↔ ¬ (s+s-r ≠ t)) ∨ (s ≠ t ↔ ¬ (r+r-s ≠ t)) := by
  by_cases h : s ≠ t
  · exact .inl ((third_switch _ _ _ hrs).mpr h)
  · exact .inr ((third_switch _ _ _ hrs.symm).mpr (by grind))

theorem consumption {a b : V} (hab : a ≠ b) :
    let z := wire a b (0 : ZMod 3)
    let o := wire a b (1 : ZMod 3)
    let y := carry z o
    ¬ active z z ∧ active z o ∧ active y z ∧ ¬ active (carry y z) o := by
  dsimp only
  rw [parallel hab, parallel hab]
  simp only [ternary_detects hab]
  decide

/-- Active 1 ← 0 on offsets (1,0,0) gives (2,0,0). -/
theorem no_third_change {a b : V} (hab : a ≠ b) :
    let z := wire a b (0 : ZMod 3)
    let o := wire a b (1 : ZMod 3)
    active o z ∧ active (carry o z) z ∧ ¬ active z z := by
  dsimp only
  rw [parallel hab]
  simp only [ternary_detects hab]
  decide

/-- Parallel operations are flat together exactly at equal offsets. -/
theorem parallel_charge {a b : V} (hab : a ≠ b) (r s : G) :
    charged (fun i : Bool => if i then wire a b r else wire a b s) ↔ r ≠ s := by
  unfold charged
  apply not_congr
  constructor
  · rintro ⟨p,h⟩
    have hr : p a + r = p b := by simpa [wire_respects] using h true
    have hs : p a + s = p b := by simpa [wire_respects] using h false
    exact add_left_cancel (hr.trans hs.symm)
  · intro h
    refine ⟨fun x => if x = a then 0 else s, ?_⟩
    intro i
    cases i <;> simp [wire_respects, hab.symm, h]

/-- Detection on a parallel pair is exactly detection of the gauge obstruction. -/
theorem detect_charge {a b : V} (hab : a ≠ b) (r s : ZMod 3) :
    active (wire a b r) (wire a b s) ↔
      charged (fun i : Bool => if i then wire a b r else wire a b s) := by
  rw [ternary_detects hab, parallel_charge hab]

/-! From a potential to holonomy and back. A stored bit is observable on a
closed route. Existence of the route does not imply rapid sampling. -/
structure Edge (V G : Type*) where
  src : V
  dst : V
  shift : G

def family (E : I → Edge V G) (i : I) := wire (E i).src (E i).dst (E i).shift

/-- Walk with its accumulated translation. Reverse traversal changes the sign. -/
inductive Walk (E : I → Edge V G) : V → V → G → Prop where
  | stay (a) : Walk E a a 0
  | edge (i) : Walk E (E i).src (E i).dst (E i).shift
  | join {a b c r s} : Walk E a b r → Walk E b c s → Walk E a c (r+s)
  | back {a b r} : Walk E a b r → Walk E b a (-r)

theorem telescope {E : I → Edge V G} {p : V → G} (hp : ∀ i, respects p (family E i))
    {a b : V} {r : G} (h : Walk E a b r) : p a + r = p b := by
  induction h with
  | stay => exact add_zero _
  | edge i => exact (wire_respects _ _ _ _).mp (hp i)
  | join _ _ hr hs => rw [← add_assoc, hr, hs]
  | back _ hr => rw [← hr]; abel

theorem holonomy {E : I → Edge V G} {o : V} (hc : ∀ a, ∃ r, Walk E o a r) :
    charged (family E) ↔ ∃ r, Walk E o o r ∧ r ≠ 0 := by
  constructor
  · intro hb
    by_contra hflat
    choose p hp using hc
    apply hb
    refine ⟨p, fun i => (wire_respects _ _ _ _).mpr ?_⟩
    apply sub_eq_zero.mp
    rw [sub_eq_add_neg]
    exact of_not_not (fun h => hflat ⟨_, .join (.join (hp _) (.edge i)) (.back (hp _)), h⟩)
  · rintro ⟨r,hr,hne⟩ ⟨p,hp⟩
    exact hne (add_left_cancel ((telescope hp hr).trans (add_zero (p o)).symm))

theorem moving_holonomy {J : Type*} [DecidableEq J] {E F : J → Edge V G} {o t : V}
    (he : ∀ a, ∃ r, Walk E o a r) (hf : ∀ a, ∃ r, Walk F t a r)
    (h : History (family E) (family F)) :
    (∃ r, Walk F t t r ∧ r ≠ 0) ↔ ∃ r, Walk E o o r ∧ r ≠ 0 := by
  rw [← holonomy hf, ← holonomy he, invariant h]

/-- Growing a forest one fresh endpoint at a time. Edges can be oriented
towards the fresh vertex. -/
inductive Forest : List (Edge V G) → Prop where
  | empty : Forest []
  | add {es : List (Edge V G)} {a b : V} (r : G) (h : Forest es) (hab : a ≠ b)
      (fresh : ∀ e ∈ es, e.src ≠ b ∧ e.dst ≠ b) : Forest (⟨a,b,r⟩ :: es)

theorem forest_flat {es : List (Edge V G)} (hf : Forest es) :
    ∃ p : V → G, ∀ e ∈ es, respects p (wire e.src e.dst e.shift) := by
  induction hf with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @add es a b r _ hab fresh ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨fun i => if i = b then p a + r else p i, ?_⟩
    intro e he
    rw [wire_respects]
    rcases List.mem_cons.mp he with h | h
    · subst e
      simp [hab]
    · simpa only [(fresh _ h).1, (fresh _ h).2, ite_false] using
        ((wire_respects _ _ _ _).mp (hp e h))

section Exchange
variable [DecidableEq I]

def exchange (F : I → X → X) (i j : I) :=
  fun k => if k = i then F j else if k = j then F i else F k

/-- Three productive transports exchange two neighboring operations. -/
theorem swap_history {F H : I → X → X} (prior : History F H) {i j : I} (hij : i ≠ j)
    (hx : Function.Involutive (H i)) (hy : Function.Involutive (H j))
    (braid : carry (H i) (H j) = carry (H j) (H i))
    (hne : H i ≠ H j) (ha : active (H i) (H j)) :
    History F (exchange H i j) := by
  let x := H i
  let y := H j
  let z := carry x y
  change Function.Involutive x at hx
  change Function.Involutive y at hy
  have hz : Function.Involutive z := closed x y hx hy
  have hzy : z ≠ y := by
    intro e
    have hp := congrArg (fun f => carry f y) e
    rw [show z = carry x y from rfl, undo _ _ hy] at hp
    apply hne
    exact hp.trans (by funext s; exact hy (y s))
  have hz₁ : carry y z = x := by
    funext s
    change y (x (y (y (z s)))) = x s
    rw [hy, show z = carry y x from braid]
    change y (x (x (y (x s)))) = _
    rw [hx,hy]
  have hz₂ : carry z x = y := by rw [show z = carry y x from braid, undo _ _ hx]
  let H₁ := pivot H i j
  let H₂ := pivot H₁ j i
  have h₁ : History F H₁ := prior.step i j hij hy ha
  have hi : H₁ i = z := by simp [H₁,pivot,z,x,y]
  have hj : H₁ j = y := by simp [H₁,pivot,hij.symm,y]
  have h₂ : History F H₂ := by
    apply h₁.step j i hij.symm
    · rwa [hi]
    · rw [active, hj, hi, hz₁]
      exact hne
  have hi' : H₂ i = z := by simp [H₂,pivot,hij,hi]
  have hj' : H₂ j = x := by simp [H₂,pivot,hj,hi,hz₁]
  have h₃ : History F (pivot H₂ i j) := by
    apply h₂.step i j hij
    · rw [hj']; exact hx
    · rw [active, hi', hj', hz₂]
      exact hzy.symm
  have he : pivot H₂ i j = exchange H i j := by
    funext k
    by_cases hk : k = i
    · simp [hk, pivot, exchange, hi', hj', hz₂,y]
    by_cases hl : k = j
    · simp [hl, exchange, pivot, hij.symm,hj',x]
    simp [pivot,exchange,hk,hl,H₁,H₂]
  rw [he] at h₃
  exact h₃

theorem flip {a b : V} (hab : a ≠ b) (r : G) : wire a b r = wire b a (-r) := by
  funext ⟨v,t⟩
  by_cases ha : v = a
  · simp [wire, ha, hab]
  by_cases hb : v = b
  · simp [wire, hb,hab.symm,sub_eq_add_neg]
  simp [wire,ha,hb]

theorem neighbor_swap {F H : I → V × G → V × G} (prior : History F H)
    {i j : I} (hij : i ≠ j) {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {r s : G} (hi : H i = wire a b r) (hj : H j = wire b c s) :
    History F (exchange H i j) := by
  apply swap_history prior hij
  · rw [hi]; exact involutive a b r hab
  · rw [hj]; exact involutive b c s hbc
  · rw [hi,hj,slide hab hbc hac, flip hbc, flip hab,
        slide hbc.symm hab.symm hac.symm, flip hac.symm, neg_add_rev, neg_neg, neg_neg]
  · rw [hi,hj]
    intro h
    have he := congrArg (fun f : V × G → V × G => (f (a,0)).1) h
    simp [wire, hab, hac, hab.symm] at he
  · rw [active, hi, hj, slide hab hbc hac]
    intro h
    have he := congrArg (fun f : V × G → V × G => (f (a,0)).1) h
    simp [wire, hbc.symm] at he

end Exchange

namespace Example

inductive Slot | first | second | third | fourth | fifth deriving DecidableEq
open Slot

abbrev Name := Fin 5

def start (r : G) : Slot → Name × G → Name × G
  | first => wire 0 1 0
  | second => wire 0 1 r
  | third => wire 1 2 0
  | fourth => wire 2 3 0
  | fifth => wire 3 4 0

def finish (r : G) : Slot → Name × G → Name × G
  | first => wire 1 2 0
  | second => wire 2 3 0
  | third => wire 0 1 r
  | fourth => wire 0 1 0
  | fifth => wire 3 4 0

/-- Nine productive moves shift the parallel pair to disjoint slots.
The sequence works for every offset, including the neutral one. -/
theorem turnover (r : G) : History (start r) (finish r) := by
  have h₀ := History.empty (start r)
  have h₁ := neighbor_swap h₀ (i := second) (j := third) (by decide)
    (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
    (r := r) (s := 0) rfl rfl
  have h₂ := neighbor_swap h₁ (i := second) (j := fourth) (by decide)
    (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
    (r := 0) (s := 0) rfl rfl
  have h₃ := neighbor_swap h₂ (i := first) (j := fourth) (by decide)
    (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
    (r := 0) (s := 0) rfl rfl
  have he : exchange (exchange (exchange (start r) second third) second fourth)
      first fourth = finish r := by
    funext k
    cases k <;> rfl
  rwa [he] at h₃

theorem start_charge (r : G) : charged (start r) ↔ r ≠ 0 := by
  unfold charged
  apply not_congr
  constructor
  · rintro ⟨p,hp⟩
    have h₁ : p 0 + 0 = p 1 := (wire_respects _ _ _ _).mp (hp first)
    have h₂ : p 0 + r = p 1 := (wire_respects _ _ _ _).mp (hp second)
    exact add_left_cancel (h₂.trans h₁.symm)
  · rintro rfl
    refine ⟨fun _ => 0, ?_⟩
    intro i
    cases i <;> simp [start,wire_respects]

theorem carried_bit (r : ZMod 3) :
    (charged (finish r) ↔ charged (start r)) ∧
    (active (finish r third) (finish r fourth) ↔ charged (start r)) := by
  refine ⟨invariant (turnover r), ?_⟩
  rw [start_charge]
  exact ternary_detects (by decide : (0 : Name) ≠ 1) r 0

end Example
end LoopBit
