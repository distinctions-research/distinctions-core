module

public import Distinctions.Observer.WitnessTurn
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Why the fourth turn is forced, at every span

Columns are numbered from zero on the left. Dates count delays back from
the rightward return. At column j the two legs meet dates 0 and 2d+j.
Adding adjacent columns shortens the itinerary by one. The same operation
on the other leg shifts its dates by precisely the amount required.

Only the finite trapezoid 0 ≤ j ≤ d, 0 ≤ t ≤ 2d+j matters.
-/

namespace Distinctions.Observer.WitnessTurn.Route

abbrev Field := ℕ → ℕ → Bool

/-- A finite window of the scalar neighbor equation. -/
def Law (e : Field) (d : ℕ) : Prop :=
  ∀ j, j < d → ∀ t, t < 2*d+j →
    (e j t ^^ e j (t+1)) = (e (j+1) t ^^ e (j+1) (t+1) ^^ e (j+1) (t+2))

def shrink (e : Field) : Field := fun j t => e j t ^^ e (j+1) t

variable {d : ℕ} {e : Field}

theorem shrink_law (h : Law e (d+1)) : Law (shrink e) d := by
  intro j hj t ht
  have f : ∀ a b c x y z r s : Bool,
      (a ^^ b) = (c ^^ x ^^ y) → (c ^^ x) = (z ^^ r ^^ s) →
      (a ^^ c ^^ (b ^^ x)) = (c ^^ z ^^ (x ^^ r) ^^ (y ^^ s)) := by decide
  exact f _ _ _ _ _ _ _ _ (h j (by omega) t (by omega)) (h (j+1) (by omega) t (by omega))

/-- Two adjacent equations compress the outgoing leg as well as the returning one. -/
theorem shrink_far (h : Law e (d+1)) (j : ℕ) (hj : j ≤ d) :
    shrink e j (2*d+j) = (e j (2*(d+1)+j) ^^ e (j+1) (2*(d+1)+(j+1))) := by
  have f : ∀ a b c x y z w : Bool,
      (a ^^ b) = (x ^^ y ^^ z) → (b ^^ c) = (y ^^ z ^^ w) →
      (a ^^ x) = (c ^^ w) := by decide
  rw [show 2*(d+1)+j = 2*d+j+2 by omega,
    show 2*(d+1)+(j+1) = 2*d+j+1+2 by omega]
  exact f _ _ _ _ _ _ _ (h j (by omega) (2*d+j) (by omega))
    (h j (by omega) (2*d+j+1) (by omega))

/-- Any agreement of the two legs up to the final column extends to it.
The intermediate paired values may be arbitrary. The interior of the
waiting leg needs no prescribed values. -/
theorem legs (h : Law e d) (paired : ∀ j, j < d → e j 0 = e j (2*d+j)) :
    e d 0 = e d (2*d+d) := by
  induction d generalizing e with
  | zero => rfl
  | succ d ih =>
    have endpts := ih (shrink_law h) (by
      intro j hj
      rw [shrink_far h j (by omega)]
      unfold shrink
      rw [paired j (by omega), paired (j+1) (by omega)])
    rw [shrink_far h d le_rfl] at endpts
    unfold shrink at endpts
    rw [paired d (by omega)] at endpts
    exact (show ∀ x y z : Bool, (x ^^ y) = (x ^^ z) → y = z by decide) _ _ _ endpts

/-- The first three turns and all intervening straights. No condition on D. -/
structure Qualifies (e : Field) (d : ℕ) : Prop where
  pos : 0 < d
  launch : e d (2*d+d) = true
  left : e 0 (2*d) = true
  depart : e 0 0 = true
  wait : ∀ t, 0 < t → t < 2*d → e 0 t = false
  out : ∀ j, 0 < j → j < d → e j (2*d+j) = false
  back : ∀ j, 0 < j → j < d → e j 0 = false

theorem fourth (h : Law e d) (q : Qualifies e d) : e d 0 = true := by
  apply (legs h ?_).trans q.launch
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | pos
  · exact q.depart.trans q.left.symm
  · exact (q.back j pos hj).trans (q.out j pos hj).symm

def turns (c : Color) := decide (c = 1 ∨ c = 2)

abbrev Patch := ℕ → ℕ → Four.State

def flags (p : Patch) : Field := fun j t => turns (p j t).1

/-- A delay increases toward the past. At the left boundary the incoming
control is arbitrary. Elsewhere it is the label of the left neighbor at
the same target date. No independence or stationarity is assumed. -/
structure Wired (p : Patch) (u : ℕ → ℕ → Color) (d : ℕ) : Prop where
  next : ∀ j, j ≤ d → ∀ t, t < 2*d+j → Four.step (u j t) (p j (t+1)) = p j t
  link : ∀ j, j < d → ∀ t, t < 2*d+j → u (j+1) t = (p j t).2

variable {p : Patch} {u : ℕ → ℕ → Color}

theorem Wired.law (w : Wired p u d) : Law (flags p) d := by
  intro j hj t ht
  have l := (Four.visit (u j t) (p j (t+1)).1 (p j (t+1)).2).1
  change (Four.step (u j t) (p j (t+1))).2 =
    add (S (Four.step (u j t) (p j (t+1))).1) (p j (t+1)).1 at l
  rw [w.next j hj.le t ht] at l
  have r := (Four.recurrence _ _ _ _ _ (w.next (j+1) hj (t+1) (by omega))
    (w.next (j+1) hj t (by omega))).2
  rw [w.link j hj t ht, l] at r
  have f : ∀ a b c x y : Color, add (S a) b = add (add (S c) (S x)) y →
    (turns a ^^ turns b) = (turns c ^^ turns x ^^ turns y) := by decide
  exact f _ _ _ _ _ r

theorem Wired.fourth (w : Wired p u d) (q : Qualifies (flags p) d) :
    turns (p d 0).1 = true := Route.fourth w.law q


local infixl:65 " ⊞ " => add

/-- Pauli word modulo phase when the four corners turn. -/
def word (p : Patch) (d : ℕ) : Color :=
  ((p d (2*d+d)).1 ⊞ (p 0 (2*d)).1) ⊞ ((p 0 0).1 ⊞ (p d 0).1)

theorem alternatives (h : Law (flags p) d) (q : Qualifies (flags p) d) :
    word p d = 0 ∨ word p d = 3 := by
  have f : ∀ a b c z : Color, turns a → turns b → turns c → turns z →
    (a ⊞ b) ⊞ (c ⊞ z) = 0 ∨ (a ⊞ b) ⊞ (c ⊞ z) = 3 := by decide
  exact f _ _ _ _ q.launch q.left q.depart (fourth h q)

def perturb (p v : Patch) : Patch :=
  fun j t => ((p j t).1 ⊞ (v j t).1, (p j t).2 ⊞ (v j t).2)

theorem word_add (p v : Patch) (d : ℕ) :
    word (perturb p v) d = word p d ⊞ word v d := by
  have medial : ∀ a b c z : Color,
      (a ⊞ b) ⊞ (c ⊞ z) = (a ⊞ c) ⊞ (b ⊞ z) := by decide
  unfold word perturb
  dsimp only
  rw [medial (p d _).1 (v d _).1, medial (p 0 0).1 (v 0 0).1, medial]

/-- The fixed perturbation is transparent to the entire routing field. -/
theorem flags_add (p v : Patch) (even : ∀ j t, flags v j t = false) :
    flags (perturb p v) = flags p := by
  have f : ∀ a b : Color, turns b = false → turns (a ⊞ b) = turns a := by decide
  funext j t
  exact f _ _ (even j t)

/-- Only the itinerary, including the wait, has to be unchanged. -/
structure Invisible (v : Patch) (d : ℕ) : Prop where
  wait : ∀ t, t ≤ 2*d → flags v 0 t = false
  out : ∀ j, j ≤ d → flags v j (2*d+j) = false
  back : ∀ j, j ≤ d → flags v j 0 = false

theorem Invisible.all {v : Patch} (even : ∀ j t, flags v j t = false) :
    Invisible v d := ⟨fun _ _ => even _ _, fun _ _ => even _ _, fun _ _ => even _ _⟩

theorem Invisible.keep {v : Patch} (i : Invisible v d) (q : Qualifies (flags p) d) :
    Qualifies (flags (perturb p v)) d := by
  have f : ∀ a b : Color, turns b = false → turns (a ⊞ b) = turns a := by decide
  have same (j t) (h : flags v j t = false) :
      flags (perturb p v) j t = flags p j t := f _ _ h
  exact ⟨q.pos, (same _ _ (i.out d le_rfl)).trans q.launch,
    (same _ _ (i.wait _ le_rfl)).trans q.left,
    (same _ _ (i.wait _ (Nat.zero_le _))).trans q.depart,
    fun t a b => (same _ _ (i.wait t b.le)).trans (q.wait t a b),
    fun j a b => (same _ _ (i.out j b.le)).trans (q.out j a b),
    fun j a b => (same _ _ (i.back j b.le)).trans (q.back j a b)⟩

/-- At span one a single initial label 10 suffices. Its two intervening
odd discrepancies lie off the itinerary. The left column stays zero. -/
def short : Patch := fun j t =>
  if j = 1 then match t with
    | 0 => (3,2)
    | 1 => (1,3)
    | 2 => (1,2)
    | _ => (0,2)
  else (0,0)

theorem short_perturbation :
    Wired short (fun _ _ => 0) 1 ∧ Invisible short 1 ∧ word short 1 = 3 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, by decide⟩
  · intro j hj t ht
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · have : t = 0 ∨ t = 1 := by omega
      rcases this with rfl | rfl <;> decide
    · have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
  · intro j hj t _
    have : j = 0 := by omega
    subst j
    rfl
  · intro t _
    rfl
  · intro j hj
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> decide
  · intro j hj
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> decide

section Counting

variable {Ω : Type*}

/-- The finite sample counts initial choices, including multiplicities,
rather than counting distinct output patterns. -/
abbrev OnRoute (history : Ω → Patch) (d : ℕ) :=
  {x : Ω // Qualifies (flags (history x)) d}

def restored (history : Ω → Patch) (d : ℕ) (x : OnRoute history d) : Prop :=
  word (history x.val) d = 0

instance (history : Ω → Patch) (d : ℕ) : DecidablePred (restored history d) :=
  fun _ => inferInstanceAs (Decidable (_ = (0 : Color)))

/-- A fixed route-preserving perturbation of word 11 pairs successes
with failures. The cut must realize this perturbation by an involution.
For a positive route count, the uniform conditional frequency is exactly half. -/
theorem half (history : Ω → Patch) (d : ℕ) [Fintype (OnRoute history d)]
    (law : ∀ x, Law (flags (history x)) d)
    (v : Patch) (even : Invisible v d) (bad : word v d = 3)
    (flip : Ω → Ω) (inv : Function.Involutive flip)
    (realize : ∀ x, history (flip x) = perturb (history x) v) :
    2 * Fintype.card {x // restored history d x} = Fintype.card (OnRoute history d) := by
  let f : OnRoute history d → OnRoute history d := fun x =>
    ⟨flip x.val, by rw [realize]; exact even.keep x.property⟩
  have ff (x) : f (f x) = x := Subtype.ext (inv x.val)
  have toggle (x) : restored history d (f x) ↔ ¬restored history d x := by
    change word (history (flip x.val)) d = 0 ↔ ¬word (history x.val) d = 0
    rw [realize, word_add, bad]
    rcases alternatives (law x.val) x.property with a | a <;> rw [a] <;> decide
  let pair : {x // restored history d x} ≃ {x // ¬restored history d x} :=
    { toFun := fun x => ⟨f x.val, fun h => (toggle x.val).mp h x.property⟩
      invFun := fun x => ⟨f x.val, (toggle x.val).mpr x.property⟩
      left_inv := fun x => Subtype.ext (ff x.val)
      right_inv := fun x => Subtype.ext (ff x.val) }
  have eq := Fintype.card_congr pair
  rw [Fintype.card_subtype_compl] at eq
  have bound := Fintype.card_subtype_le (restored history d)
  omega

end Counting

end Distinctions.Observer.WitnessTurn.Route
