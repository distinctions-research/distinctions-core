module

public import Std

@[expose] public section

/-! ReturnHome XXI. Concrete signed slots and the minimum orbit size for
two permutations with the inferred common square and commutation law.
The hypotheses on the permutations are inputs to this discrete proof. -/
namespace ReturnHome21.Quaternion
set_option maxHeartbeats 1000000

inductive Slot where
  | one | negOne | i | ni | j | nj | k | nk
deriving DecidableEq
open Slot

def slots : List Slot := [one, negOne, i, ni, j, nj, k, nk]

def flip : Slot → Slot
  | one => negOne | negOne => one
  | i => ni | ni => i | j => nj | nj => j | k => nk | nk => k

def leftI : Slot → Slot
  | one => i | negOne => ni | i => negOne | ni => one
  | j => k | nj => nk | k => nj | nk => j

def leftJ : Slot → Slot
  | one => j | negOne => nj | i => nk | ni => k
  | j => negOne | nj => one | k => i | nk => ni

def leftK (x : Slot) := leftI (leftJ x)

-- Normal forms 1, −1, ±i, ±j, ±ij, acting by composition on the left.
def act {α : Type} (p q w : α → α) (s : Slot) (x : α) :=
  match s with
  | one => x | negOne => w x
  | i => p x | ni => w (p x) | j => q x | nj => w (q x)
  | k => p (q x) | nk => w (p (q x))

def mul := act leftI leftJ flip
def inv : Slot → Slot
  | one => one | negOne => negOne | x => flip x
def axis : Slot → Bool
  | i | j | k => true
  | _ => false

theorem complete (s : Slot) : s ∈ slots := by cases s <;> decide

theorem flipFree (s : Slot) : flip (flip s) = s ∧ flip s ≠ s := by
  cases s <;> decide

theorem commonSquare (s : Slot) :
    leftI (leftI s) = flip s ∧ leftJ (leftJ s) = flip s ∧
    leftK (leftK s) = flip s := by cases s <;> decide

theorem anti (a b s : Slot) (ha : axis a = true) (hb : axis b = true) (hne : a ≠ b) :
    mul a (mul b s) = flip (mul b (mul a s)) := by
  cases a <;> cases b <;> simp [axis] at ha hb hne <;> cases s <;> decide

theorem inverse (a s : Slot) :
    mul (inv a) (mul a s) = s ∧ mul a (mul (inv a) s) = s := by
  cases a <;> cases s <;> decide

theorem reverses (a b : Slot) : inv (mul a b) = mul (inv b) (inv a) := by
  cases a <;> cases b <;> decide

-- A quartet ordered [center,c,b,d]. The physical sequence c,b,d
-- induces the forward four-cycle. Each axis needs two disjoint quartets.
def swap (a b x : Slot) := if x = a then b else if x = b then a else x
def quartet (a u x : Slot) :=
  swap u (mul (inv a) u) (swap u (flip u) (swap u (mul a u) x))
def other : Slot → Slot
  | i => j | j => k | _ => i
def layout (a u : Slot) : List Slot := [u, mul a u, flip u, mul (inv a) u]

theorem quartets (a : Slot) (h : axis a = true) :
    (layout a one ++ layout a (other a)).Nodup ∧
    (layout a one ++ layout a (other a)).length = 8 := by
  cases a <;> simp [axis] at h <;> decide

theorem realization (a s : Slot) (h : axis a = true) :
    quartet a (other a) (quartet a one s) = mul a s := by
  cases a <;> simp [axis] at h <;> cases s <;> decide

section Abstract
variable {α : Type} (p q w : α → α)
  (pp : ∀ y, p (p y) = w y) (qq : ∀ y, q (q y) = w y)
  (ww : ∀ y, w (w y) = y) (qp : ∀ y, q (p y) = w (p (q y)))

include pp qq ww qp in
theorem composition (a b : Slot) (x : α) :
    act p q w a (act p q w b x) = act p q w (mul a b) x := by
  have pw : ∀ y, p (w y) = w (p y) := fun y => by rw [← pp y, pp (p y)]
  have qw : ∀ y, q (w y) = w (q y) := fun y => by rw [← qq y, qq (q y)]
  cases a <;> cases b <;> simp [act, mul, leftI, leftJ, flip, pw, qw, pp, qq, ww, qp]

theorem associative (a b c : Slot) : mul a (mul b c) = mul (mul a b) c := by
  apply composition leftI leftJ flip (fun y => (commonSquare y).1)
     (fun y => (commonSquare y).2.1) (fun y => (flipFree y).1)
     (fun y => anti j i y rfl rfl (by decide))

private theorem nontrivial (s : Slot) :
    s = one ∨ s = negOne ∨ mul s s = negOne := by cases s <;> decide

private theorem cancel (a b : Slot) : mul (inv a) b = one ↔ a = b := by
  cases a <;> cases b <;> decide

include pp qq ww qp in
theorem freeAt (x : α) (moved : w x ≠ x) (s : Slot)
    (fixes : act p q w s x = x) : s = one := by
  rcases nontrivial s with h | h | h
  · exact h
  · subst s
    exact (moved fixes).elim
  · have eq := composition p q w pp qq ww qp s s x
    rw [fixes, fixes, h] at eq
    exact (moved eq.symm).elim

include pp qq ww qp in
theorem eightDistinct (x : α) (moved : w x ≠ x) :
    Function.Injective (fun s => act p q w s x) := by
  intro a b he
  change act p q w a x = act p q w b x at he
  apply (cancel a b).mp
  apply freeAt p q w pp qq ww qp x moved
  rw [← composition p q w pp qq ww qp, ← he, composition p q w pp qq ww qp,
      (cancel a a).mpr rfl]
  rfl

-- Unmoved spectator slots are permitted. One moved slot suffices.
include pp qq ww qp in
theorem lowerBound (x : α) (moved : w x ≠ x)
    (all : List α) (covers : ∀ y, y ∈ all) : 8 ≤ all.length := by
  let orbit := slots.map (fun a => act p q w a x)
  have nodup : orbit.Nodup := by
    unfold orbit List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun neq eq =>
      neq (eightDistinct p q w pp qq ww qp x moved eq)) (show slots.Nodup by decide)
  have sub : orbit ⊆ all := fun {y} _ => covers y
  have le := nodup.length_le_of_subset sub
  exact le
end Abstract

section BinaryFlags
variable {α : Type}

-- If every binary job string is invariant under a, b, or their
-- relative action, then two nontrivial involutions must coincide.
-- This part needs no commutation hypothesis.
def Blind (a b : α → α) : Prop :=
  ∀ color : α → Bool, (∀ y, color (a y) = color y) ∨
    (∀ y, color (b y) = color y) ∨ (∀ y, color (a y) = color (b y))

private theorem oneMoved (a b : α → α) (aa : ∀ y, a (a y) = y)
    (bb : ∀ y, b (b y) = y) (active : ∃ y, b y ≠ y)
    (test : Blind a b) (x : α) (move : a x ≠ x) : a x = b x := by
  classical
  by_cases fixed : b x = x
  · -- Two marked slots detect disjoint supports of the involutions.
    have witness : ∃ y, b y ≠ y ∧ y ≠ a x := by
      obtain ⟨z,hz⟩ := active
      by_cases he : z = a x
      · exact ⟨b z, by rw [bb]; exact Ne.symm hz, by rw [← he]; exact hz⟩
      · exact ⟨z,hz,he⟩
    obtain ⟨y,hy,otherSlot⟩ := witness
    have byx : b y ≠ x := by
      intro eq
      have h : y = x := by rw [← bb y, eq, fixed]
      exact hy (by rw [h, fixed])
    let c : α → Bool := fun z => decide (z = x ∨ z = y)
    rcases test c with left | right | both
    · have h := left x
      simp [c, move, Ne.symm otherSlot] at h
    · have h := right y
      simp [c, hy, byx] at h
    · have h := both x
      simp [c, fixed, move, Ne.symm otherSlot] at h
  · -- A single marked slot detects two different mates of that slot.
    let c : α → Bool := fun z => decide (z = x)
    rcases test c with left | right | both
    · have h := left x
      simp [c, move] at h
    · have h := right x
      simp [c, fixed] at h
    · have h := both (a x)
      have eq : b (a x) = x := by simpa [c, aa] using h.symm
      exact (bb (a x)).symm.trans (congrArg b eq)

theorem commonMate (a b : α → α) (aa : ∀ y, a (a y) = y)
    (bb : ∀ y, b (b y) = y) (actA : ∃ y, a y ≠ y)
    (actB : ∃ y, b y ≠ y) (test : Blind a b) : a = b := by
  funext x
  by_cases ma : a x = x
  · by_cases mb : b x = x
    · exact ma.trans mb.symm
    · have rev : Blind b a := by
        intro c
        rcases test c with u | v | t
        · exact .inr (.inl u)
        · exact .inl v
        · exact .inr (.inr (fun y => (t y).symm))
      exact (oneMoved b a bb aa actA rev x mb).symm
  · exact oneMoved a b aa bb actB test x ma

-- In the binary-slot basis, twice the diagonal of
-- 2 Π_a^+ Π_b^+ − I is fixed(a) + fixed(b) + fixed(ab) − 1.
-- The hypothesis is its nonnegativity, stated without subtraction.
def fixedBy (color : α → Bool) (a : α → α) : Prop :=
  ∀ y, color (a y) = color y

noncomputable def mark (color : α → Bool) (a : α → α) : Nat := by
  classical
  exact if fixedBy color a then 1 else 0

def Nonnegative (a b : α → α) : Prop :=
  ∀ c, 1 ≤ mark c a + mark c b + mark c (a ∘ b)

theorem diagonal (a b : α → α) (bb : ∀ y, b (b y) = y)
    (diag : Nonnegative a b) : Blind a b := by
  intro c
  by_cases sa : fixedBy c a
  · exact .inl sa
  by_cases sb : fixedBy c b
  · exact .inr (.inl sb)
  by_cases sab : fixedBy c (a ∘ b)
  · right; right
    intro y
    simpa [Function.comp, bb] using sab (b y)
  · have h := diag c
    simp [mark, sa, sb, sab] at h

theorem forcedEight (p q : α → α)
    (p4 : ∀ y, p (p (p (p y))) = y)
    (q4 : ∀ y, q (q (q (q y))) = y)
    (activeP : ∃ y, p (p y) ≠ y) (activeQ : ∃ y, q (q y) ≠ y)
    (diag : Nonnegative (p ∘ p) (q ∘ q))
    (twist : ∀ y, q (p y) = p (p (p (q y))))
    (all : List α) (covers : ∀ y, y ∈ all) : 8 ≤ all.length := by
  have same := commonMate (p ∘ p) (q ∘ q) p4 q4 activeP activeQ
    (diagonal _ _ q4 diag)
  obtain ⟨x,moved⟩ := activeP
  exact lowerBound p q (p ∘ p) (fun _ => rfl)
    (fun y => congrFun same.symm y) p4 twist x moved all covers
end BinaryFlags

#print axioms complete
#print axioms flipFree
#print axioms commonSquare
#print axioms anti
#print axioms inverse
#print axioms reverses
#print axioms quartets
#print axioms realization
#print axioms composition
#print axioms associative
#print axioms freeAt
#print axioms eightDistinct
#print axioms lowerBound
#print axioms commonMate
#print axioms diagonal
#print axioms forcedEight
end ReturnHome21.Quaternion
