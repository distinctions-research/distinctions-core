module

public import Std

@[expose] public section

/-!
Three discrete ingredients of Signs.md. The caller supplies the list of
possible transcripts and the accepted words per transcript. This file does
not formalize probability, channel bounds, time evolution, or thermodynamics.
-/
namespace Distinctions.Observer.ReturnSigns
universe u v
variable {α : Type u} {β : Type v}

/-- A list of distinct successful words can use at most the total number of
entries in all test lists. -/
theorem distinct_le (xs ys : List α) (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨xn,tail⟩ := List.nodup_cons.mp nd
    have xy : x ∈ ys := sub (by simp)
    have st : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := by
        intro he
        subst y
        exact xn hy
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hy]))
    have h := ih _ tail st
    rw [List.length_erase_of_mem xy] at h
    have nz : ys.length ≠ 0 := by
      intro hzero
      have he : ys = [] := List.length_eq_zero_iff.mp hzero
      simp [he] at xy
    rw [List.length_cons]
    omega

theorem entries_le (choices : List β) (read : β → List α) (s : Nat)
    (size : ∀ c ∈ choices, (read c).length ≤ s) :
    (choices.flatMap read).length ≤ choices.length * s := by
  induction choices with
  | nil => simp
  | cons c cs ih =>
    have head := size c (by simp)
    have tail := ih (by intro y hy; exact size y (by simp [hy]))
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem adaptive_bound (good : List α) (choices : List β) (read : β → List α)
    (nd : good.Nodup)
    (covered : ∀ w ∈ good, ∃ c ∈ choices, w ∈ read c)
    {m g : Nat} (transcripts : choices.length ≤ 2^m)
    (ambiguity : ∀ c ∈ choices, (read c).length ≤ g*g) :
    good.length ≤ 2^m * (g*g) := by
  have hs : good ⊆ choices.flatMap read := by
    intro w hw
    exact List.mem_flatMap.mpr (covered w hw)
  exact Nat.le_trans (distinct_le _ _ nd hs)
    (Nat.le_trans (entries_le _ _ _ ambiguity)
      (Nat.mul_le_mul_right _ transcripts))

theorem full_readout (words : List α) (choices : List β) (read : β → List α)
    (nd : words.Nodup)
    (covered : ∀ w ∈ words, ∃ c ∈ choices, w ∈ read c)
    {m n : Nat} (transcripts : choices.length ≤ 2^m)
    (size : words.length = 2^n)
    (single : ∀ c ∈ choices, (read c).length ≤ 1) : n ≤ m := by
  have b := adaptive_bound words choices read nd covered (g := 1) transcripts single
  rw [size] at b
  apply (Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp
  simpa using b

inductive Chain (link : α → α → Prop) : α → α → Prop where
  | nil (x) : Chain link x x
  | next {x y z} : Chain link x y → link y z → Chain link x z

theorem alignment {link : α → α → Prop} (pick : α → Bool)
    (localFit : ∀ i j, link i j → pick i = pick j)
    (connected : ∀ i j, Chain link i j) (a b : α) : pick a = pick b := by
  have path := connected a b
  clear connected
  induction path with
  | nil => rfl
  | next _ rel ih => exact Eq.trans ih (localFit _ _ rel)

/-- First neighbor index uses the axis of the local lane. -/
def gate (orient u a b x y : Bool) :=
  if orient then u ^^ a ^^ x else u ^^ b ^^ y

theorem undo (o u a b x y : Bool) :
    gate o (gate o u a b x y) a b x y = u := by
  cases o <;> cases u <;> cases a <;> cases b <;> cases x <;> cases y <;> rfl

theorem reflected (o u a b x y : Bool) :
    gate (!o) u b a y x = gate o u a b x y := by
  cases o <;> rfl

theorem past_writes (u b x y : Bool) : gate true u u b x y = x := by
  cases u <;> cases x <;> rfl

theorem future_writes (u a b x : Bool) : gate false u a b x u = b := by
  cases u <;> cases b <;> rfl


def neutral (u p q x y : Bool) :=
  u ^^ p ^^ q ^^ ((x ^^ q) && (y ^^ p))

theorem neutral_undo (u p q x y : Bool) :
    neutral (neutral u p q x y) p q x y = u := by
  cases u <;> cases p <;> cases q <;> cases x <;> cases y <;> rfl

theorem neutral_reflected (u p q x y : Bool) :
    neutral u q p y x = neutral u p q x y := by
  cases u <;> cases p <;> cases q <;> cases x <;> cases y <;> rfl

theorem neutral_past (u x y : Bool) : neutral u u x x y = x := by
  cases u <;> cases x <;> cases y <;> rfl

theorem neutral_future (u q x : Bool) : neutral u u q x u = q := by
  cases u <;> cases q <;> cases x <;> rfl

end Distinctions.Observer.ReturnSigns
