module

public import Distinctions.Observer.ReturnTransfer
public import Distinctions.Observer.ReturnHandoff

@[expose] public section

/-!
# Opposite readers of a fair word

There are K tests on K+3 letters. The left report sees through the end of
its pair. The right report sees back to the start of its pair. They need
agree only on histories being counted. Each reader has its own pairing,
since the hidden letters at a cut are at opposite ends.
-/

noncomputable section
namespace Distinctions.Observer.ReturnPath
open Finset

abbrev Word (K : ℕ) := Fin (K+3) → Bool
variable {K : ℕ}

def slot (i : Fin K) (j : Fin 4) : Fin (K+3) := ⟨i.val + j.val, by omega⟩

def past (i : Fin K) (x : Word K) := x (slot i 0) ^^ x (slot i 1)
def future (i : Fin K) (x : Word K) := x (slot i 2) ^^ x (slot i 3)
def challenge (i : Fin K) (x : Word K) := past i x ^^ future i x

def toggle (j : Fin (K+3)) (x : Word K) : Word K :=
  fun k => if k = j then !(x k) else x k

def switch (j : Fin (K+3)) : Word K ≃ Word K where
  toFun := toggle j
  invFun := toggle j
  left_inv x := by funext k; by_cases h : k = j <;> simp [toggle,h]
  right_inv x := by funext k; by_cases h : k = j <;> simp [toggle,h]

theorem other (i j : Fin K) (a b : Fin 4) (x : Word K)
    (h : i.val + a.val ≠ j.val + b.val) :
    switch (slot j b) x (slot i a) = x (slot i a) :=
  if_neg (show slot i a ≠ slot j b from fun e => h (congrArg Fin.val e))

theorem changed (j : Fin (K+3)) (x : Word K) :
    switch j x j = !(x j) := if_pos rfl

def FromLeft (Y : Fin K → Word K → Bool) : Prop :=
  ∀ i x y, (∀ k : Fin (K+3), k.val ≤ i.val+1 → x k = y k) → Y i x = Y i y

def FromRight (Y : Fin K → Word K → Bool) : Prop :=
  ∀ i x y, (∀ k : Fin (K+3), i.val+2 ≤ k.val → x k = y k) → Y i x = Y i y

def miss (Y A : Fin K → Word K → Bool) (i : Fin K) (x : Word K) := Y i x ^^ A i x

def leftScan {Y : Fin K → Word K → Bool} (h : FromLeft Y) :
    Scan (fun _ => 1) challenge (miss Y past) where
  flip i := switch (slot i 3)
  mass _ _ := rfl
  old i j lt x := by
    unfold challenge past future
    rw [other j i 0 3 x (by omega),
      other j i 1 3 x (by omega),
      other j i 2 3 x (by omega),
      other j i 3 3 x (by omega)]
  fresh i x := by
    unfold challenge past future
    rw [other i i 0 3 x (by omega),
      other i i 1 3 x (by omega),
      other i i 2 3 x (by omega), changed]
    simp
  predicts i j le x := by
    have eq : Y j (switch (slot i 3) x) = Y j x := by
      apply h
      intro k hk
      exact if_neg (show k ≠ slot i 3 by intro e; subst k; simp [slot] at hk; omega)
    unfold miss past
    rw [eq, other j i 0 3 x (by omega), other j i 1 3 x (by omega)]

def rightScan {Y : Fin K → Word K → Bool} (h : FromRight Y) :
    Scan (I := (Fin K)ᵒᵈ) (fun _ => 1) challenge (miss Y future) where
  flip i := switch (slot i 0)
  mass _ _ := rfl
  old i j lt x := by
    change (OrderDual.ofDual i).val < (OrderDual.ofDual j).val at lt
    let i := OrderDual.ofDual i
    let j := OrderDual.ofDual j
    change i.val < j.val at lt
    change challenge j (switch (slot i 0) x) = challenge j x
    unfold challenge past future
    rw [other j i 0 0 x (by omega),
      other j i 1 0 x (by omega),
      other j i 2 0 x (by omega),
      other j i 3 0 x (by omega)]
  fresh i x := by
    unfold challenge past future
    rw [other i i 1 0 x (by omega),
      other i i 2 0 x (by omega),
      other i i 3 0 x (by omega), changed]
    simp
  predicts i j le x := by
    change (OrderDual.ofDual i).val ≤ (OrderDual.ofDual j).val at le
    let i := OrderDual.ofDual i
    let j := OrderDual.ofDual j
    change i.val ≤ j.val at le
    change miss Y future j (switch (slot i 0) x) = miss Y future j x
    have eq : Y j (switch (slot i 0) x) = Y j x := by
      apply h
      intro k hk
      exact if_neg (show k ≠ slot i 0 by intro e; subst k; simp [slot] at hk; omega)
    unfold miss future
    rw [eq, other j i 2 0 x (by omega), other j i 3 0 x (by omega)]

/-- Any further requirements may shrink the set S. The strategies may
depend on arbitrary fixed launch data independent of the word. -/
theorem opposing {L R : Fin K → Word K → Bool} (hl : FromLeft L) (hr : FromRight R)
    (S : Finset (Word K))
    (agree : ∀ x ∈ S, ∀ i, L i x = R i x)
    (valid : ∀ x ∈ S, ∀ i, L i x = past i x ∨ L i x = future i x) :
    (S.card : ℝ) ≤ ((1 + Real.sqrt 5) / 4) ^ K * 2 ^ (K+3) := by
  have h := forbidden_pair (leftScan hl) (rightScan hr) S (by
    intro x hx i
    unfold miss challenge
    rw [← agree x hx i]
    simp [← Bool.xor_assoc]) (by
    intro x hx i
    unfold miss
    rw [← agree x hx i]
    exact (ReturnHandoff.forbidden _ _ _).mp (valid x hx i))
  rw [show root 0 / 2 = (1 + Real.sqrt 5) / 4 by norm_num [root]; ring] at h
  simpa [Word, Fintype.card_fun] using h

end Distinctions.Observer.ReturnPath
