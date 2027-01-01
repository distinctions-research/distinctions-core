module

public import Distinctions.Observer.BorrowPermutation

@[expose] public section

/-!
# Two packets and a neutral helper

For each helper label, the exchange fixes the diagonal pairs.
Every other label belongs to a two-element orbit. The odd dimension
is exactly half the number of nonfixed labels. Thus there is a gap
between the space needed merely to write and the space needed to
restore the original assignment after either flight.
-/

noncomputable section
namespace Distinctions.Observer.Borrow

open Module

section Count

variable {ι : Type*} {p : ι → ι} {pick : ι → Prop}

def label (p : ι → ι) (pick : ι → Prop) :
    {i // p i = i} ⊕ (Bool × {i // pick i}) → ι
  | .inl i => i.val
  | .inr (false,i) => i.val
  | .inr (true,i) => p i.val

theorem Representatives.bijective (h : Representatives p pick) (hp : Function.Involutive p) :
    Function.Bijective (label p pick) := by
  have ne (i : {i // p i = i}) (j : {i // pick i}) : i.val ≠ j.val := by
    intro he
    have eq : p j.val = j.val := by rw [← he,i.property]
    exact h.separate _ j.property (eq.symm ▸ j.property)
  have other (i : {i // p i = i}) (j : {i // pick i}) : i.val ≠ p j.val := by
    intro he
    exact ne i j (by rw [← i.property,he,hp _])
  have two (i j : {i // pick i}) : i.val ≠ p j.val :=
    fun he => h.separate _ j.property (he ▸ i.property)
  constructor
  · rintro (i|⟨_|_,i⟩) (j|⟨_|_,j⟩) he <;> simp only [label] at he
    · exact congrArg _ (Subtype.ext he)
    · exact False.elim (ne _ _ he)
    · exact False.elim (other _ _ he)
    · exact False.elim (ne _ _ he.symm)
    · rw [show i = j from Subtype.ext he]
    · exact False.elim (two _ _ he)
    · exact False.elim (other _ _ he.symm)
    · exact False.elim (two _ _ he.symm)
    · rw [show i = j from Subtype.ext (hp.injective he)]
  · intro i
    rcases h.cover i with a|b|c
    · exact ⟨.inr (false,⟨i,a⟩),rfl⟩
    · exact ⟨.inr (true,⟨p i,b⟩),hp i⟩
    · exact ⟨.inl ⟨i,c⟩,rfl⟩

theorem Representatives.count [Fintype ι] [Fintype {i // pick i}] [Fintype {i // p i = i}]
    (h : Representatives p pick) (hp : Function.Involutive p) :
    Fintype.card {i // p i = i} + 2 * Fintype.card {i // pick i} = Fintype.card ι := by
  have hc := Fintype.card_congr (Equiv.ofBijective _ (h.bijective hp))
  rwa [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool] at hc

end Count

abbrev Packet (h m : ℕ) := Fin h × Fin m × Fin m

variable {h m : ℕ}

def turn (i : Packet h m) : Packet h m := (i.1,i.2.2,i.2.1)
def increasing (i : Packet h m) := i.2.1 < i.2.2

instance : DecidablePred (increasing (h := h) (m := m)) :=
  fun i => inferInstanceAs (Decidable (i.2.1 < i.2.2))

theorem undo : Function.Involutive (turn (h := h) (m := m)) := fun _ => rfl

theorem ordered : Representatives (turn (h := h) (m := m)) increasing := by
  constructor
  · exact fun _ h => lt_asymm h
  · rintro ⟨x,i,j⟩
    rcases lt_trichotomy i j with h|rfl|h
    · exact Or.inl h
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl h)

def diagonal (h m : ℕ) : {i : Packet h m // turn i = i} ≃ Fin h × Fin m where
  toFun i := (i.val.1,i.val.2.1)
  invFun j := ⟨(j.1,j.2,j.2),rfl⟩
  left_inv := by
    rintro ⟨⟨k,i,j⟩,he⟩
    have : j = i := congrArg (fun a => a.2.1) he
    subst j
    rfl
  right_inv := fun _ => rfl

def capacity (h m : ℕ) := h * (m * (m-1) / 2)

theorem count (h m : ℕ) :
    Fintype.card {i : Packet h m // increasing i} = capacity h m := by
  have total := (ordered (h := h) (m := m)).count undo
  rw [Fintype.card_congr (diagonal h m)] at total
  have one := (ordered (h := 1) (m := m)).count undo
  rw [Fintype.card_congr (diagonal 1 m)] at one
  simp only [Packet,Fintype.card_prod,Fintype.card_fin,one_mul] at total one
  have aux : m * (m-1) + m = m*m := by
    cases m
    · rfl
    · rw [Nat.succ_sub_one,← Nat.mul_succ]
  let n := Fintype.card {i : Packet 1 m // increasing i}
  have hn : m*m = m + 2*n := one.symm
  have eq : m * (m-1) = 2 * n := Nat.add_right_cancel (aux.trans (hn.trans (Nat.add_comm _ _)))
  unfold capacity
  rw [eq,Nat.mul_div_cancel_left _ (by decide)]
  rw [hn,mul_add] at total
  have hc := Nat.add_left_cancel total
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [hc,mul_left_comm]

theorem packet_criterion {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (A : S ≃ₗᵢ[ℂ] S)
    (B : S →ₗᵢ[ℂ] EuclideanSpace ℂ (Packet h m)) (ha : Function.Involutive A) :
    Service (move turn undo) A B ↔ finrank ℂ S ≤ capacity h m := by
  rw [permutation_criterion A B undo ha ordered,count]

end Distinctions.Observer.Borrow
