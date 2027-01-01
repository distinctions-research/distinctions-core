module

public import Distinctions.Observer.ReturnRoomMailbox
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Linear joint record capacity in a square of meetings

A schedule here is a fixed list of rotation choices along each diagonal.
No equality of the choices is required. The launch space supplies one
independent pair of returned words per diagonal. Factoring that space
into visible and hidden coordinates proves equal multiplicities and
counts the distinct joint histories.
-/

namespace Distinctions.Observer.ReturnRoom.Mask
local infixl:65 " ⊕₄ " => xor

def history : List Bool → Pair → List Word
  | [], _ => []
  | s :: ss, u => read (shear s u) :: history ss (shear s u)

theorem two_determine (s t : Bool) (ss : List Bool) : Function.Injective (history (s::t::ss)) := by
  intro u v eq
  simp only [history, List.cons.injEq] at eq
  apply (twice s).injective
  apply (consecutive t).injective
  exact Prod.ext eq.1 eq.2.1

/-- One word per encounter, capped at two. -/
def Key : ℕ → Type
  | 0 => Unit
  | 1 => Word
  | _ + 2 => Pair

def Hidden : ℕ → Type
  | 0 => Pair
  | 1 => Word
  | _ + 2 => Unit

instance finiteKey (n : ℕ) : Fintype (Key n) := by
  match n with
  | 0 | 1 | _ + 2 => unfold Key; infer_instance

theorem key_size (n : ℕ) : Fintype.card (Key n) = 2^(2 * min 2 n) := by
  match n with
  | 0 => simp [finiteKey, Key]
  | 1 => simp [finiteKey, Key, Word, Fintype.card_prod]
  | n+2 => simp [finiteKey, Key, Pair, Word, Fintype.card_prod, min_eq_left (show 2 ≤ n+2 by omega)]

def oneWord (s : Bool) : Equiv.Perm Pair where
  toFun u := (read (shear s u), u.2)
  invFun v := shear s (v.1 ⊕₄ v.2, v.2)
  left_inv u := by
    change shear s (read (shear s u) ⊕₄ (shear s u).2, (shear s u).2) = u
    rw [read, cancel_right, Prod.mk.eta, twice s _]
  right_inv v := by simp [twice s _, read, shear]

def split : (ss : List Bool) → Pair ≃ Key ss.length × Hidden ss.length
  | [] => ⟨fun u => ((),u), Prod.snd, fun _ => rfl, fun _ => rfl⟩
  | [s] => oneWord s
  | _ :: _ :: _ => ⟨fun u => (u,()), Prod.fst, fun _ => rfl, fun _ => rfl⟩

theorem same_key (ss : List Bool) (u v : Pair) :
    history ss u = history ss v ↔ (split ss u).1 = (split ss v).1 := by
  match ss with
  | [] => exact iff_of_true rfl rfl
  | [s] =>
    change _ ↔ read (shear s u) = read (shear s v)
    simp [history]
  | s :: t :: ss => exact (two_determine s t ss).eq_iff

variable {ι : Type*} (choices : ι → List Bool)

abbrev Keys := ∀ i, Key (choices i).length
abbrev Rest := ∀ i, Hidden (choices i).length

/-- The hidden factor is the same for every visible history. -/
def partition : (ι → Pair) ≃ Keys choices × Rest choices where
  toFun x := (fun i => (split (choices i) (x i)).1, fun i => (split (choices i) (x i)).2)
  invFun z i := (split (choices i)).symm (z.1 i, z.2 i)
  left_inv _ := by funext; simp
  right_inv _ := by apply Prod.ext <;> funext <;> simp

theorem joint (u v : ι → Pair) :
    (∀ i, history (choices i) (u i) = history (choices i) (v i)) ↔
      (partition choices u).1 = (partition choices v).1 := by
  simp only [same_key, partition, Equiv.coe_fn_mk, funext_iff]

theorem histories [Fintype ι] [DecidableEq ι] :
    Fintype.card (Keys choices) = 2^(∑ i, 2 * min 2 (choices i).length) := by
  unfold Keys
  rw [Fintype.card_pi]
  simp_rw [key_size]
  rw [Finset.prod_pow_eq_pow_sum]

/-- The square has one diagonal of length m and two each of lengths
1 through m−1. The first and last are the only one-word diagonals. -/
theorem square (m : ℕ) (hm : 2 ≤ m) :
    2 * min 2 m + 2 * (∑ i ∈ Finset.range (m-1), 2 * min 2 (i+1)) = 8*m - 8 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    rw [Nat.add_sub_cancel, show Finset.range m = Finset.range (m-1+1) by
      rw [Nat.sub_add_cancel (by omega)], Finset.sum_range_succ]
    omega

end Distinctions.Observer.ReturnRoom.Mask

