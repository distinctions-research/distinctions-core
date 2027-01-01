module

public import Std

@[expose] public section

/- Finite classical shadow of the independent-input proof, plus counting lemmas.
   No formalization of Hilbert space, entropy or the line limit. -/
namespace Evidence
def flip (x y : Bool) : Bool := xor x y

theorem parity_iff_same_change (x y z w : Bool) :
    flip x y = flip z w ↔ flip x z = flip y w := by
  cases x <;> cases y <;> cases z <;> cases w <;> decide

-- Suppose an environmental branch has local forward responses.
-- Independent possible answers rule out input-dependent choices of common flip.
theorem common_change {B : Type} (l r : B → Bool → Bool)
    (parity : ∀ b x y, flip (l b x) (r b y) = flip x y) :
    ∃ e : B → Bool, ∀ b x y,
     flip x (l b x) = e b ∧ flip y (r b y) = e b := by
  refine ⟨fun b => flip false (r b false), ?_⟩
  intro b x y
  have h := (parity_iff_same_change x false (l b x) (r b false)).mp (parity b x false).symm
  have k := (parity_iff_same_change x y (l b x) (r b y)).mp (parity b x y).symm
  exact ⟨h,k.symm.trans h⟩

theorem recovery (x e : Bool) : flip (flip x e) e = x := by
  cases x <;> cases e <;> decide

theorem possible_ambiguity :
    ∃ l r : Bool → Bool, (∀ x, flip (l x) (r x) = flip x x) ∧
    ¬ ∃ e : Bool, ∀ x, flip x (l x) = e := by
  refine ⟨fun _ => false, fun _ => false, ?_, ?_⟩
  · intro x
    cases x <;> decide
  · rintro ⟨e,h⟩
    have h' := (h true).trans (h false).symm
    contradiction

theorem both_advance (a b : Nat) :
    min (a+1) (b+1) = min a b + 1 := by omega

theorem exactly_one_can_advance (a b : Nat) :
    min (a+1) b + min a (b+1) =
        2*min a b + (if a = b then 0 else 1) := by
  split <;> omega

theorem sandwich (a b k : Nat) (lo : min a b ≤ k) (hi : k ≤ max a b) :
    a+b ≤ 2*k + (a-b)+(b-a) ∧ 2*k ≤ a+b+(a-b)+(b-a) := by omega

end Evidence
