module

public import Std

@[expose] public section

namespace Distinctions.Observer.WitnessGas

namespace Junction
structure MapPair (α : Type) where
  f : α → α
  g : α → α
  fg : ∀ x, f (g x) = x
  gf : ∀ x, g (f x) = x
variable {α : Type}
def port (R L : MapPair α) (turn : α → α) (a : α) :=
  L.g (turn (R.f a))

theorem reciprocal (R L : MapPair α) (turn : α → α)
    (invol : ∀ a, turn (turn a) = a) (a : α) :
    port L R turn (port R L turn a) = a := by
  unfold port
  rw [L.fg, invol, R.gf]

theorem all_ports (R L : MapPair α) (turn : α → α → α)
    (latin : ∀ x y, ∃ r, turn r x = y)
    (a b : α) : ∃ r, port R L (turn r) a = b := by
  obtain ⟨r,h⟩ := latin (R.f a) (L.f b)
  exact ⟨r, by unfold port; rw [h,L.gf]⟩

theorem badge (west east k : Bool) :
  (west ^^ (if k then east else west)) = ((west ^^ east) && k) := by
  cases west <;> cases east <;> cases k <;> decide

theorem loan (x a b : Bool) : ((x ^^ a) ^^ b) = x ↔ a = b := by
  cases x <;> cases a <;> cases b <;> decide

theorem earlier (s t x y : Int) (time : s < t)
    (lo : -(t-s) ≤ y-x) (hi : y-x ≤ t-s) :
    2*s-x < 2*t-y ∧ 2*s+x < 2*t+y := by omega

theorem split (p f y : Bool) : (y=p ∨ y=f) ↔
    ¬((y ^^ p) = true ∧ (y ^^ f) = true) := by
  cases p <;> cases f <;> cases y <;> decide
end Junction

namespace Feedback

def badgeOut (a b k : Bool) := if k then (b,a) else (a,b)
def visible (a b k : Bool) := (badgeOut a b k, (a ^^ b) && k)
theorem compare (a b k : Bool) :
    visible a b (k ^^ (a ^^ b)) = visible a b (!k) := by
  cases a <;> cases b <;> cases k <;> rfl
theorem recover (a b k : Bool) : (k ^^ (a ^^ b)) ^^ k = (a ^^ b) := by
  cases a <;> cases b <;> cases k <;> rfl

variable {A B W : Type} (target : A → B → W)

theorem agree_constant (f : A → W) (g : B → W)
    (agrees : ∀ i j, f i = g j) (j : B) : ∀ i i', f i = f i' := fun i l => (agrees i j).trans (agrees l j).symm

theorem successful_matching_left (f : A → W) (g : B → W)
    (inj : ∀ i, ∀ {j k}, target i j = target i k → j = k) (i : A) (j k : B)
    (u : f i = target i j ∧ g j = target i j)
    (v : f i = target i k ∧ g k = target i k) : j = k :=
  inj i (u.1.symm.trans v.1)

theorem successful_matching_right (f : A → W) (g : B → W)
    (inj : ∀ j, ∀ {i k}, target i j = target k j → i = k) (i k : A) (j : B)
    (u : f i = target i j ∧ g j = target i j)
    (v : f k = target k j ∧ g j = target k j) : i = k :=
  inj j (u.2.symm.trans v.2)
end Feedback

namespace ReturnWord

def word {n : Nat} (u v : Fin n → Bool) : Fin n → Bool :=
  fun i => u i ^^ v i

theorem both_recover {n : Nat} (u v : Fin n → Bool) :
    word (word u v) u = v ∧ word (word u v) v = u := by
  constructor <;> funext i <;> simp only [word] <;>
    cases u i <;> cases v i <;> rfl
end ReturnWord

end Distinctions.Observer.WitnessGas
