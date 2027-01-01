module

public import Distinctions.Observer.WitnessTurnRoute

@[expose] public section

/-!
# Why the four corner words cancel at every doubling

Index visits by age, with age zero at the final event. Only a one-sided
history is used. Squaring the two delay filters removes the swap.
-/
namespace Distinctions.Observer.WitnessTurn.Echo
local infixl:65 " ⊞ " => add
abbrev Trace := Nat → Color

structure Twist where
  f : Color → Color
  twice : ∀ x, f (f x) = x
  linear : ∀ x y, f (x ⊞ y) = f x ⊞ f y

def flip : Twist := ⟨S,swap_twice,swap_add⟩
def plain : Twist := ⟨id,fun _ => rfl,fun _ _ => rfl⟩

def A (d : Nat) (s : Twist) (x : Trace) (t : Nat) : Color := x t ⊞ s.f (x (t+d))
def B (d : Nat) (s : Twist) (x : Trace) (t : Nat) : Color := x t ⊞ A d s x (t+d)

theorem eliminate : ∀ x y z : Color, (x ⊞ y) ⊞ (y ⊞ z) = x ⊞ z := by decide
theorem rearrange : ∀ x y z w : Color,
    (x ⊞ y) ⊞ (z ⊞ w) = (x ⊞ z) ⊞ (y ⊞ w) := by decide

theorem left_square (d : Nat) (s : Twist) (x : Trace) :
    A d s (A d s x) = A (d+d) plain x := by
  funext t
  simp only [A,s.linear,s.twice,eliminate,Nat.add_assoc]
  rfl

theorem commute (d : Nat) (s : Twist) (x : Trace) :
    A d s (B d s x) = B d s (A d s x) := by
  funext t
  simp only [B,A,s.linear]
  exact rearrange _ _ _ _

theorem right_square (d : Nat) (s : Twist) (x : Trace) :
    B d s (B d s x) = B (d+d) plain x := by
  funext t
  change B d s x t ⊞ A d s (B d s x) (t+d) = _
  rw [commute]
  change (x t ⊞ A d s x (t+d)) ⊞
    (A d s x (t+d) ⊞ A d s (A d s x) (t+d+d)) = _
  rw [eliminate,left_square,Nat.add_assoc]
  rfl

/-- The smaller of the two available histories is on the left. -/
def Link (x : Nat → Trace) (width d : Nat) (s : Twist) : Prop :=
  ∀ k, k+d ≤ width → ∀ t, t+d ≤ 2*width+k →
    A d s (x k) t = B d s (x (k+d)) t

theorem double {x : Nat → Trace} {width d : Nat} {s : Twist} (h : Link x width d s) :
    Link x width (d+d) plain := by
  intro k hk t ht
  rw [← left_square d s, ← right_square d s, ← Nat.add_assoc k d d]
  have left : A d s (A d s (x k)) t = A d s (B d s (x (k+d))) t := by
    unfold A
    exact congrArg₂ add (h k (by omega) t (by omega))
      (congrArg s.f (h k (by omega) (t+d) (by omega)))
  rw [left,commute]
  exact congrArg₂ add (h (k+d) (by omega) t (by omega))
    (congrArg₂ add (h (k+d) (by omega) (t+d) (by omega))
      (congrArg s.f (h (k+d) (by omega) (t+d+d) (by omega))))

theorem scales {x : Nat → Trace} {width : Nat} (h : Link x width 1 flip) (n : Nat) :
    Link x width (2^(n+1)) plain := by
  induction n with
  | zero => exact double h
  | succ n ih => rw [Nat.pow_succ,Nat.mul_two]; exact double ih

def visible (p : Route.Patch) (k t : Nat) : Color := (p k t).1

variable {p : Route.Patch} {u : Nat → Nat → Color} {d : Nat}

theorem neighbor (wire : Route.Wired p u d) : Link (visible p) d 1 flip := by
  intro k hk t ht
  have l := (Four.visit (u k t) (p k (t+1)).1 (p k (t+1)).2).1
  change (Four.step (u k t) (p k (t+1))).2 =
    S (Four.step (u k t) (p k (t+1))).1 ⊞ (p k (t+1)).1 at l
  rw [wire.next k (by omega) t ht] at l
  have r := (Four.recurrence _ _ _ _ _ (wire.next (k+1) hk (t+1) (by omega))
    (wire.next (k+1) hk t (by omega))).2
  rw [wire.link k hk t ht] at r
  have e := congrArg S (l.symm.trans r)
  simp only [swap_add,swap_twice] at e
  have assoc : ∀ a b c : Color, a ⊞ b ⊞ c = a ⊞ (b ⊞ c) := by decide
  rw [assoc] at e
  exact e

/-- Every wired patch at a doubling scale obeys the identity. It makes
no assumption on the launch distribution or the intervening turns. -/
theorem doubling_echo (wire : Route.Wired p u d) (n : Nat) (eq : d = 2^(n+1)) :
    (p 0 0).1 ⊞ (p 0 (2*d)).1 = (p d 0).1 ⊞ (p d (2*d+d)).1 := by
  have h : Link (visible p) d d plain := by
    have e := scales (neighbor wire) n
    rwa [← eq] at e
  have e := congrArg₂ add (h 0 (by omega) 0 (by omega)) (h 0 (by omega) d (by omega))
  have cancel : ∀ a b c f : Color, (a ⊞ (b ⊞ c)) ⊞ (b ⊞ (c ⊞ f)) = a ⊞ f := by decide
  simp only [A,B,plain,id,Nat.zero_add,eliminate,cancel] at e
  rw [Nat.two_mul]
  exact e

theorem zero_word (wire : Route.Wired p u d) (n : Nat) (eq : d = 2^(n+1)) :
    Route.word p d = 0 := by
  exact (show ∀ a b c z : Color, c ⊞ b = z ⊞ a →
    (a ⊞ b) ⊞ (c ⊞ z) = 0 by decide) _ _ _ _ (doubling_echo wire n eq)

end Distinctions.Observer.WitnessTurn.Echo
