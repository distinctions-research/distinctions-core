module

public import Std

@[expose] public section

namespace Distinctions.Observer.WitnessGas

/-! Local algebra, separation and verdicts for The Arrow Without Heat.
No claims about infinite measures or numerical asymptotics here. -/
namespace Echo
local instance pairForall {A B : Type} (p : A × B → Prop)
    [h : Decidable (∀ a b, p (a,b))] : Decidable (∀ x, p x) :=
  decidable_of_iff (∀ a b, p (a,b)) (by
    constructor
    · intro f x
      exact f x.1 x.2
    · intro f a b
      exact f (a,b))

abbrev K := Bool × Bool
def z : K := (false,false)
def plus (a b : K) : K := (a.1 ^^ b.1,a.2 ^^ b.2)
local infixl:65 " ⊞ " => plus
def u (a : K) : K := (a.2, a.1 ^^ a.2)
def s (d h v : K) := if v=d ∨ v=d ⊞ h then v ⊞ h else v
theorem transposition : ∀ d h v, s d h (s d h v) = v := by decide
theorem coverage : ∀ d h r, (r=d ∨ s d h r=d) ↔ (r=d ∨ r=d ⊞ h) := by decide
theorem passed_wave : ∀ d h r, (r=d ∨ s d h r=d) → s d h r=r ⊞ h := by decide
theorem private_reversal : ∀ d h r, s d h r=d ↔ r=d ⊞ h := by decide
def mark (a b : K) := (a ⊞ u (a ⊞ b),b ⊞ u (a ⊞ b))
theorem same_comparison : ∀ a b, (mark a b).1 ⊞ (mark a b).2=a ⊞ b := by decide
theorem mark_square : ∀ a b, mark (mark a b).1 (mark a b).2=(a,b) := by decide
def flip (a b p q r w : K) :=
  let d:=a ⊞ b
  let h:=u (p ⊞ q)
  (mark a b,p,q,s d h r,s d h w)
theorem local_square (a b p q r w : K) :
   let c:=flip a b p q r w
   flip c.1.1 c.1.2 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2=((a,b),p,q,r,w) := by
  simp only [flip, mark_square, same_comparison, transposition]
theorem raw_payload : ∀ p x : K, x ⊞ p ⊞ p = x := by decide

abbrev pure (p : K×K) := p.1=z ∨ p.2=z
abbrev mix (p q : K×K) := (p.1≠z ∧ q.2≠z) ∨ (p.2≠z ∧ q.1≠z)
def square (x y w : K) := x ⊞ u (y ⊞ w)
def wave (a b c : K×K) : K×K := (square a.1 b.1 c.1, square a.2 b.2 c.2)
/-- An occupied component on just one endpoint cannot disappear from
both endpoints of the opposite edge. -/
theorem opposite : ∀ a b : K, (a ≠ z ∧ b = z ∨ a = z ∧ b ≠ z) → ∀ c : K, c = z → square a b c ≠ z := by
  intro a b h c hc
  subst c
  simp only [square]
  intro eq
  have bad : a ≠ z ∧ b = z ∨ a = z ∧ b ≠ z → False := by
    have key : ∀ l r : K, square l r z = z → (l = z ↔ r = z) := by decide
    have e := key _ _ eq
    exact fun q => q.elim (fun x => x.1 (e.mpr x.2)) (fun x => x.2 (e.mp x.1))
  exact bad h

theorem mixed_edge : ∀ a b c, pure a → pure b → pure c → pure (wave a b c) →
    mix a b → mix c (wave a b c) := by
  intro a b c ha hb hc hd m
  have x : a.1 ≠ z ∧ b.1 = z ∨ a.1 = z ∧ b.1 ≠ z := by
    rcases m with h|h
    · exact .inl ⟨h.1, hb.resolve_right h.2⟩
    · exact .inr ⟨ha.resolve_right h.1,h.2⟩
  have y : a.2 ≠ z ∧ b.2 = z ∨ a.2 = z ∧ b.2 ≠ z := by
    rcases m with h|h
    · exact .inr ⟨ha.resolve_left h.1, h.2⟩
    · exact .inl ⟨h.1,hb.resolve_left h.2⟩
  rcases hc with h|h
  · have p := opposite _ _ x _ h
    exact .inr ⟨fun e => opposite _ _ y _ e (hd.resolve_left p),p⟩
  · have p := opposite _ _ y _ h
    exact .inl ⟨fun e => opposite _ _ x _ e (hd.resolve_right p),p⟩
theorem mixed_strip (a b : Nat → K×K)
    (pa : ∀ t, pure (a t)) (pb : ∀ t, pure (b t))
    (eq : ∀ t, b (t+1) = wave (a t) (b t) (a (t+1)))
    (seed : mix (a 0) (b 0)) (n : Nat) : mix (a n) (b n) := by
  induction n with
  | zero => exact seed
  | succ n ih =>
    rw [eq n]
    exact mixed_edge _ _ _ (pa n) (pb n) (pa (n+1)) ((eq n) ▸ (pb (n+1))) ih

theorem incompatible_bridge : ∀ a b : K×K, pure a → pure b → mix a b →
    a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
  intro a b ha hb h
  rcases h with h|h
  · exact ⟨fun p => h.1 (p.trans (hb.resolve_right h.2)),
      fun q => h.2 (q.symm.trans (ha.resolve_left h.1))⟩
  · exact ⟨fun p => h.2 (p.symm.trans (ha.resolve_right h.1)),
      fun q => h.1 (q.trans (hb.resolve_left h.2))⟩
theorem bridge_symm (a b : K×K) :
    (a.1 ≠ b.1 ∧ a.2 ≠ b.2) ↔ (a.2 ≠ b.2 ∧ a.1 ≠ b.1) := and_comm
end Echo

end Distinctions.Observer.WitnessGas
