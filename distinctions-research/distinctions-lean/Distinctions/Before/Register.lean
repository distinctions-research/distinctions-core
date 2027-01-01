module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Algebra.Group.Basic

@[expose] public section

namespace Distinctions.Before
variable {X : Type} {H : Type} [AddCommGroup H]
theorem transport (p : X → H) (g s : Equiv.Perm X) (a b : H)
    (hg : ∀ x, p (g x)=p x+a) (hs : ∀ x, p (s x)=p x+b) (x : X) :
    p (g (s (g.symm x)))=p x+b := by
  rw [hg,hs,add_right_comm,← hg,Equiv.apply_symm_apply]

theorem central (p : X → H) (g s : Equiv.Perm X) (a b : H)
    (hg : ∀ x, p (g x)=p x+a) (hs : ∀ x, p (s x)=p x+b)
    (N : X → X → Prop) (hsN : ∀ x, N x (s x))
    (hgsN : ∀ x, N x (g (s (g.symm x))))
    (unique : ∀ x y z, N x y → N x z → p y=p x+b → p z=p x+b → y=z)
    (x : X) : g (s x)=s (g x) := by
  have h := unique (g x) _ _ (hgsN (g x)) (hsN (g x))
    (transport p g s a b hg hs (g x)) (hs (g x))
  rwa [Equiv.symm_apply_apply] at h
end Distinctions.Before
