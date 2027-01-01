module

public import Distinctions.Observer.RallyTwinSharp

@[expose] public section

/-!
# Reversible local rules

Freeze the controller's decision. The update on the line and its inverse
must then be local. The controller itself need not be invertible.
-/
namespace Distinctions.Observer.RallyTwin

def act {A : Type} {r : Nat} (u : (Offset r → A) → A) (f : Int → A) (x : Int) : A :=
  u (fun d => f (x + d.val))

structure LocalInverse {A Q : Type} {r w : Nat} (p : Protocol A Q r w) (s : Nat) where
  back : Q → (Offset s → A) → A
  undo : ∀ q f, act (back q) (act (p.update q) f) = f
  redo : ∀ q f, act (p.update q) (act (back q) f) = f

end Distinctions.Observer.RallyTwin
