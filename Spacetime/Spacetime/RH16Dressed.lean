module

public import Std

@[expose] public section

/-! Weak static field, arbitrary normalized sample maps and linear load functional.
C is the affine background a + b s. All formulas retain the field energy. -/
namespace ReturnHome.Dressed
open Lean.Grind
set_option maxHeartbeats 1000000

structure Model (A I K : Type) [Add A] [CommRing K] where
  B : A → A → K
  sym : ∀ x y, B x y = B y x
  expand : ∀ x y, B (x+y) (x+y) = B x x + 2*B x y + B y y
  h : A → I → K
  add : ∀ x y i, h (x+y) i = h x i + h y i
  load : (I → K) → K
  plus : ∀ u v, load (fun i => u i + v i) = load u + load v
  scale : ∀ (c : K) u, load (fun i => c*u i) = c*load u

section Weak
variable {A I K : Type} [Add A] [CommRing K] (m : Model A I K)
variable (b C D : K) (x y : A)

def amp (i : I) := C + b*m.h x i
def twice := m.B x x + 2*m.load (fun i => (amp m b C x i)^2)
def charge := 2*b*m.load (amp m b C x)
def residual := m.B x y + 2*b*m.load (fun i => amp m b C x i*m.h y i)
def weak : Prop := ∀ t, residual m b C x t = 0

theorem identity :
    b*twice m b C x - C*charge m b C x = b*residual m b C x x := by
  have r : (fun i => (amp m b C x i)^2) =
      fun i => C*amp m b C x i + b*(amp m b C x i*m.h x i) := by
    funext i
    unfold amp
    grind
  unfold twice charge residual
  rw [r, m.plus, m.scale, m.scale]
  grind

theorem on_shell (hx : weak m b C x) :
    C*charge m b C x = b*twice m b C x := by
  have e := identity m b C x
  rw [hx x] at e
  grind

theorem pair :
    D*charge m b C x + b*residual m b C x y =
      b*m.B x y + 2*b*m.load (fun i => amp m b C x i*amp m b D y i) := by
  have r : (fun i => amp m b C x i * amp m b D y i) =
      fun i => D*amp m b C x i + b*(amp m b C x i*m.h y i) := by
    funext i
    unfold amp
    grind
  unfold charge residual
  rw [r, m.plus, m.scale, m.scale]
  grind

theorem reciprocity (hx : weak m b C x) (hy : weak m b D y) :
    D*charge m b C x = C*charge m b D y := by
  have r : (fun i => amp m b C x i * amp m b D y i) =
      fun i => amp m b D y i * amp m b C x i := by funext i; grind
  have s := pair m b C D x y
  have t := pair m b D C y x
  rw [hx y, m.sym x y, r] at s
  rw [hy x] at t
  grind

theorem perturb :
    twice m b C (x+y) = twice m b C x + 2*residual m b C x y +
      m.B y y + 2*m.load (fun i => (b*m.h y i)^2) := by
  have r : (fun i => (amp m b C (x+y) i)^2) =
      fun i => ((amp m b C x i)^2 + (2*b)*(amp m b C x i*m.h y i)) +
        (b*m.h y i)^2 := by
    funext i
    unfold amp
    rw [m.add]
    grind
  unfold twice residual
  rw [m.expand, r, m.plus, m.plus, m.scale]
  grind

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem minimal (hx : weak m b C x) (psd : ∀ t, 0 ≤ m.B t t)
    (pos : ∀ f : I → K, 0 ≤ m.load (fun i => (f i)^2)) :
    twice m b C x ≤ twice m b C (x+y) := by
  rw [perturb, hx y]
  have := psd y
  have := pos (fun i => b*m.h y i)
  grind
end Weak

section Compare
variable {A I A' J K : Type} [Add A] [Add A'] [Field K]
variable (m : Model A I K) (n : Model A' J K) (b C : K) (x : A) (y : A')

theorem equal_budget (hx : weak m b C x) (hy : weak n b C y) (nz : C ≠ 0)
    (h : twice m b C x = twice n b C y) :
    charge m b C x = charge n b C y := by
  have a := on_shell m b C x hx
  have d := on_shell n b C y hy
  grind

theorem vacuum_gap (hx : weak m b C x) (hy : weak n b C y) (z w : K)
    (h : twice m b C x + z = twice n b C y + w) :
    C*(charge m b C x - charge n b C y) = b*(w-z) := by
  have a := on_shell m b C x hx
  have d := on_shell n b C y hy
  grind
end Compare

#print axioms identity
#print axioms on_shell
#print axioms pair
#print axioms reciprocity
#print axioms perturb
#print axioms minimal
#print axioms equal_budget
#print axioms vacuum_gap
end ReturnHome.Dressed
