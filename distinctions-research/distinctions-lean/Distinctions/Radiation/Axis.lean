module

public import Distinctions.Radiation.Stress
public import Distinctions.Flight.Minimum

@[expose] public section

/-!
# Three settings of the equal-mass square

Units set the energy to one. The xz setting probes a nonzero trace on
the z-axis. The two xy settings span the two transverse shears there.
The general cancellation identity works pointwise in any screen basis.
-/
noncomputable section
namespace Distinctions.Radiation
open Flight

def xy (p : ℂ) : Tensor := ![fun _ => 1, ![p,-p,0,0], ![0,0,p,-p], fun _ => 0]
def turn (t : ℂ) : Tensor := ![fun _ => 1, ![t,-t,-t,t], ![t,-t,t,-t], fun _ => 0]
def xz (p : ℂ) : Tensor := ![fun _ => 1, ![p,-p,0,0], fun _ => 0, ![0,0,p,-p]]
def axis (a r : ℂ) : Four := ![a,0,0,-r]
def flat (a : ℝ) : Legs := fun _ => a
def tilt (p a r : ℝ) : Legs := rays p a 0 r

def X (p a u : ℂ) := stress u (fun _ => a) (xy p)
def Y (t a u : ℂ) := stress u (fun _ => a) (turn t)
def Z (p a r v : ℂ) := stress v ![a,a,a-p*r,a+p*r] (xz p)
def D (p t a r u v : ℂ) := pulse plus cross (X p a u) (Y t a u) (Z p a r v)

theorem physical (p t a r u v : ℂ) (j : Fin 4) :
    contract (axis a r) j (D p t a r u v) = 0 := by
  have hx : proj (axis a r) (xy p) = fun _ => a := by
    funext l; simp [proj,Fin.sum_univ_four,axis,xy]
  have hy : proj (axis a r) (turn t) = fun _ => a := by
    funext l; simp [proj,Fin.sum_univ_four,axis,turn]
  have hz : proj (axis a r) (xz p) = ![a,a,a-p*r,a+p*r] := by
    funext l; fin_cases l <;> simp [proj,Fin.sum_univ_four,axis,xz] <;> ring
  unfold D X Y Z
  apply pulse_conserved
  · rw [← hx]
    exact conserved _ _ _ (by intro i; fin_cases i <;> simp [xy])
  · rw [← hy]
    exact conserved _ _ _ (by intro i; fin_cases i <;> simp [turn])
  · rw [← hz]
    exact conserved _ _ _ (by intro i; fin_cases i <;> simp [xz])

theorem flat_screen (p t a u : ℂ) :
    plus (X p a u) = 4*u*a^3*p^2 ∧ cross (X p a u) = 0 ∧
    plus (Y t a u) = 0 ∧ cross (Y t a u) = 8*u*a^3*t^2 ∧
    trace (X p a u) = 0 ∧ trace (Y t a u) = 0 ∧
    energy (X p a u) = 0 ∧ energy (Y t a u) = 0 := by
  simp [plus,cross,trace,energy,atEntry,X,Y,xy,turn,stress,cubic]
  repeat' apply And.intro
  all_goals ring

theorem tilted_screen (p a r v : ℂ) :
    trace (Z p a r v) = -2*v*a*(p*r)^2*(1-p^2) ∧
    energy (Z p a r v) = -2*v*a*(p*r)^2 := by
  simp [trace,energy,atEntry,Z,xz,stress,cubic]
  constructor <;> ring

theorem signal (p t a r u v : ℂ) :
    energy (D p t a r u v) = -64*u^2*v*a^7*p^4*r^2*t^2 ∧
    trace (D p t a r u v) = (1-p^2) * energy (D p t a r u v) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := flat_screen p t a u
  obtain ⟨h₉,h₁₀⟩ := tilted_screen p a r v
  simp only [D,read_pulse,h₅,h₆,h₇,h₈,h₉,h₁₀,mul_zero,zero_add,minor,h₁,h₂,h₃,h₄]
  constructor <;> ring

end Distinctions.Radiation
