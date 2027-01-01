module

public import Distinctions.Radiation.Shell

@[expose] public section

/-!
# A single Fourier-space pulse on all shells

Use u = k × e₁ and v = k × u. The two screen readouts are
|k|² uJu - vJv and uJv + vJu. Multiplying the second by i/2
changes the resulting pulse only by that fixed nonzero factor.
-/
noncomputable section
namespace Distinctions.Radiation
open Flight

abbrev Space := Fin 3 → ℝ

def lenSq (k : Space) := k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2
def frequency (m : ℝ) (k : Space) : Four :=
  ![Real.sqrt (m^2+lenSq k),-(k 0:ℂ),-(k 1:ℂ),-(k 2:ℂ)]
def first (k : Space) : Four := ![0,0,k 2,-(k 1:ℂ)]
def second (k : Space) : Four :=
  ![0,-((k 1:ℂ)^2+(k 2:ℂ)^2),(k 0:ℂ)*k 1,(k 0:ℂ)*k 2]

def pair (u v : Four) : Readout :=
  ∑ i, ∑ j, (u i * v j) • atEntry i j

def A (k : Space) : Readout :=
  (lenSq k:ℂ) • pair (first k) (first k) - pair (second k) (second k)

def B (k : Space) : Readout :=
  pair (first k) (second k) + pair (second k) (first k)

def legStress (b m : ℝ) (k : Space) (P : Tensor) : Tensor :=
  let d := proj (frequency m k) P
  stress (transfer (fun l => (d l).re) b) d P

def experiment (p b m : ℝ) (k : Space) : Tensor :=
  pulse (A k) (B k) (legStress b m k (xy p))
    (legStress b m k (turn (diag p))) (legStress b m k (xz p))

theorem experiment_dark (p b m : ℝ) (k : Space) :
    A k (experiment p b m k) = 0 ∧ B k (experiment p b m k) = 0 ∧
    ∀ j, contract (frequency m k) j (experiment p b m k) = 0 := by
  refine ⟨(dark _ _ _ _ _).1,(dark _ _ _ _ _).2,fun j => ?_⟩
  unfold experiment
  apply pulse_conserved
  · exact conserved _ _ _ (by intro i; fin_cases i <;> simp [xy])
  · exact conserved _ _ _ (by intro i; fin_cases i <;> simp [turn])
  · exact conserved _ _ _ (by intro i; fin_cases i <;> simp [xz])

def north (r : ℝ) : Space := ![0,0,r]

theorem screen_axis (r : ℝ) :
    A (north r) = (-(r:ℂ)^4) • plus ∧ B (north r) = (-(r:ℂ)^3) • cross := by
  constructor <;> apply LinearMap.ext <;> intro J <;>
    simp [A,B,pair,Fin.sum_univ_four,atEntry,first,second,north,lenSq,plus,cross] <;> ring

theorem scale_pulse (a b : ℂ) (U V : Readout) (J K L : Tensor) :
    pulse (a • U) (b • V) J K L = (a*b) • pulse U V J K L := by
  have hm (x y : Tensor) : minor (a • U) (b • V) x y = a*b*minor U V x y := by
    simp [minor]; ring
  simp only [pulse,hm,smul_add,mul_smul]

theorem north_eq (p b m r : ℝ) :
    experiment p b m (north r) = (r:ℂ)^7 • trial p b m r := by
  have hk : frequency m (north r) = axis (omega m r) r := by
    simp [frequency,axis,north,lenSq,omega]
  have hx : proj (axis (omega m r) r) (xy p) = fun _ => (omega m r:ℂ) := by
    funext l; simp [proj,Fin.sum_univ_four,axis,xy]
  have hy : proj (axis (omega m r) r) (turn (diag p)) = fun _ => (omega m r:ℂ) := by
    funext l; simp [proj,Fin.sum_univ_four,axis,turn]
  have hz : proj (axis (omega m r) r) (xz p) = fun l => (tilt p (omega m r) r l:ℂ) := by
    funext l; fin_cases l <;> simp [proj,Fin.sum_univ_four,axis,xz,tilt,rays] <;> ring
  have ht : (fun l => (tilt p (omega m r) r l:ℂ)) =
      ![(omega m r:ℂ),omega m r,omega m r-(p:ℂ)*r,omega m r+(p:ℂ)*r] := by
    funext l; fin_cases l <;> simp [tilt,rays]
  rw [experiment,(screen_axis r).1,(screen_axis r).2,scale_pulse,
    show -(r:ℂ)^4 * -(r:ℂ)^3 = (r:ℂ)^7 by ring]
  simp only [legStress,hk,hx,hy,hz,Complex.ofReal_re]
  unfold trial D X Y Z flat
  rw [← ht]

end Distinctions.Radiation
