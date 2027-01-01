module

public import Distinctions.Observer.EncounterAngularArm

@[expose] public section

/-!
# The two visits and a changing partner

A visit multiplies the singlet part by z. On the operating space one
visit before and one after the conversion supply exactly one factor
of z. The identity holds on vectors, not just on outcome frequencies.
Every reference coefficient can be carried through the same map.
-/

noncomputable section
namespace Distinctions.Observer.EncounterAngular

open Matrix Module

def pack : Live →ₗ[ℂ] Arm where
  toFun s := (s.1,s.2.1,s.2.2.1,s.2.2.2 • scalar)
  map_add' x y := by simp [add_smul]
  map_smul' k x := by simp [smul_smul]

def take (s : Arm) : Live := (s.1,s.2.1,s.2.2.1,read s.2.2.2)

theorem take_pack (s : Live) : take (pack s) = s := by
  obtain ⟨a,b,c,d⟩ := s
  simp [take,pack,read_smul,read_scalar]

def support := LinearMap.range pack

theorem dimensions : finrank ℂ Arm = 16 ∧ finrank ℂ support = 8 := by
  have hi : Function.Injective pack := Function.LeftInverse.injective (g := take) take_pack
  unfold support
  rw [LinearMap.finrank_range_of_inj hi]
  norm_num [Arm,Live,Box,Axis,Vec,Module.finrank_prod,Module.finrank_matrix,finrank_pi]

def launch (a : ℂ) (b : Vec) : Arm := (a,b,0,0)

theorem initial (a : ℂ) (b : Vec) : launch a b ∈ support :=
  ⟨(a,b,0,0),by simp [pack,launch]⟩

theorem inside (a d : ℂ) (b c : Vec) :
    move (pack (a,b,c,d)) = pack (d,c,b,a) := by
  change move (a,b,c,d • scalar) = (d,c,b,a • scalar)
  rw [action,read_smul,read_scalar,mul_one,← add_smul]
  simp

theorem remains {s : Arm} (h : s ∈ support) : move s ∈ support := by
  obtain ⟨⟨a,b,c,d⟩,rfl⟩ := h
  exact ⟨(d,c,b,a),(inside _ _ _ _).symm⟩

def visit (z : ℂ) (s : Arm) : Arm := (z*s.1,s.2.1,z • s.2.2.1,s.2.2.2)

def project (s : Arm) : Arm := pack (take s)

theorem fixes {s : Arm} (h : s ∈ support) : project s = s := by
  obtain ⟨x,rfl⟩ := h
  rw [project,take_pack]

/-- Relative to the conversion alone, one visit on each side
multiplies the operating space by z and fixes its complement. -/
theorem relative (z : ℂ) (s : Arm) :
    move (visit z (move (visit z s))) = s + (z-1) • project s := by
  obtain ⟨a,b,c,x⟩ := s
  have h : read (x + (z*a-read x) • scalar) = z*a := by
    rw [read_add,read_smul,read_scalar]; ring
  simp only [visit,action,h,project,pack,LinearMap.coe_mk,AddHom.coe_mk,take,Prod.mk_add_mk,
    Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]
  simp [sub_smul,smul_smul,mul_sub,sub_mul,add_assoc,← add_smul]

theorem two_visits (z : ℂ) {s : Arm} (h : s ∈ support) :
    visit z (move (visit z s)) = z • move s := by
  have hv := relative z s
  rw [fixes h,sub_smul,one_smul,add_sub_cancel] at hv
  have e := congrArg move hv
  rwa [exchange_twice,map_smul] at e

end Distinctions.Observer.EncounterAngular
