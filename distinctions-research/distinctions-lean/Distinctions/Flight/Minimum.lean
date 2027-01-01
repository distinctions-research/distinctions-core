module

public import Distinctions.Flight.Windows
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-!
# Sharp size count for an equal-energy square

Take v = momentum / energy in (0,1). Time, spatial wave numbers and the
common energy scale absorb the factor 2π. The blind frequencies constructed
below can be required to exceed any fixed threshold.
-/
noncomputable section
namespace Distinctions.Flight

def rays (v a x y : ℝ) : Legs := ![a-v*x,a+v*x,a-v*y,a+v*y]
def FutureNull (a x y z : ℝ) : Prop := 0 < a ∧ a^2 = x^2+y^2+z^2

theorem rays_closed (v a x y : ℝ) : Closed (rays v a x y) := by
  simp [Closed,rays]

theorem four_on_square (v a x y : ℝ) :
    ∃ j, transfer (rays v a x y) (size base j) ≠ 0 :=
  transfer_nonzero _ (rays_closed v a x y)

private theorem lattice {b T L : ℝ} (hb : 0 < b) (hT : 0 < T) (hL : 1/b ≤ L) :
    ∃ u : ℝ, T < u ∧ u ≤ T+L ∧ ray b u = 0 := by
  let n := ⌊T*b⌋₊
  let u := ((n:ℝ)+1)/b
  have hlo : T < u := (lt_div_iff₀ hb).mpr (Nat.lt_floor_add_one _)
  have hh : u ≤ T + 1/b := by
    rw [show T + 1/b = (T*b+1)/b by field_simp]
    exact div_le_div_of_nonneg_right (add_le_add_right (Nat.floor_le (show 0 ≤ T*b by positivity)) (1:ℝ)) hb.le
  refine ⟨u,hlo,hh.trans (by linarith),?_⟩
  have h : factor (b*u) = 0 := by
    apply (factor_zero _).mpr
    refine ⟨(n:ℤ)+1,?_⟩
    push_cast
    unfold u
    field_simp
  simp [ray,(hT.trans hlo).ne',h]

private theorem fit {v T L r s t : ℝ} (hv : 0 < v) (hl : 0 < L) (hT : 3*L ≤ v*T)
    (hr : T < r) (hr' : r ≤ T+L) (hs : T < s) (hs' : s ≤ T+L)
    (ht : T < t) (ht' : t ≤ T+L) :
    ∃ a x y z, T < a ∧ FutureNull a x y z ∧
      rays v a x y 0 = r ∧ rays v a x y 1 = s ∧ rays v a x y 2 = t := by
  let a := (r+s)/2
  let x := (s-r)/(2*v)
  let y := (a-t)/v
  have hx : v*x = (s-r)/2 := by unfold x; field_simp; ring
  have hy : v*y = a-t := by unfold y; field_simp
  have ha : T < a := by unfold a; linarith
  have ha' : a ≤ T+L := by unfold a; linarith
  have hv' : 3*L < v*a := hT.trans_lt (mul_lt_mul_of_pos_left ha hv)
  have hp : 0 < a := pos_of_mul_pos_right (by linarith : 0 < v*a) hv.le
  have sx : (v*x)^2 ≤ L^2 := sq_le_sq' (by linarith) (by linarith)
  have sy : (v*y)^2 ≤ L^2 := sq_le_sq' (by linarith) (by linarith)
  have sa : (3*L)^2 ≤ (v*a)^2 := sq_le_sq' (by linarith) hv'.le
  have hz : 0 ≤ a^2-x^2-y^2 := by
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < v^2)
    nlinarith [sq_nonneg L]
  refine ⟨a,x,y,Real.sqrt (a^2-x^2-y^2),ha,⟨hp,?_⟩,?_,?_,?_⟩
  · rw [Real.sq_sqrt hz]; ring
  all_goals simp [rays,hx,hy,a] <;> ring

/-- Three arbitrary positive sizes have a common loss even on the future
null cone, at unbounded frequencies. Repeating sizes covers smaller lists. -/
theorem three_fail {v b c d : ℝ} (hv : 0 < v) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (R : ℝ) :
    ∃ a x y z, R < a ∧ FutureNull a x y z ∧
      transfer (rays v a x y) b = 0 ∧ transfer (rays v a x y) c = 0 ∧
      transfer (rays v a x y) d = 0 := by
  let L := 1/b+1/c+1/d
  have hl : 0 < L := by unfold L; positivity
  let T := max R (3*L/v)
  have ht : 0 < T := lt_of_lt_of_le (by positivity) (le_max_right R (3*L/v))
  have ht' : 3*L ≤ v*T := by
    rw [mul_comm v]; exact (div_le_iff₀ hv).mp (le_max_right _ _)
  have pb := one_div_pos.mpr hb
  have pc := one_div_pos.mpr hc
  have pd := one_div_pos.mpr hd
  obtain ⟨r,hr,hr',hr₀⟩ := lattice hb ht (show 1/b ≤ L by unfold L; linarith)
  obtain ⟨s,hs,hs',hs₀⟩ := lattice hc ht (show 1/c ≤ L by unfold L; linarith)
  obtain ⟨t,ht₁,ht₂,ht₀⟩ := lattice hd ht (show 1/d ≤ L by unfold L; linarith)
  obtain ⟨a,x,y,z,ha,hn,h₀,h₁,h₂⟩ := fit hv hl ht' hr hr' hs hs' ht₁ ht₂
  refine ⟨a,x,y,z,lt_of_le_of_lt (le_max_left _ _) ha,hn,?_,?_,?_⟩
  all_goals simp only [transfer,Fin.prod_univ_four,h₀,h₁,h₂,hr₀,hs₀,ht₀,
    mul_zero,zero_mul]

end Distinctions.Flight
