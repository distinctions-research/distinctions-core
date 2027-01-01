module

public import Distinctions.Radiation.Pulse

@[expose] public section

/-!
# A nonzero open patch on every shell
The measurements below are unnormalized. A positive multiplier cannot
change their zero set. In the massive case we test the obstruction to
a pure scalar, without choosing an orthonormal polarization basis.
-/
noncomputable section
namespace Distinctions.Radiation
open Flight

theorem continuous_len : Continuous lenSq := by unfold lenSq; fun_prop

private theorem continuous_proj (P : Tensor) (m : ℝ) (l : Fin 4) :
    Continuous (fun k => proj (frequency m k) P l) := by
  simp [proj,Fin.sum_univ_four,frequency,lenSq]
  fun_prop

theorem continuous_leg (b m : ℝ) (P : Tensor) : Continuous (fun k => legStress b m k P) := by
  have hd := continuous_proj P m
  have hw : Continuous (fun k => transfer (fun l => (proj (frequency m k) P l).re) b) := by
    unfold transfer
    exact continuous_finset_prod _ (fun l _ => (continuous_ray b).comp (Complex.continuous_re.comp (hd l)))
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact hw.mul (by unfold cubic; fun_prop)

private theorem continuous_pair {J : Space → Tensor} {u v : Space → Four}
    (hu : Continuous u) (hv : Continuous v) (h : Continuous J) :
    Continuous (fun k => pair (u k) (v k) (J k)) := by
  simp only [pair,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  change Continuous (fun k => ∑ i, ∑ j, u k i * v k j * J k i j)
  fun_prop

private theorem continuous_A_B {J : Space → Tensor} (h : Continuous J) :
    Continuous (fun k => A k (J k)) ∧ Continuous (fun k => B k (J k)) := by
  have hu : Continuous first := by
    apply continuous_pi; intro i; fin_cases i <;> simp [first] <;> fun_prop
  have hv : Continuous second := by
    apply continuous_pi; intro i; fin_cases i <;> simp [second] <;> fun_prop
  simp only [A,B,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  exact ⟨((Complex.continuous_ofReal.comp continuous_len).mul (continuous_pair hu hu h)).sub (continuous_pair hv hv h),
    (continuous_pair hu hv h).add (continuous_pair hv hu h)⟩

private theorem continuous_minor {J K : Space → Tensor} (h : Continuous J) (g : Continuous K) :
    Continuous (fun k => minor (A k) (B k) (J k) (K k)) := by
  obtain ⟨hj,hj'⟩ := continuous_A_B h
  obtain ⟨hk,hk'⟩ := continuous_A_B g
  exact (hj.mul hk').sub (hk.mul hj')

theorem continuous_experiment (p b m : ℝ) : Continuous (experiment p b m) := by
  have x := continuous_leg b m (xy p)
  have y := continuous_leg b m (turn (diag p))
  have z := continuous_leg b m (xz p)
  exact (((continuous_minor y z).smul x).add ((continuous_minor z x).smul y)).add
    ((continuous_minor x y).smul z)

inductive Sector
  | scalar
  | massive
  deriving DecidableEq

def detector (s : Sector) (p b m : ℝ) (k : Space) : ℂ :=
  let J := experiment p b m k
  match s with
  | .scalar => trace J
  | .massive => (3:ℂ)*m^2*energy J + (lenSq k:ℂ)*trace J

theorem continuous_detector (s : Sector) (p b m : ℝ) :
    Continuous (detector s p b m) := by
  have h := continuous_experiment p b m
  have e : Continuous (fun k => energy (experiment p b m k)) :=
    (continuous_apply 0).comp ((continuous_apply 0).comp h)
  have t : Continuous (fun k => trace (experiment p b m k)) := by
    simp only [trace,energy,LinearMap.sub_apply,atEntry,LinearMap.coe_mk,AddHom.coe_mk]
    fun_prop
  cases s
  · exact t
  · exact (continuous_const.mul e).add ((Complex.continuous_ofReal.comp continuous_len).mul t)

theorem patch (s : Sector) {p b : ℝ} (m : ℝ) (hp : 0 < p) (hs : p^2 < 1)
    (hb : 0 < b) :
    IsOpen (Function.support (detector s p b m)) ∧
      (Function.support (detector s p b m)).Nonempty := by
  obtain ⟨r,hr,ht,hv⟩ := every_shell m hp hs hb (le_refl 0) zero_lt_one
  have h : (r:ℂ)^7 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.1.ne')
  refine ⟨isOpen_ne_fun (continuous_detector s p b m) continuous_const,north r,?_⟩
  rw [Function.mem_support]
  cases s
  · simp only [detector,north_eq,map_smul,smul_eq_mul]
    exact mul_ne_zero h ht
  · have he : detector .massive p b m (north r) =
        (r:ℂ)^7 * residual (trial p b m r) m r := by
      simp only [detector,north_eq,map_smul,smul_eq_mul,residual]
      simp [lenSq,north]; ring
    exact he.trans_ne (mul_ne_zero h hv)

end Distinctions.Radiation
