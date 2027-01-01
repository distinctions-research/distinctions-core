module

public import Distinctions.Front.Archive

@[expose] public section

/-!
# A movable hidden sector defeats a restricted speed test

Two reversible isometries suffice. The first exchanges a visible source
with a local memory, both at position zero. The second fixes that entire
visible source sector, but moves memory to the receiver at an arbitrary
distance. Their product has unit transfer at every distance.
-/
noncomputable section
namespace Distinctions.Front.Shortcut

abbrev State := ℝ × ℝ × ℝ
def read : State →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
  (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

def source : State := (1,0,0)

def encode : State →L[ℝ] State :=
  let a := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let b := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  b.prod (a.prod read)

def route : State →L[ℝ] State :=
  let a := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let b := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  a.prod (read.prod b)

theorem reversible (x : State) : encode (encode x) = x ∧ route (route x) = x :=
  ⟨rfl,rfl⟩

theorem preserve (x : State) : ‖encode x‖ = ‖x‖ ∧ ‖route x‖ = ‖x‖ := by
  change ‖(x.2.1,x.1,x.2.2)‖ = ‖x‖ ∧ ‖(x.1,x.2.2,x.2.1)‖ = ‖x‖
  simp only [Prod.norm_def]
  constructor <;> ac_rfl

def cuts (N p : ℝ) : Set State := {x | (p < 0 → x = 0) ∧ (p < N → x.2.2 = 0)}

theorem local_encoding (N : ℝ) : Jump (cuts N) encode 0 := by
  intro p x hx
  rw [add_zero]
  exact ⟨fun hp => by rw [hx.1 hp,map_zero], hx.2⟩

theorem restricted (N p : ℝ) (x : State) (hx : x ∈ cuts N p) (hm : x.2.1 = 0) :
    route x ∈ cuts N p :=
  ⟨fun hp => by rw [hx.1 hp,map_zero], fun _ => hm⟩

theorem passing (N : ℝ) :
    source ∈ cuts N 0 ∧ Beyond (cuts N) read N ∧
    (∀ x : ℝ, route (x,0,0) = (x,0,0)) ∧
    read (route source) = 0 ∧ read (route (encode source)) = 1 :=
  ⟨⟨fun h => False.elim ((lt_irrefl _) h),fun _ => rfl⟩,
    fun _ hp _ hx => hx.2 hp, fun _ => rfl, rfl, rfl⟩

theorem full_jump (k N : ℝ) (h : k < N) : ¬Jump (cuts N) route k := by
  intro hj
  have he := local_encoding N 0 source (passing N).1
  rw [add_zero] at he
  have hx := hj 0 (encode source) he
  rw [zero_add] at hx
  exact one_ne_zero (hx.2 h)

/-- Regardless of the restricted test, a certificate for the complete
response must have log cost at least θN. -/
theorem complete_cost {N c θ : ℝ} (ht : 0 ≤ θ)
    (h : Cost (cuts N) θ (route * encode) (Real.exp c)) : θ*N ≤ c := by
  have hb := transfer h ht (passing N).1 (passing N).2.1
  have hr : ‖read‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    exact (norm_snd_le x.2).trans (norm_snd_le x)
  rw [ContinuousLinearMap.mul_apply, (passing N).2.2.2.2,norm_one,sub_zero] at hb
  have hs : ‖source‖ = 1 := by norm_num [source,Prod.norm_def]
  rw [hs,mul_one] at hb
  have he := hb.trans (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le)
  rw [one_mul, Real.one_le_exp_iff] at he
  exact sub_nonneg.mp he

end Distinctions.Front.Shortcut
