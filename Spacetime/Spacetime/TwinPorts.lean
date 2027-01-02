module

public import Spacetime.ExchangeResponse

/-!
# Two equal-energy ports with unequal response

The local letters are two targets i,j and two maximally mixed private
letters a,b. R enables ija, ijb, iab. S enables ija, iab, jab. A single
insertion at each site permits the private trace at that site. RR, RS
and SS refer to two disjoint sites with independent private supplies.

Based on Gravity's twin-port reply, 1 January 2027. This file checks
the local coefficients. It does not assume energy universality or
prove a long-distance power law or a stationary conversion theorem.
-/

@[expose] public section
noncomputable section
namespace ExchangeResponse.Twin

abbrev Letter := Fin 4

/-- Number of private assignments that change at least one private letter
for a single-target contact. -/
def changed (i : Letter) : ℕ :=
  (Finset.univ.filter fun p : Letter × Letter =>
    firstOutput p.1 i p.2 ≠ p.1 ∨ firstOutput p.2 i p.1 ≠ p.2).card

theorem count_private : ∀ i, changed i = 9 := by decide

theorem fixed_private : ∀ i a b, firstOutput a i b = a →
    firstOutput b i a = b → firstOutput i a b = i := by decide

def single (i : Letter) : ℂ := (changed i : ℂ) / 16

theorem single_constant (i : Letter) : single i = 9 / 16 := by
  rw [single, count_private]
  norm_num

abbrev Profile := Letter → Letter → ℂ

def R (s : ℂ) (i j : Letter) := s * (port i j + port i j + single i)
def S (s : ℂ) (i j : Letter) := s * (port i j + single i + single j)

def response (A B : Profile) :=
  average fun i j => (A i j - average A) * (B i j - average B)

/-- u is the total strength touching both letters. v touches just one.
No further information about private port labels enters this insertion. -/
def profile (u v : ℂ) (i j : Letter) : ℂ := u * port i j + v * (9/16)

theorem profile_energy (u v : ℂ) : average (profile u v) = (u+v) * (9/16) := by
  norm_num [average, profile, port, hits_eq, Fin.sum_univ_succ]
  ring

theorem profile_response (u v w z : ℂ) :
    response (profile u v) (profile w z) = 3*u*w/256 := by
  unfold response
  rw [profile_energy, profile_energy]
  have hz (a b : ℂ) (i j : Letter) :
      profile a b i j - (a+b)*(9/16) = a * (port i j - average port) := by
    rw [launch_energy, profile]
    ring
  simp_rw [hz]
  rw [coefficient, launch_energy]
  ring

theorem R_form (s : ℂ) : R s = profile (2*s) s := by
  funext i j
  rw [R, profile, single_constant]
  ring

theorem S_form (s : ℂ) : S s = profile s (2*s) := by
  funext i j
  rw [S, profile, single_constant, single_constant]
  ring

/-- The two sources have the same launch expectation at every strength.
Real positive s gives the physical specialization. -/
theorem equal_energy (s : ℂ) :
    average (R s) = 27*s/16 ∧ average (S s) = 27*s/16 := by
  rw [R_form, S_form, profile_energy, profile_energy]
  constructor <;> ring

theorem four_two_one (s : ℂ) :
    response (R s) (R s) = 4*(3*s^2/256) ∧
    response (R s) (S s) = 2*(3*s^2/256) ∧
    response (S s) (S s) = 3*s^2/256 := by
  rw [R_form, S_form, profile_response, profile_response, profile_response]
  exact ⟨by ring, by ring, by ring⟩

/-- No function of the two launch energies alone predicts the coefficient,
even at unit strength with this one stock and a fixed remote endpoint. -/
theorem no_energy_law :
    ¬ ∃ f : ℂ → ℂ → ℂ, ∀ A ∈ ({R 1, S 1} : Set Profile),
       response A (S 1) = f (average A) (average (S 1)) := by
  rintro ⟨f, hf⟩
  have hR := hf (R 1) (by simp)
  have hS := hf (S 1) (by simp)
  obtain ⟨eR,eS⟩ := equal_energy 1
  obtain ⟨_,rRS,rSS⟩ := four_two_one 1
  rw [eR,eS,rRS] at hR
  rw [eS,rSS] at hS
  have := hR.trans hS.symm
  norm_num at this

/-- A fixed S probe of unit strength sees the entire two-leg coefficient.
Together with equal energy this fixes both totals, even if individual
wire strengths differ. The physical production of that equivalence is open. -/
theorem matched_probe_iff (u v w z : ℂ) :
    (average (profile u v) = average (profile w z) ∧
    response (profile u v) (S 1) = response (profile w z) (S 1)) ↔
    u = w ∧ v = z := by
  rw [S_form, profile_energy, profile_energy, profile_response, profile_response]
  constructor
  · rintro ⟨he,hm⟩
    have h : u = w := by
      apply mul_right_cancel₀ (show (3/256:ℂ) ≠ 0 by norm_num)
      simpa only [mul_one, one_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hm
    have ht : u + v = w + z := mul_right_cancel₀ (by norm_num : (9/16:ℂ) ≠ 0) he
    rw [h] at ht
    exact ⟨h,add_left_cancel ht⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

end ExchangeResponse.Twin

#print axioms ExchangeResponse.Twin.fixed_private
#print axioms ExchangeResponse.Twin.equal_energy
#print axioms ExchangeResponse.Twin.four_two_one
#print axioms ExchangeResponse.Twin.no_energy_law
#print axioms ExchangeResponse.Twin.matched_probe_iff
