module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Triangular relay gains

At a fixed reference, reversal of a single palindromic branch assignment
is equivalent to a potential law on the middle branch. The endpoints of
that law use the outer branch. Degenerate triangles are included. Using
only distinct relays would require a separate limiting argument.

The square control takes the actual infimum over admissible arrival times.
The capacity test is classical and exact on a family containing every
binary challenge string. It makes no noise, quantum or source-rate claim.
-/

@[expose] public section
noncomputable section
namespace TriangleGain
variable {V : Type*}

abbrev Gain (V : Type*) := V → V → ℝ

def Positive (M : Gain V) := ∀ x y, 0 < M x y

def triangle (M N : Gain V) (a b c : V) := M a b * N b c * M c a

def Reversible (M N : Gain V) (a : V) :=
  ∀ b c, triangle M N a b c = triangle M N a c b

def timed (r : V → ℝ) (M : Gain V) (x y : V) := M x y * r y / r x

theorem telescope (r : V → ℝ) (hr : ∀ v, 0 < r v) (M N : Gain V) (a b c : V) :
    triangle (timed r M) (timed r N) a b c = triangle M N a b c := by
  unfold triangle timed
  have ha := hr a
  have hb := hr b
  have hc := hr c
  field_simp

def skew (M : Gain V) (x y : V) := Real.log (M x y) - Real.log (M y x)

theorem triangle_pos {M N : Gain V} (m : Positive M) (n : Positive N) (a b c : V) :
    0 < triangle M N a b c := mul_pos (mul_pos (m a b) (n b c)) (m c a)

theorem log_triangle {M N : Gain V} (m : Positive M) (n : Positive N) (a b c : V) :
    Real.log (triangle M N a b c) =
      Real.log (M a b) + Real.log (N b c) + Real.log (M c a) := by
  rw [triangle, Real.log_mul (mul_pos (m a b) (n b c)).ne' (m c a).ne',
    Real.log_mul (m a b).ne' (n b c).ne']

theorem mixed_iff {M N : Gain V} (m : Positive M) (n : Positive N) (a : V) :
    Reversible M N a ↔ ∀ b c, skew N b c = skew M a c - skew M a b := by
  unfold Reversible
  apply forall_congr'
  intro b
  apply forall_congr'
  intro c
  rw [← Real.log_injOn_pos.eq_iff (triangle_pos m n a b c) (triangle_pos m n a c b),
    log_triangle m n, log_triangle m n]
  unfold skew
  constructor <;> intro h <;> linarith

theorem pure_iff {M : Gain V} (m : Positive M) (a : V) :
    Reversible M M a ↔ ∃ f : V → ℝ, ∀ b c, skew M b c = f c - f b := by
  rw [mixed_iff m m]
  refine ⟨fun h => ⟨skew M a, h⟩, ?_⟩
  rintro ⟨f,t⟩ b c
  rw [t, t, t]
  ring

theorem mixed_consequences {M N : Gain V} (m : Positive M) (n : Positive N)
    (a : V) (h : Reversible M N a) :
    (∀ v, skew M a v = skew N a v) ∧ ∀ x, Reversible N N x := by
  have p := (mixed_iff m n a).mp h
  refine ⟨?_, fun x => (pure_iff n x).mpr ⟨_, p⟩⟩
  intro v
  rw [p]
  simp [skew]

/-- The two oriented radial factors are determined by the quadratic
product at two distinct nonzero scales. Nonnegative factors allow zero. -/
def radial (p q t : ℝ) := (1 - p*t) * (1 + q*t)

theorem radial_rigid {p q u v s t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : s ≠ 0) (ht : t ≠ 0) (ne : s ≠ t)
    (e : radial p q s = radial u v s) (f : radial p q t = radial u v t) :
    p = u ∧ q = v := by
  have cancel (z : ℝ) (hz : z ≠ 0) (eq : radial p q z = radial u v z) :
      q - p - (v - u) = (p * q - u * v) * z := by
    apply mul_right_cancel₀ hz
    unfold radial at eq
    linarith
  have a := cancel s hs e
  have b := cancel t ht f
  have m : p * q - u * v = 0 := by
    by_contra hm
    exact ne (mul_left_cancel₀ hm (a.symm.trans b))
  rw [m, zero_mul] at a
  have r : (p+q)^2 = (u+v)^2 := by
    nlinarith [congrArg (fun z : ℝ => z^2) (sub_eq_zero.mp a)]
  have j := (sq_eq_sq₀ (add_nonneg hp hq) (add_nonneg hu hv)).mp r
  constructor <;> linarith

theorem common_radial {M N : Gain V} (m : Positive M) (n : Positive N)
    {a : V} (h : Reversible M N a) {p q u v s t : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : s ≠ 0) (ht : t ≠ 0) (ne : s ≠ t) (ray : ℝ → V)
    (outer : ∀ z ∈ ({s,t} : Set ℝ), Real.exp (-skew M a (ray z)) = radial p q z)
    (inner : ∀ z ∈ ({s,t} : Set ℝ), Real.exp (-skew N a (ray z)) = radial u v z) :
    p = u ∧ q = v := by
  have e (z : ℝ) (hz : z ∈ ({s,t} : Set ℝ)) : radial p q z = radial u v z := by
    rw [← outer z hz, ← inner z hz, (mixed_consequences m n a h).1]
  exact radial_rigid hp hq hu hv hs ht ne (e s (by simp)) (e t (by simp))

/-- Reciprocal *timed* one-way service fixes the clock independently
of the uncalibrated triangle law. -/
theorem clock {M : Gain V} (m : Positive M) (r : V → ℝ) (hr : ∀ x, 0 < r x)
    (a v : V) (h : timed r M a v = timed r M v a) :
    (r v / r a)^2 = M v a / M a v := by
  have x := hr a
  have y := hr v
  have z := m a v
  unfold timed at h
  field_simp at h ⊢
  linarith

/-- A positive denominator on the chosen rays and a common
symmetric arrival numerator imply exact triangle reversal. -/
theorem quadratic {Q : V → ℝ} {B : Gain V} (hq : ∀ x, 0 < Q x)
    (hb : ∀ x y, B x y = B y x)
    (a : V) : Reversible (fun x y => B x y / Q y) (fun x y => B x y / Q y) a := by
  intro b c
  dsimp only [triangle]
  rw [hb a b, hb b c, hb c a]
  have ha := hq a
  have h₁ := hq b
  have h₂ := hq c
  field_simp

namespace Square

abbrev Ray := ℝ × ℝ

/-- Square propagation ball. The departure event is (1,u) and the
arrival event is (s, s v). -/
def reachable (u v : Ray) : Set ℝ := {s |
  1 ≤ s ∧ -(s-1) ≤ s*v.1-u.1 ∧ s*v.1-u.1 ≤ s-1 ∧
    -(s-1) ≤ s*v.2-u.2 ∧ s*v.2-u.2 ≤ s-1}

def arrival (u v : Ray) := sInf (reachable u v)
def a : Ray := (0,0)
def b : Ray := (1/2,0)
def c : Ray := (0,1/3)

theorem arrivals :
    arrival a b = 2 ∧ arrival b c = 3/2 ∧ arrival c a = 4/3 ∧
    arrival a c = 3/2 ∧ arrival c b = 2 ∧ arrival b a = 3/2 := by
  unfold arrival
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply IsLeast.csInf_eq
    constructor
    · norm_num [a,b,c,reachable]
    · intro s hs
      simp only [a,b,c,reachable,Set.mem_ofPred_eq] at hs
      linarith

theorem control :
    let k := triangle arrival arrival a b c
    let l := triangle arrival arrival a c b
    k = 4 ∧ l = 9/2 ∧ k*l = 18 ∧ ¬ Reversible arrival arrival a := by
  obtain ⟨x,y,z,u,v,w⟩ := arrivals
  have ne : ¬ Reversible arrival arrival a := by
    intro rev
    have ht := rev b c
    norm_num [triangle,x,y,z,u,v,w] at ht
  exact ⟨by norm_num [triangle,x,y,z], by norm_num [triangle,u,v,w],
    by norm_num [triangle,x,y,z,u,v,w],ne⟩

end Square

namespace Cohort

def width (k l : ℝ) := (Real.log k - Real.log l) / 2

def challenge (k l : ℝ) (z : Bool) :=
  Real.exp (if z then width k l else -width k l)

/-- Public data consists of the returned gap and the double-loop pilot. -/
def readings (k l : ℝ) (z : Bool) : ℝ × ℝ :=
  ((if z then l else k) * challenge k l z, if z then l*k else k*l)

theorem same {k l : ℝ} (hk : 0 < k) (hl : 0 < l) (z : Bool) :
    readings k l z = readings k l false := by
  cases z
  · rfl
  · simp only [readings, challenge, ite_true, Bool.false_eq_true, ite_false, Prod.mk.injEq]
    refine ⟨?_, mul_comm _ _⟩
    rw [← Real.log_injOn_pos.eq_iff (mul_pos hl (Real.exp_pos _)) (mul_pos hk (Real.exp_pos _)),
      Real.log_mul hl.ne' (Real.exp_pos _).ne', Real.log_mul hk.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp]
    unfold width
    ring

def Outside (δ x : ℝ) := δ < Real.log x ∨ Real.log x < -δ

def above (x : ℝ) := decide (1 < x)

theorem answers {k l δ : ℝ} (hδ : 0 ≤ δ) (h : δ < width k l) (z : Bool) :
    Outside δ (challenge k l z) ∧ above (challenge k l z) = z := by
  have w := lt_of_le_of_lt hδ h
  have p := (Real.one_lt_exp_iff.mpr w)
  have n := Real.exp_lt_one_iff.mpr (neg_neg_of_pos w)
  cases z <;> simp [Outside, challenge, above, p, n.not_gt, h]

/-- A question may name any one of m independent orientation choices
after the side record is fixed. Even granting every public reading,
a zero-error classical implementation needs 2^m distinct records. -/
theorem memory {k l δ : ℝ} (hk : 0 < k) (hl : 0 < l) (hδ : 0 ≤ δ)
    (h : δ < width k l) {m : ℕ} {R : Type*} [Fintype R]
    (record : (Fin m → Bool) → R)
    (read : R → (Fin m → ℝ × ℝ) → Fin m → Bool)
    (correct : ∀ v i, Outside δ (challenge k l (v i)) →
       read (record v) (readings k l ∘ v) i = above (challenge k l (v i))) :
    2^m ≤ Fintype.card R := by
  have recover (v : Fin m → Bool) (i : Fin m) :
      read (record v) (fun _ => readings k l false) i = v i := by
    have obs : readings k l ∘ v = fun _ => readings k l false := funext fun j => same hk hl (v j)
    have hv := answers hδ h (v i)
    rw [← obs, correct v i hv.1, hv.2]
  have inj : Function.Injective record := by
    intro v w eq
    funext i
    exact (recover v i).symm.trans (by rw [eq, recover])
  simpa using Fintype.card_le_of_injective record inj

end Cohort
namespace Square

def along (s : ℝ) : Ray := (s,0)
def across (s : ℝ) : Ray := (0,s / (1+s))

theorem radial_arrivals (s : ℝ) (hs : 0 < s) (h : s < 1) :
    arrival a (along s) = 1 / (1-s) ∧
    arrival (along s) (across s) = 1+s ∧
    arrival (across s) a = 1 + s/(1+s) ∧
    arrival a (across s) = 1+s ∧
    arrival (across s) (along s) = 1/(1-s) ∧
    arrival (along s) a = 1+s := by
  have d : 0 < 1+s := by linarith
  have e : 0 < 1-s := by linarith
  have q : 0 < s/(1+s) := by positivity
  have u : (1+s)*(s/(1+s)) = s := by field_simp
  have v : 1/(1-s)*s = 1/(1-s)-1 := by field_simp; ring
  have r : 1+s ≤ 1/(1-s) := by rw [le_div_iff₀ e]; nlinarith
  have t : s/(1+s) ≤ s := by rw [div_le_iff₀ d]; nlinarith
  have low (z : ℝ) (j : z*(s/(1+s)) ≤ z-1) : 1+s ≤ z := by
    rw [← mul_div_assoc, div_le_iff₀ d] at j
    linarith
  unfold arrival
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply IsLeast.csInf_eq
    constructor
    · simp only [a,along,across,reachable,Set.mem_ofPred_eq,mul_zero]
      constructor
      · linarith
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · intro z hz
      simp only [a,along,across,reachable,Set.mem_ofPred_eq,mul_zero] at hz
      first | (rw [div_le_iff₀ e]; linarith) | linarith | (apply low; linarith)

/-- Even arbitrarily slow relays can distinguish the two orientations
on the square ball. Their log skew is at least quadratic in the speed. -/
theorem slow_control (s : ℝ) (hs : 0 < s) (h : s < 1) :
    let k := triangle arrival arrival a (along s) (across s)
    let l := triangle arrival arrival a (across s) (along s)
    k = (1 + 2*s)/(1-s) ∧ l = (1+s)^2/(1-s) ∧
    s^2/8 ≤ Cohort.width l k := by
  obtain ⟨ab,bc,ca,ac,cb,ba⟩ := radial_arrivals s hs h
  have den : 0 < 1-s := by linarith
  have d : 0 < 1+s := by linarith
  have h₁ : triangle arrival arrival a (along s) (across s) = (1+2*s)/(1-s) := by
    rw [triangle, ab,bc,ca]
    field_simp
    ring
  have h₂ : triangle arrival arrival a (across s) (along s) = (1+s)^2/(1-s) := by
    rw [triangle, ac,cb,ba]
    ring
  refine ⟨h₁,h₂,?_⟩
  dsimp only [Cohort.width]
  rw [h₁,h₂]
  have x : 0 < (1+2*s)/(1-s) := by positivity
  have y : 0 < (1+s)^2/(1-s) := by positivity
  have w := Real.log_le_sub_one_of_pos (div_pos x y)
  rw [Real.log_div x.ne' y.ne'] at w
  have aux : (1+2*s)/(1-s) / ((1+s)^2/(1-s)) = 1 - s^2/(1+s)^2 := by
    field_simp
    ring
  rw [aux] at w
  have bound : s^2/4 ≤ s^2/(1+s)^2 := by
    exact div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) (by nlinarith)
  linarith

end Square
end TriangleGain
