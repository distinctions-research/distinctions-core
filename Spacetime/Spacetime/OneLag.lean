module

public import Spacetime.Triangles

/-!
# ReturnHome XIII. From one responsive lag to mixed triangle reversal

The diagonal data in the first part are an interface. We do not construct
the polar witness, prove a channel optimization, or assume a specific gas.
The path in the second part concerns actual signed arrival differences.
Only its endpoints have a remainder bound.
-/
@[expose] public section
noncomputable section
namespace OneLag
open TriangleGain Finset

theorem diamond {a b : ℝ} (h : |a| + |b| ≤ 1) :
    (1 + 3*a)^2 + 3*b^2 ≤ (3 + a)^2 := by
  have u := sq_le_sq' (by linarith [abs_nonneg a, abs_nonneg b] : -(1:ℝ) ≤ |a| + |b|) h
  nlinarith [sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b), sq_nonneg b]

/-- Weighted diagonal certificate. The two inequalities on z express
the norm of the real trace as a lower bound and the sum of the moduli
in the witness basis as an upper bound, both scaled by four. -/
structure Certificate (I : Type) [Fintype I] (r e : ℝ) where
  p : I → ℝ
  a : I → ℝ
  b : I → ℝ
  pos : ∀ i, 0 ≤ p i
  mass : ∑ i, p i = 1
  corr : ∑ i, p i * a i = r
  localBound : ∀ i, |a i| + |b i| ≤ 1
  z : ℝ
  lower : |1 + 3*r| ≤ z
  upper : z ≤ ∑ i, p i * Real.sqrt ((1 + 3*a i)^2 + 3*b i^2)
  loss : e = (4 - z) / 8

theorem slopes {I : Type} [Fintype I] {r e : ℝ} (c : Certificate I r e) :
    (1-r)/8 ≤ e ∧ e ≤ 3*(1-r)/8 := by
  have u : c.z ≤ 3 + r := by
    refine c.upper.trans ?_
    calc
      _ ≤ ∑ i, c.p i * (3 + c.a i) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (c.pos i)
        exact Real.sqrt_le_iff.mpr ⟨by linarith [c.localBound i, neg_le_abs (c.a i), abs_nonneg (c.b i)], diamond (c.localBound i)⟩
      _ = _ := by simp_rw [mul_add]; rw [sum_add_distrib, ← sum_mul, c.mass, c.corr]; ring
  constructor <;> linarith [c.loss, c.lower, le_abs_self (1 + 3*r)]

/-- At the level of diagonal data both constants are attained at r=0.
The lower slope has equal mass at opposite corners. -/
theorem sharp : Nonempty (Certificate Bool 0 (1/8)) ∧ Nonempty (Certificate Unit 0 (3/8)) := by
  constructor
  · refine ⟨{p := fun _ => 1/2, a := fun i => if i then 1 else -1, b := fun _ => 0,
             z := 3, pos := ?_, mass := ?_, corr := ?_, localBound := ?_, lower := ?_,
             upper := ?_, loss := ?_}⟩
    all_goals first | (intro i; cases i <;> norm_num) | norm_num
    rw [show Real.sqrt 16 = 4 by exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num), show Real.sqrt 4 = 2 by exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)]
    norm_num
  · refine ⟨{p := fun _ => 1, a := fun _ => 0, b := fun _ => 0,
             z := 1, pos := ?_, mass := ?_, corr := ?_, localBound := ?_, lower := ?_,
             upper := ?_, loss := ?_}⟩
    all_goals norm_num

/-- Order the path so the second endpoint has nonnegative leading gap.
A single forbidden lag bounds the gap at a finite scale. -/
theorem finite_bound {f : ℝ → ℝ} {s δ R t : ℝ}
    (cont : ContinuousOn f (Set.Icc 0 1)) (ht : 0 < t)
    (left : |f 0 + s * (|δ|)| ≤ R) (right : |f 1 - s * (|δ|)| ≤ R)
    (avoid : ∀ u ∈ Set.Icc (0:ℝ) 1, f u ≠ t) :
    s * |δ| < t + R := by
  by_contra! h
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc zero_le_one cont
    (show t ∈ Set.Icc (f 0) (f 1) from
      ⟨by linarith [(abs_le.mp left).2], by linarith [(abs_le.mp right).1]⟩)
  exact avoid u hu he

/-- At arbitrarily good relative precision, require recovery strictly
below the erasure floor. The floor is needed only at the one tested lag.
The same statement permits different paths and errors at each scale. -/
def Test (δ t r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (s R : ℝ) (f e : ℝ → ℝ),
    0 < s ∧ t + R ≤ s * ε ∧ ContinuousOn f (Set.Icc 0 1) ∧
    |f 0 + s * (|δ|)| ≤ R ∧ |f 1 - s * (|δ|)| ≤ R ∧
    (∀ u ∈ Set.Icc (0:ℝ) 1, e u < (1-r)/8) ∧
    (∀ u ∈ Set.Icc (0:ℝ) 1, f u = t → (1-r)/8 ≤ e u)

theorem zero_gap {δ t r : ℝ} (ht : 0 < t) (h : Test δ t r) : δ = 0 := by
  by_contra hn
  obtain ⟨s,R,f,e,hs,hR,hf,l,g,low,cost⟩ := h |δ| (abs_pos.mpr hn)
  have b := finite_bound hf ht l g (fun u hu eq => (low u hu).not_ge (cost u hu eq))
  exact b.not_ge hR

theorem reversal {V : Type*} {M N : Gain V} {a : V} {t r : ℝ} (ht : 0 < t)
    (h : ∀ b c, Test (triangle M N a b c - triangle M N a c b) t r) :
    Reversible M N a := fun b c => sub_eq_zero.mp (zero_gap ht (h b c))

/-- Endpoint samples alone do not test an intermediate lag. -/
theorem jump (s : ℝ) (hs : 1 < s) :
    ∃ f : ℝ → ℝ, f 0 = -s ∧ f 1 = s ∧ ∀ u, f u ≠ 1 := by
  refine ⟨fun u => if u < 1/2 then -s else s, by norm_num, by norm_num, ?_⟩
  intro u
  dsimp only
  split <;> linarith

end OneLag
