module

public import Distinctions.Observer.PerfectVisit
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# One name stays fixed when a private repair code moves

Each history supplies two normalized local spinors, a nonzero private
vector and a relative phase. The public words are their product and
the product of their orthogonal complements. Checking private erasure
on the reference blocks for *different* histories constrains these
spinors even when their private vectors are orthogonal.
-/

noncomputable section
namespace Distinctions.Observer.MovingCode

open PerfectVisit
open scoped InnerProductSpace ComplexConjugate

abbrev Spin := Bool → ℂ

def pair (u v : Spin) : ℂ := conj (u true) * v true + conj (u false) * v false
def orth (v : Spin) : Spin := fun i => if i then -conj (v false) else conj (v true)
def Same (u v : Spin) : Prop := pair u (orth v) = 0

theorem orth_pair (u v : Spin) : pair (orth u) (orth v) = conj (pair u v) := by
  simp [pair, orth, add_comm]

theorem same_self (u : Spin) : Same u u := by
  simp [Same, pair, orth, mul_comm]

theorem Same.symm {u v : Spin} (h : Same u v) : Same v u := by
  unfold Same at h ⊢
  convert congrArg Neg.neg h using 1
  · simp [pair,orth]
    ring
  · simp

/-- Resolution in the orthonormal basis associated with the middle ray. -/
theorem collapse {u v : Spin} (h : Same u v) (hv : pair v v = 1) (w : Spin) :
    pair u v * pair v w = pair u w := by
  have id : pair u v * pair v w + pair u (orth v) * pair (orth v) w =
      pair v v * pair u w := by
    simp [pair,orth]
    ring
  rw [show pair u (orth v) = 0 from h, zero_mul, add_zero, hv, one_mul] at id
  exact id

theorem Same.trans {u v w : Spin} (h : Same u v) (k : Same v w) (hv : pair v v = 1) :
    Same u w := by
  unfold Same at k ⊢
  rw [← collapse h hv, k, mul_zero]

variable {I K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

structure Code (I K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  a : I → Spin
  b : I → Spin
  g : I → K
  phase : I → ℂ
  ua : ∀ i, pair (a i) (a i) = 1
  ub : ∀ i, pair (b i) (b i) = 1
  live : ∀ i, g i ≠ 0
  unit : ∀ i, conj (phase i) * phase i = 1

def word (u v : Spin) (z : ℂ) (g : K) (p : Word) : K :=
  (z * u p.1 * v p.2) • g

variable (C : Code I K)

def first (i : I) := word (C.a i) (C.b i) 1 (C.g i)
def second (i : I) := word (orth (C.a i)) (orth (C.b i)) (C.phase i) (C.g i)

structure Erased : Prop where
  equal : ∀ i j x, mix (first C i) (first C j) x = mix (second C i) (second C j) x
  cross : ∀ i j x, mix (first C i) (second C j) x = 0

theorem block (u v s t : Spin) (z w : ℂ) (g h x : K) :
    mix (word u v z g) (word s t w h) x =
      (conj z * w * (pair u s * pair v t) * ⟪g,x⟫_ℂ) • h := by
  simp only [mix, Fintype.sum_prod_type, Fintype.sum_bool, word,
    inner_smul_left, smul_smul, ← add_smul, pair, map_mul]
  congr 1
  ring

variable {C}

theorem Erased.agree (H : Erased C) (i j : I) :
    Same (C.a i) (C.a j) ∨ Same (C.b i) (C.b j) := by
  have h := H.cross i j (C.g i)
  rw [first,second,block, map_one, one_mul] at h
  have hj : C.phase j ≠ 0 := right_ne_zero_of_mul (by rw [C.unit]; exact one_ne_zero)
  have ht : ⟪C.g i,C.g i⟫_ℂ ≠ 0 := mt inner_self_eq_zero.mp (C.live _)
  simpa [smul_eq_zero, C.live j, hj, ht, Same] using h

theorem Erased.gram (H : Erased C) (i j : I) :
    pair (C.a i) (C.a j) * pair (C.b i) (C.b j) =
    conj (C.phase i) * C.phase j *
      conj (pair (C.a i) (C.a j) * pair (C.b i) (C.b j)) := by
  have h := H.equal i j (C.g i)
  rw [first,first,second,second,block,block, map_one, one_mul, one_mul,
    orth_pair, orth_pair] at h
  rw [map_mul]
  exact mul_right_cancel₀ (mt inner_self_eq_zero.mp (C.live i))
    (smul_left_injective ℂ (C.live j) h)

def Fixed (A : I → Spin) : Prop := ∀ i j, Same (A i) (A j)

/-- If two histories disagree on the first site, every other history
must agree with one of them on the second site. -/
theorem fixed_site (H : Erased C) : Fixed C.a ∨ Fixed C.b := by
  by_cases ha : Fixed C.a
  · exact Or.inl ha
  unfold Fixed at ha
  push_neg at ha
  obtain ⟨i,j,hij⟩ := ha
  have hb := (H.agree i j).resolve_left hij
  have home (k : I) : Same (C.b i) (C.b k) := by
    rcases H.agree i k with h | h
    · have hn : ¬ Same (C.a j) (C.a k) := fun hh =>
        hij (h.trans hh.symm (C.ua k))
      exact hb.trans ((H.agree j k).resolve_left hn) (C.ub j)
    · exact h
  exact Or.inr fun k l => (home k).symm.trans (home l) (C.ub i)

def triple (x y z : Spin) := pair x y * pair y z * pair z x

theorem triple_one {A : I → Spin} (ha : Fixed A) (hu : ∀ i, pair (A i) (A i) = 1)
    (i j k : I) : triple (A i) (A j) (A k) = 1 := by
  rw [triple, collapse (ha i j) (hu j), collapse (ha i k) (hu k), hu]

/-- The relative phases cancel on a cycle, even when some overlaps vanish. -/
theorem cyclic (H : Erased C) (i j k : I) :
    let T := triple (C.a i) (C.a j) (C.a k) * triple (C.b i) (C.b j) (C.b k)
    T = conj T := by
  let f := fun s t => pair (C.a s) (C.a t) * pair (C.b s) (C.b t)
  have eq : triple (C.a i) (C.a j) (C.a k) * triple (C.b i) (C.b j) (C.b k) =
      f i j * f j k * f k i := by unfold triple f; ring
  dsimp only
  rw [eq]
  calc
    _ = (conj (C.phase i) * C.phase j * conj (f i j)) *
        (conj (C.phase j) * C.phase k * conj (f j k)) *
        (conj (C.phase k) * C.phase i * conj (f k i)) :=
      congrArg₂ (· * ·) (congrArg₂ (· * ·) (H.gram i j) (H.gram j k)) (H.gram k i)
    _ = (conj (C.phase i) * C.phase i) * (conj (C.phase j) * C.phase j) *
        (conj (C.phase k) * C.phase k) * conj (f i j * f j k * f k i) := by
      simp only [map_mul]
      ring
    _ = _ := by rw [C.unit,C.unit,C.unit,one_mul,one_mul,one_mul]

theorem real_triples (H : Erased C) (i j k : I) :
    (triple (C.a i) (C.a j) (C.a k)).im = 0 ∧
    (triple (C.b i) (C.b j) (C.b k)).im = 0 := by
  have h := cyclic H i j k
  have real (x : ℂ) (hx : x = conj x) : x.im = 0 := by
    have he := congrArg Complex.im hx
    rw [Complex.conj_im] at he
    linarith
  rcases fixed_site H with ha | hb
  · rw [triple_one ha C.ua, one_mul] at h
    exact ⟨by rw [triple_one ha C.ua, Complex.one_im], real _ h⟩
  · rw [triple_one hb C.ub, mul_one] at h
    exact ⟨real _ h, by rw [triple_one hb C.ub, Complex.one_im]⟩

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

def bloch (u : Spin) : Point :=
  ⟨2 * (conj (u true) * u false).re,
   2 * (conj (u true) * u false).im,
   (conj (u true) * u true - conj (u false) * u false).re⟩

def dot (p q : Point) : ℝ := p.x*q.x + p.y*q.y + p.z*q.z

def cross (p q : Point) : Point :=
  ⟨p.y*q.z-p.z*q.y, p.z*q.x-p.x*q.z, p.x*q.y-p.y*q.x⟩

theorem sphere {u : Spin} (h : pair u u = 1) : dot (bloch u) (bloch u) = 1 := by
  have he := congrArg Complex.re h
  rw [← Complex.one_re, ← he]
  -- Use the square of the normalization, before expanding the coordinates.
  have hh : (pair u u).re ^ 2 = (pair u u).re := by rw [he, Complex.one_re, one_pow]
  rw [← hh]
  simp [dot, bloch, pair]
  ring

set_option maxHeartbeats 1600000 in
/-- The alternating volume is four times the imaginary part of the
cyclic product. We use the convention in which true is the first basis state. -/
theorem volume (u v w : Spin) :
    dot (bloch u) (cross (bloch v) (bloch w)) = 4 * (triple u v w).im := by
  simp [dot, cross, bloch, triple, pair]
  ring

/-- A great circle is the unit sphere cut by a plane with nonzero normal. -/
def Circle (A : I → Spin) : Prop := ∃ n : Point, dot n n ≠ 0 ∧
  ∀ i, dot (bloch (A i)) (bloch (A i)) = 1 ∧ dot (bloch (A i)) n = 0

private theorem normal_zero (p : Point) (h : dot p p = 0) :
    p.x = 0 ∧ p.y = 0 ∧ p.z = 0 := by
  unfold dot at h
  exact ⟨by nlinarith [sq_nonneg p.y, sq_nonneg p.z],
    by nlinarith [sq_nonneg p.x, sq_nonneg p.z],
    by nlinarith [sq_nonneg p.x, sq_nonneg p.y]⟩

theorem circle_of_real {A : I → Spin}
    (hu : ∀ i, pair (A i) (A i) = 1)
    (ht : ∀ i j k, (triple (A i) (A j) (A k)).im = 0) : Circle A := by
  let v i := bloch (A i)
  have hs (i : I) : dot (v i) (v i) = 1 := sphere (hu i)
  by_cases h : ∃ j k, dot (cross (v j) (v k)) (cross (v j) (v k)) ≠ 0
  · obtain ⟨j,k,hjk⟩ := h
    refine ⟨cross (v j) (v k), hjk, fun i => ⟨hs i, ?_⟩⟩
    unfold v
    rw [volume, ht, mul_zero]
  -- If all directions are parallel we can choose a normal to any one of them.
  push_neg at h
  rcases isEmpty_or_nonempty I with he | hne
  · exact ⟨⟨1,0,0⟩,by simp [dot],fun i => isEmptyElim i⟩
  obtain ⟨j⟩ := hne
  have hz (i : I) := normal_zero _ (h i j)
  by_cases hxy : (v j).x = 0 ∧ (v j).y = 0
  · refine ⟨⟨(v j).z,0,-(v j).x⟩, ?_, fun i => ⟨hs i, ?_⟩⟩
    · intro h₀
      have hj := hs j
      have hx : (v j).z = 0 := (normal_zero _ h₀).1
      simp [dot,hxy.1,hxy.2,hx] at hj
    · change dot (v i) _ = 0
      have hi := (hz i).2.1
      simp only [cross] at hi
      simp only [dot]
      linarith
  · refine ⟨⟨(v j).y,-(v j).x,0⟩, ?_, fun i => ⟨hs i, ?_⟩⟩
    · intro h₀
      have he := normal_zero _ h₀
      exact hxy ⟨neg_eq_zero.mp he.2.1,he.1⟩
    · change dot (v i) _ = 0
      simpa [cross, dot, sub_eq_add_neg] using (hz i).2.2

theorem circles (H : Erased C) : Circle C.a ∧ Circle C.b :=
  ⟨circle_of_real C.ua fun i j k => (real_triples H i j k).1,
   circle_of_real C.ub fun i j k => (real_triples H i j k).2⟩

/-- With one fixed spinor and a real basis at the other site, complement
by the same quarter turn on every history. This gives erasure even if the
private vectors of the histories are not orthogonal. -/
theorem real_code (ha : ∀ i j, C.a i = C.a j)
    (hb : ∀ i t, conj (C.b i t) = C.b i t)
    (hp : ∀ i, C.phase i = 1) : Erased C := by
  constructor
  · intro i j x
    rw [first,first,second,second,block,block,orth_pair,orth_pair,ha i j,
      C.ua,hp,hp]
    simp [pair,hb]
  · intro i j x
    rw [first, second, block, ha i j, show pair (C.a j) (orth (C.a j)) = 0 from
      same_self _, zero_mul, mul_zero, zero_mul, zero_smul]

end Distinctions.Observer.MovingCode
