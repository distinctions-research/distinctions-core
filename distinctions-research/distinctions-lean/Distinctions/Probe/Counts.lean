module

public import Distinctions.Probe.RemotePulse

@[expose] public section

/-!
# From signed words to the three-marker pulse tests

One Local Probe §§6–8. Each occurrence is a separate slot. Integer
coefficients are represented by repetition with a fixed orientation.
In particular the three coefficients for the marker form are −a,b,c.
The expansion allows repeated and even coincident marker labels.
-/

noncomputable section
namespace Distinctions.Probe.Counts

open Filter Topology

variable {X : Type*}

/-- The positive orientation is true. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem sign_true : sign true = 1 := rfl
@[simp] theorem sign_false : sign false = -1 := rfl
@[simp] theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> simp
@[simp] theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num
@[simp] theorem sign_mul_self (b : Bool) : sign b * sign b = 1 := by rw [← sq, sign_sq]

def row (K : X → X → ℝ) (x : X × Bool) (xs : List (X × Bool)) :=
  (xs.map fun y => sign x.2 * sign y.2 * K x.1 y.1).sum

/-- The double sum over the slots, including diagonal terms. -/
def quad (K : X → X → ℝ) (xs : List (X × Bool)) :=
  (xs.map fun x => row K x xs).sum

variable {K : X → X → ℝ}

@[simp] theorem row_nil (K : X → X → ℝ) (x : X × Bool) : row K x [] = 0 := rfl
@[simp] theorem quad_nil (K : X → X → ℝ) : quad K [] = 0 := rfl

theorem row_cons (K : X → X → ℝ) (x y : X × Bool) (ys : List (X × Bool)) :
    row K x (y :: ys) = sign x.2 * sign y.2 * K x.1 y.1 + row K x ys := by
  simp only [row, List.map_cons, List.sum_cons]

theorem quad_cons (hs : ∀ i j, K i j = K j i) (x : X × Bool) (xs : List (X × Bool)) :
    quad K (x :: xs) = K x.1 x.1 + 2 * row K x xs + quad K xs := by
  have he (y : X × Bool) :
      row K y (x :: xs) = sign x.2 * sign y.2 * K x.1 y.1 + row K y xs := by
    rw [row_cons, hs y.1 x.1, mul_comm (sign y.2)]
  rw [quad, List.map_cons, List.sum_cons, row_cons, sign_mul_self, one_mul]
  simp only [he, List.sum_map_add]
  change _ + (row K x xs + quad K xs) = _
  ring

/-- Bilinear form between two signed lists. -/
def block (K : X → X → ℝ) (xs ys : List (X × Bool)) :=
  (xs.map fun x => row K x ys).sum

theorem block_left (K : X → X → ℝ) (xs ys zs : List (X × Bool)) :
    block K (xs ++ ys) zs = block K xs zs + block K ys zs := by
  rw [block, List.map_append, List.sum_append]
  rfl

theorem block_right (K : X → X → ℝ) (xs ys zs : List (X × Bool)) :
    block K xs (ys ++ zs) = block K xs ys + block K xs zs := by
  simp only [block, row, List.map_append, List.sum_append, List.sum_map_add]

/-- |a| copies of the given frame in the orientation prescribed by a. -/
def copies (e : X) (a : ℤ) : List (X × Bool) :=
  List.replicate a.natAbs (e, decide (0 ≤ a))

theorem signed_count (a : ℤ) : (a.natAbs : ℝ) * sign (decide (0 ≤ a)) = a := by
  by_cases h : 0 ≤ a
  · simp [sign, h, Int.cast_natAbs, abs_of_nonneg h]
  · simp [sign, h, Int.cast_natAbs, abs_of_neg (lt_of_not_ge h)]

theorem block_copies (K : X → X → ℝ) (e f : X) (a b : ℤ) :
    block K (copies e a) (copies f b) = a * (b : ℝ) * K e f := by
  simp only [block, copies, row, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  calc
    _ = ((a.natAbs : ℝ) * sign (decide (0 ≤ a))) *
        ((b.natAbs : ℝ) * sign (decide (0 ≤ b))) * K e f := by ring
    _ = _ := by rw [signed_count, signed_count]

def triple (e g₀ g₁ : X) (a b c : ℤ) :=
  copies e (-a) ++ copies g₀ b ++ copies g₁ c

@[simp] theorem triple_length (e g₀ g₁ : X) (a b c : ℤ) :
    (triple e g₀ g₁ a b c).length = a.natAbs + b.natAbs + c.natAbs := by
  simp [triple, copies, Nat.add_assoc]

theorem quad_triple (hs : ∀ i j, K i j = K j i) (hd : ∀ i j, K i i = K j j)
    (e g₀ g₁ : X) (a b c : ℤ) :
    quad K (triple e g₀ g₁ a b c) =
      markerForm (K e e) (K e g₀) (K e g₁) (K g₀ g₁) a b c := by
  change block K (triple e g₀ g₁ a b c) (triple e g₀ g₁ a b c) = _
  simp only [triple, block_left, block_right, block_copies, hd g₀ e, hd g₁ e,
    hs g₀ e, hs g₁ e, hs g₁ g₀, Int.cast_neg, markerForm]
  ring

/-- Any list-dependent lower error tending to zero suffices. The list
chosen for a fixed triple of integers is independent of the pulse scale. -/
theorem counts (K : ℕ → X → X → ℝ) (hs : ∀ n i j, K n i j = K n j i)
    (hd : ∀ n i j, K n i i = K n j j)
    (h : ∀ xs, ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ n, err n ≤ quad (K n) xs)
    (e g₀ g₁ : X) (a b c : ℤ) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ n,
      err n ≤ markerForm (K n e e) (K n e g₀) (K n e g₁) (K n g₀ g₁) a b c := by
  obtain ⟨err, he, hle⟩ := h (triple e g₀ g₁ a b c)
  exact ⟨err, he, fun n => (hle n).trans_eq (quad_triple (hs n) (hd n) _ _ _ _ _ _)⟩


/-- Convert a paired click estimate into the list lower bounds. The
length-dependent constant C and the error sequence can be chosen
separately for every finite list. -/
theorem from_clicks (K : ℕ → X → X → ℝ) (q : ℕ → ℝ) (hq : ∀ n, 0 < q n)
    (test : ∀ xs, ∃ (click η : ℕ → ℝ) (C : ℝ),
      Tendsto (fun n => η n / q n) atTop (𝓝 0) ∧
      ∀ n, 0 ≤ click n ∧ |click n - q n * quad (K n) xs| ≤ C * η n)
    (xs : List (X × Bool)) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ n, err n ≤ quad (K n) xs := by
  obtain ⟨click, η, C, ht, h⟩ := test xs
  refine ⟨fun n => (-C) * (η n / q n), by simpa using ht.const_mul (-C), fun n => ?_⟩
  dsimp only
  rw [← mul_div_assoc, div_le_iff₀ (hq n)]
  linarith only [(h n).1, (abs_le.mp (h n).2).2]

/-- Direct constructor for the empirical three-marker tests from
normalized kernels. No convergence of K(g₀,g₁) is required. -/
def pulseTests {Y Ω : Type} [Fintype Ω] (K : ℕ → Y → Ω → X → X → ℝ)
    (e : X) (g : Fin 2 → X) (mass : Y → Ω → ℝ) (signed : Y → Fin 2 → Ω → ℝ)
    (hs : ∀ n y w i j, K n y w i j = K n y w j i)
    (hd : ∀ n y w i j, K n y w i i = K n y w j j)
    (hn : ∀ n y, ∑ w, K n y w e e = 1)
    (hk : ∀ n y z, ∑ w, K n y w (g 0) (g 1) = ∑ w, K n z w (g 0) (g 1))
    (hp : ∀ y w, Tendsto (fun n => K n y w e e) atTop (𝓝 (mass y w)))
    (hm : ∀ y x w, Tendsto (fun n => K n y w e (g x)) atTop (𝓝 (signed y x w)))
    (h : ∀ y w xs, ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ n, err n ≤ quad (K n y w) xs) : PulseTests Y Ω where
  p n y w := K n y w e e
  m n y x w := K n y w e (g x)
  k n y w := K n y w (g 0) (g 1)
  mass := mass
  signed := signed
  normalized := hn
  common := hk
  diagonal := hp
  calibrated := hm
  counts y w := counts (fun n => K n y w) (fun n => hs n y w) (fun n => hd n y w)
    (h y w) e (g 0) (g 1)


section FiniteLists

variable {m : ℕ}

/-- Arbitrary finite lists of signed multiplicities, even for repeated frames. -/
def weighted (f : Fin m → X) (a : Fin m → ℤ) :=
  (List.ofFn (fun i => copies (f i) (a i))).flatten

theorem weighted_length (f : Fin m → X) (a : Fin m → ℤ) :
    (weighted f a).length = ∑ i, (a i).natAbs := by
  simp only [weighted, List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
    copies, List.length_replicate]

theorem block_flatten_left (K : X → X → ℝ) (xs : List (List (X × Bool))) (ys : List (X × Bool)) :
    block K xs.flatten ys = (xs.map fun zs => block K zs ys).sum := by
  induction xs with
  | nil => simp [block]
  | cons z xs ih => rw [List.flatten_cons, block_left, ih, List.map_cons, List.sum_cons]

theorem block_flatten_right (K : X → X → ℝ) (xs : List (X × Bool)) (ys : List (List (X × Bool))) :
    block K xs ys.flatten = (ys.map fun zs => block K xs zs).sum := by
  induction ys with
  | nil => simp [block]
  | cons z ys ih => rw [List.flatten_cons, block_right, ih, List.map_cons, List.sum_cons]

theorem quad_weighted (K : X → X → ℝ) (f : Fin m → X) (a : Fin m → ℤ) :
    quad K (weighted f a) = ∑ i, ∑ j, (a i : ℝ) * (a j : ℝ) * K (f i) (f j) := by
  change block K (weighted f a) (weighted f a) = _
  simp only [weighted, block_flatten_left, List.map_ofFn, Function.comp_apply,
    List.sum_ofFn, block_flatten_right, block_copies]
  rw [Finset.sum_comm]

/-- Clear the common denominator in a quadratic form. -/
theorem real_coefficients {F : Fin m → Fin m → ℝ}
    (h : ∀ a : Fin m → ℤ, 0 ≤ ∑ i, ∑ j, (a i : ℝ) * (a j : ℝ) * F i j)
    (x : Fin m → ℝ) : 0 ≤ ∑ i, ∑ j, x i * x j * F i j := by
  have hdr : DenseRange (fun a : Fin m → ℚ => fun i => (a i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  induction x using hdr.induction_on
  · exact isClosed_le continuous_const (by fun_prop)
  rename_i a
  let d := ∏ i, ((a i).den : ℝ)
  have hd : 0 < d := Finset.prod_pos fun i _ => by exact_mod_cast (a i).den_pos
  let z (i : Fin m) := (a i).num * ∏ j ∈ Finset.univ.erase i, ((a j).den : ℤ)
  have he (i : Fin m) : (z i : ℝ) = d * (a i : ℝ) := by
    unfold z d
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Rat.cast_def]
    push_cast
    have hi : (0 : ℝ) < (a i).den := by exact_mod_cast (a i).den_pos
    field_simp
    ring
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hd)
  refine (h z).trans_eq ?_
  simp only [he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- All finite restrictions of any pointwise kernel limit are positive.
This statement requires no equality of the diagonal entries. -/
theorem limit_psd (K : ℕ → X → X → ℝ) (hs : ∀ n i j, K n i j = K n j i)
    (h : ∀ xs, ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ n, err n ≤ quad (K n) xs)
    {k : X → X → ℝ} (hk : ∀ i j, Tendsto (fun n => K n i j) atTop (𝓝 (k i j)))
    (f : Fin m → X) : (Matrix.of fun i j => k (f i) (f j)).PosSemidef := by
  have sym (x y : X) : k x y = k y x :=
    tendsto_nhds_unique ((hk x y).congr' (Eventually.of_forall (fun n => hs n x y))) (hk y x)
  have hi (a : Fin m → ℤ) :
      0 ≤ ∑ i, ∑ j, (a i : ℝ) * (a j : ℝ) * k (f i) (f j) := by
    obtain ⟨err, he, hh⟩ := h (weighted f a)
    have ht := tendsto_finset_sum Finset.univ fun i _ =>
      tendsto_finset_sum Finset.univ fun j _ =>
        (hk (f i) (f j)).const_mul ((a i : ℝ) * (a j : ℝ))
    exact le_of_tendsto_of_tendsto he ht (Eventually.of_forall fun n =>
      (hh n).trans_eq (quad_weighted (K n) f a))
  constructor
  · ext i j
    simpa using sym (f j) (f i)
  intro x
  refine (real_coefficients hi x).trans_eq ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end FiniteLists


/-- Testing the two relative orientations gives uniform entry bounds
on the whole sequence. The error may depend on the pair of frames. -/
theorem entry_bounds (K : ℕ → X → X → ℝ) (hs : ∀ n i j, K n i j = K n j i)
    (hd : ∀ n i j, K n i i = K n j j) (hu : ∀ n i, K n i i ≤ 1)
    (h : ∀ xs, ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ n, err n ≤ quad (K n) xs)
    (i j : X) : ∃ l u : ℝ, ∀ n, K n i j ∈ Set.Icc l u := by
  obtain ⟨e, he, le⟩ := counts K hs hd h i i j 0 1 1
  obtain ⟨f, hf, lf⟩ := counts K hs hd h i i j 0 1 (-1)
  obtain ⟨a, ha⟩ := he.bddBelow_range
  obtain ⟨b, hb⟩ := hf.bddBelow_range
  refine ⟨a / 2 - 1, 1 - b / 2, fun n => ?_⟩
  have h₀ := ha (Set.mem_range_self n)
  have h₁ := hb (Set.mem_range_self n)
  have h₂ := le n
  have h₃ := lf n
  norm_num [markerForm] at h₂ h₃
  constructor <;> linarith only [h₀, h₁, h₂, h₃, hu n i]

/-- §8. Countably many frames share one common subsequence and positive
kernels for every remote setting and outcome. No convergence of entries
is assumed. Both the aggregate and the diagonal identities pass to the
subsequence. -/
theorem extract {G Y Ω : Type} [Countable G] [Countable Y] [Fintype Ω]
    (K : ℕ → Y → Ω → G → G → ℝ)
    (hs : ∀ n y w i j, K n y w i j = K n y w j i)
    (hd : ∀ n y w i j, K n y w i i = K n y w j j)
    (hp : ∀ n y w i, 0 ≤ K n y w i i)
    (hn : ∀ n y i, ∑ w, K n y w i i = 1)
    (hk : ∀ n y z i j, ∑ w, K n y w i j = ∑ w, K n z w i j)
    (h : ∀ y w xs, ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ n, err n ≤ quad (K n y w) xs) :
    ∃ (P : ProbeKernels G Y Ω) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ y w i j, Tendsto (fun n => K (φ n) y w i j) atTop (𝓝 (P.K y w i j)) := by
  have hu (n : ℕ) (y : Y) (w : Ω) (i : G) : K n y w i i ≤ 1 := by
    rw [← hn n y i]
    exact Finset.single_le_sum (f := fun b => K n y b i i) (fun b _ => hp n y b i)
      (Finset.mem_univ w)
  choose lo hi hm using fun y w => entry_bounds (fun n => K n y w)
    (fun n => hs n y w) (fun n => hd n y w) (fun n => hu n y w) (h y w)
  have hbox (n : ℕ) : K n ∈ Set.Icc lo hi := by
    exact ⟨fun y w i j => (hm y w i j n).1, fun y w i j => (hm y w i j n).2⟩
  obtain ⟨k, _, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq hbox
  have he (y : Y) (w : Ω) (i j : G) :
      Tendsto (fun n => K (φ n) y w i j) atTop (𝓝 (k y w i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht y) w) i) j
  have hsum y i j := tendsto_finset_sum Finset.univ fun w _ => he y w i j
  refine ⟨⟨k, ?_, ?_, ?_, ?_⟩, φ, hφ, he⟩
  · intro y w n f
    apply limit_psd (fun m => K (φ m) y w) (fun m => hs (φ m) y w) _ (he y w) f
    intro xs
    obtain ⟨err, ht', hle⟩ := h y w xs
    exact ⟨err ∘ φ, ht'.comp hφ.tendsto_atTop, fun m => hle (φ m)⟩
  · exact fun y w i j => tendsto_nhds_unique
      ((he y w i i).congr' (Eventually.of_forall fun n => hd (φ n) y w i j)) (he y w j j)
  · intro y i
    have h₀ := hsum y i i
    simp only [hn] at h₀
    exact tendsto_nhds_unique h₀ tendsto_const_nhds
  · intro y z i j
    exact tendsto_nhds_unique ((hsum y i j).congr'
      (Eventually.of_forall fun n => hk (φ n) y z i j)) (hsum z i j)


/-- On a marker group the same subsequence preserves left translation
and all binary calibrations. The minus input is the normalized opposed
comparison (K(e,e)−K(e,gₓ))/2. -/
theorem extract_calibrated {G Y Ω A : Type} [Group G] [Countable G] [Countable Y] [Fintype Ω]
    (K : ℕ → Y → Ω → G → G → ℝ)
    (hs : ∀ n y w i j, K n y w i j = K n y w j i)
    (hd : ∀ n y w i j, K n y w i i = K n y w j j)
    (hp : ∀ n y w i, 0 ≤ K n y w i i)
    (hn : ∀ n y i, ∑ w, K n y w i i = 1)
    (hk : ∀ n y z i j, ∑ w, K n y w i j = ∑ w, K n z w i j)
    (hl : ∀ n y w a i j, K n y w (a*i) (a*j) = K n y w i j)
    (h : ∀ y w xs, ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ n, err n ≤ quad (K n y w) xs)
    (g : A → G) (mass : Y → Ω → ℝ) (minus : A → Y → Ω → ℝ)
    (hm : ∀ y w, Tendsto (fun n => K n y w 1 1) atTop (𝓝 (mass y w)))
    (hdist : ∀ x y w, Tendsto (fun n => (K n y w 1 1 - K n y w 1 (g x)) / 2)
      atTop (𝓝 (minus x y w))) :
    ∃ P : ProbeKernels G Y Ω,
      (∀ y w a i j, P.K y w (a*i) (a*j) = P.K y w i j) ∧
      (∀ y w, P.K y w 1 1 = mass y w) ∧
      ∀ x y w, (P.K y w 1 1 - P.K y w 1 (g x)) / 2 = minus x y w := by
  obtain ⟨P, φ, hφ, ht⟩ := extract K hs hd hp hn hk h
  refine ⟨P, ?_, ?_, ?_⟩
  · intro y w a i j
    exact tendsto_nhds_unique ((ht y w (a*i) (a*j)).congr'
      (Eventually.of_forall fun n => hl (φ n) y w a i j)) (ht y w i j)
  · exact fun y w => tendsto_nhds_unique (ht y w 1 1) ((hm y w).comp hφ.tendsto_atTop)
  · intro x y w
    exact tendsto_nhds_unique (((ht y w 1 1).sub (ht y w 1 (g x))).div_const 2)
      ((hdist x y w).comp hφ.tendsto_atTop)

end Distinctions.Probe.Counts
