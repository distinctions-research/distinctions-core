module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Recursion C11 — from three probabilities to a finite-run drift bound

Arithmetic and finite sums for sections 04–08 of A second life for a record.
The operator decomposition, identification of masses, and passage to conditional
expectations are inputs. See Spreading.md for the precise interface.
-/

namespace Distinctions.Recursion.C11

/-- The three squared sines in a two-qubit gate's canonical coordinates. -/
structure Gate where
  x : ℝ
  y : ℝ
  z : ℝ
  x0 : 0 ≤ x
  x1 : x ≤ 1
  y0 : 0 ≤ y
  y1 : y ≤ 1
  z0 : 0 ≤ z
  z1 : z ≤ 1

def diff (x y : ℝ) : ℝ := x * (1 - y) + (1 - x) * y

def mass (x y z : ℝ) : ℝ := x*y + y*z + z*x

/-- The two single-site masses and the total mixed-site mass. -/
def Gate.stay (g : Gate) : ℝ := mass (1-g.x) (1-g.y) (1-g.z)
def Gate.move (g : Gate) : ℝ := mass g.x g.y g.z
def Gate.s (g : Gate) : ℝ := diff g.y g.z + diff g.z g.x + diff g.x g.y

theorem diff_nonneg {x y : ℝ} (hx : 0 ≤ x) (hX : x ≤ 1)
    (hy : 0 ≤ y) (hY : y ≤ 1) : 0 ≤ diff x y :=
  add_nonneg (mul_nonneg hx (sub_nonneg.mpr hY)) (mul_nonneg (sub_nonneg.mpr hX) hy)

theorem diff_triangle {x y z : ℝ} (hx : 0 ≤ x) (hX : x ≤ 1)
    (hy : 0 ≤ y) (hY : y ≤ 1) (hz : 0 ≤ z) (hZ : z ≤ 1) :
    diff y z ≤ diff z x + diff x y := by
  have ha := mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hY)) (sub_nonneg.mpr hZ)
  have hb := mul_nonneg (mul_nonneg (sub_nonneg.mpr hX) hy) hz
  unfold diff
  linarith only [ha, hb]

theorem Gate.range_s (g : Gate) : 0 ≤ g.s ∧ g.s ≤ 2 := by
  constructor
  · exact add_nonneg (add_nonneg (diff_nonneg g.y0 g.y1 g.z0 g.z1)
      (diff_nonneg g.z0 g.z1 g.x0 g.x1)) (diff_nonneg g.x0 g.x1 g.y0 g.y1)
  · have ha := mul_nonneg (mul_nonneg g.x0 g.y0) g.z0
    have hb := mul_nonneg (mul_nonneg (sub_nonneg.mpr g.x1) (sub_nonneg.mpr g.y1))
      (sub_nonneg.mpr g.z1)
    unfold s diff
    linarith only [ha, hb]

theorem Gate.axes (g : Gate) :
    diff g.y g.z ≤ g.s/2 ∧ diff g.z g.x ≤ g.s/2 ∧ diff g.x g.y ≤ g.s/2 := by
  unfold s
  have ha := diff_triangle g.x0 g.x1 g.y0 g.y1 g.z0 g.z1
  have hb := diff_triangle g.y0 g.y1 g.z0 g.z1 g.x0 g.x1
  have hc := diff_triangle g.z0 g.z1 g.x0 g.x1 g.y0 g.y1
  exact ⟨by linarith, by linarith, by linarith⟩

theorem Gate.split (g : Gate) : g.stay + g.move + g.s = 3 := by
  unfold stay move s diff mass
  ring

theorem small_mass {x y z : ℝ} (h0 : 0 ≤ x+y+z) (h1 : x+y+z ≤ 3/2) :
    mass x y z ≤ (x+y+z)/2 := by
  have ht := mul_nonneg h0 (sub_nonneg.mpr h1)
  unfold mass
  linarith only [ht, sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (z-x)]

theorem Gate.major_site (g : Gate) :
    3-3*g.s/2 ≤ max g.stay g.move := by
  have hs := g.split
  apply le_max_iff.mpr
  rcases le_total (g.x+g.y+g.z) (3/2) with h | h
  · left
    have h0 := add_nonneg (add_nonneg g.x0 g.y0) g.z0
    have ht := small_mass h0 h
    unfold stay move s diff mass at *
    linarith
  · right
    have h0 := add_nonneg (add_nonneg (sub_nonneg.mpr g.x1) (sub_nonneg.mpr g.y1))
      (sub_nonneg.mpr g.z1)
    have ht := small_mass h0 (by linarith)
    unfold stay move s diff mass at *
    linarith

/-- Projection and norm inequalities obtained by undoing the successful gate.
The variables are joint norms for the triple of Pauli images. -/
structure Recovery (g : Gate) (δ ε : ℝ) where
  kept : ℝ
  lost : ℝ
  projection : kept^2 ≤ 3 - max g.stay g.move
  error : lost^2 ≤ 3*ε
  deficit : Real.sqrt (3*δ) ≤ kept + lost

theorem Recovery.strength {g : Gate} {δ ε : ℝ} (r : Recovery g δ ε)
    (he : 0 ≤ ε) (heδ : ε ≤ δ) :
    2*(Real.sqrt δ - Real.sqrt ε)^2 ≤ g.s := by
  have h0 := g.range_s.1
  have hk : r.kept ≤ Real.sqrt (3*g.s/2) := by
    have h := Real.sq_sqrt (show 0 ≤ 3*g.s/2 by positivity)
    nlinarith only [h, r.projection, g.major_site, Real.sqrt_nonneg (3*g.s/2)]
  have hl : r.lost ≤ Real.sqrt (3*ε) := by
    have h := Real.sq_sqrt (show 0 ≤ 3*ε by positivity)
    nlinarith only [h, r.error, Real.sqrt_nonneg (3*ε)]
  have ht : Real.sqrt (3*δ) ≤ Real.sqrt (3*g.s/2) + Real.sqrt (3*ε) :=
    r.deficit.trans (add_le_add hk hl)
  rw [show 3*g.s/2 = 3*(g.s/2) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3), ← mul_add] at ht
  have h := le_of_mul_le_mul_left ht (by positivity : (0:ℝ) < Real.sqrt 3)
  have hd : 0 ≤ Real.sqrt δ - Real.sqrt ε := sub_nonneg.mpr (Real.sqrt_le_sqrt heδ)
  have hsq := mul_self_le_mul_self hd (show Real.sqrt δ - Real.sqrt ε ≤ Real.sqrt (g.s/2)
    by linarith only [h])
  linarith only [hsq, Real.sq_sqrt (show 0 ≤ g.s/2 by positivity)]

theorem Recovery.threshold {g : Gate} {δ ε : ℝ} (r : Recovery g δ ε)
    (he : 0 ≤ ε) (heδ : ε ≤ δ/4) : δ/2 ≤ g.s := by
  have hd : 0 ≤ δ := by linarith
  have hs := r.strength he (by linarith)
  have ha : Real.sqrt ε ≤ Real.sqrt δ / 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by linarith only [Real.sq_sqrt hd, heδ]⟩
  have hb := mul_self_le_mul_self (by positivity : 0 ≤ Real.sqrt δ / 2)
    (show Real.sqrt δ / 2 ≤ Real.sqrt δ - Real.sqrt ε by linarith only [ha])
  linarith only [hs, hb, Real.sq_sqrt hd]

/-- The additive loss of nearest orthonormalization for each singular value. -/
theorem polar_loss {x : ℝ} (hx : 0 ≤ x) (hX : x ≤ 1) :
    (1-x)^2 ≤ 1-x^2 := by
  linarith only [mul_nonneg hx (sub_nonneg.mpr hX)]

/-- The crossing gate's spreading matrix is read in the first gate's axis
basis. Only its nonnegative diagonal and its trace are used. -/
structure Spread (w : Gate) where
  a : ℝ
  b : ℝ
  c : ℝ
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  c0 : 0 ≤ c
  trace_eq : a+b+c = w.s

def contract (g : Gate) {w : Gate} (d : Spread w) : ℝ :=
  (g.s - diff g.y g.z)*d.a + (g.s - diff g.z g.x)*d.b + (g.s - diff g.x g.y)*d.c

theorem contract_lower (g : Gate) {w : Gate} (d : Spread w) :
    g.s*w.s/2 ≤ contract g d := by
  obtain ⟨ha, hb, hc⟩ := g.axes
  unfold contract
  rw [← d.trace_eq]
  linarith only [mul_le_mul_of_nonneg_right ha d.a0, mul_le_mul_of_nonneg_right hb d.b0,
    mul_le_mul_of_nonneg_right hc d.c0]

/-- An actual triple of norm m remains after subtracting a perturbation of
norm at most √(12ε) from the ideal triple. -/
theorem crossing {g w : Gate} {δ ε m : ℝ} (r : Recovery g δ ε) (d : Spread w)
    (hδ : 0 < δ) (hδ' : δ ≤ 2/3) (he : 0 ≤ ε) (ht : ε ≤ δ^2/384)
    (hw : δ/2 ≤ w.s) (hm : Real.sqrt (contract g d) ≤ m + Real.sqrt (12*ε)) :
    δ^2/32 ≤ m^2 := by
  have ha := r.threshold he (by nlinarith)
  have hb := mul_le_mul ha hw (by positivity) g.range_s.1
  have hc : δ^2/8 ≤ contract g d := by linarith only [hb, contract_lower g d]
  have hx : 2 * Real.sqrt (δ^2/32) ≤ Real.sqrt (contract g d) := by
    apply (Real.le_sqrt (by positivity) (by nlinarith only [hc, sq_nonneg δ])).mpr
    linarith only [Real.sq_sqrt (show 0 ≤ δ^2/32 by positivity), hc]
  have hy := Real.sqrt_le_sqrt (show 12*ε ≤ δ^2/32 by linarith only [ht])
  have hz : Real.sqrt (δ^2/32) ≤ m := by linarith only [hx, hy, hm]
  exact (Real.sqrt_le_iff.mp hz).2


/-- Distinct witnesses would require thirty orthonormal vectors to fit into
the projected dimension 27, even after allowing both leakage estimates. -/
theorem overlap_excluded {ε u v p q : ℝ} (he : ε < 1/28)
    (hu : u ≤ 6*ε) (hv : v ≤ 6*ε) (hp : p ≤ 6*u) (hq : q ≤ 6*v) :
    27 < 30 - (u+v+p+q) := by linarith

theorem shared_excluded {δ ε x : ℝ} (he : 2*ε < δ) (hx : 1-2*ε ≤ x) :
    1-δ < x := by linarith

/-! ## Threshold crossing and incidence accounting -/

/-- Fix a spectator string. k counts its nonidentity axes. The pair has
nonidentity weight u on one site or v on both. Identity on the pair is
unchanged and cancels from the drift. -/
def high (k : ℕ) (u v : ℝ) : ℝ :=
  if k = 0 then 0 else if k = 1 then v else u+v

def triple (k : ℕ) (v : ℝ) : ℝ := if k = 1 then v else 0

theorem spectator_balance (k : ℕ) {u v u' v' : ℝ} (h : u+v = u'+v') :
    high k u' v' - high k u v = triple k v' - triple k v := by
  by_cases h0 : k = 0
  · simp [high, triple, h0]
  by_cases h1 : k = 1
  · simp [high, triple, h1]
  simp [high, triple, h0, h1, h]

theorem edge_balance {ι : Type*} (I : Finset ι) (k : ι → ℕ) (u v u' v' : ι → ℝ)
    (h : ∀ i ∈ I, u i + v i = u' i + v' i) :
    (∑ i ∈ I, high (k i) (u' i) (v' i)) - (∑ i ∈ I, high (k i) (u i) (v i)) =
    (∑ i ∈ I, triple (k i) (v' i)) - (∑ i ∈ I, triple (k i) (v i)) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i hi => spectator_balance (k i) (h i hi))

/-- Arbitrary repeated triples, each carrying its own real weight. In the
application each index names a Pauli coefficient of a witness job on a
support of size three. All unordered proposals are counted once. -/
theorem incidence {ι V : Type*} [DecidableEq V] (I : Finset ι) (sites : Finset V)
    (S : ι → Finset V) (w : ι → ℝ)
    (hs : ∀ i ∈ I, S i ⊆ sites) (hc : ∀ i ∈ I, (S i).card = 3) :
    (∑ e ∈ sites.powersetCard 2, ∑ i ∈ I, if e ∈ (S i).powersetCard 2 then w i else 0)
      = 3 * ∑ i ∈ I, w i := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hb : (S i).powersetCard 2 ⊆ sites.powersetCard 2 := by
    intro e he
    obtain ⟨he', he''⟩ := Finset.mem_powersetCard.mp he
    exact Finset.mem_powersetCard.mpr ⟨he'.trans (hs i hi), he''⟩
  rw [Finset.sum_ite_mem (sites.powersetCard 2) ((S i).powersetCard 2) (fun _ => w i),
      Finset.inter_eq_right.mpr hb, Finset.sum_const, Finset.card_powersetCard, hc i hi]
  norm_num [Nat.choose_two_right]

/-- Summing the edge drift at a uniform proposal. The increment is the
conditional mean, already averaged over the pair's gate law. -/
theorem uniform_proposal {ι : Type*} (edges : Finset ι) (A B D : ι → ℝ)
    (hM : 0 < (edges.card : ℝ)) (hd : ∀ e ∈ edges, D e = A e - B e) :
    (edges.card : ℝ) * ((∑ e ∈ edges, D e) / (edges.card : ℝ)) =
    (∑ e ∈ edges, A e) - (∑ e ∈ edges, B e) := by
  rw [mul_div_cancel₀ _ hM.ne', ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl hd

/-! ## Summing across a run

All lower-case functions below denote *expectations* at a fixed proposal
index. a and b are sums over all proposed edges, z is the current high mass,
and g is the number of eligible edges. N and M are real counts to avoid
casts throughout. q is normalized mean throughput. -/

/-- A generic finite-horizon expectation identity, retaining the signed
boundary contribution. -/
theorem drift_sum (T : ℕ) (M : ℝ) (z a b : ℕ → ℝ)
    (hd : ∀ t < T, M * (z (t+1) - z t) = a t - b t) :
    (∑ t ∈ Finset.range T, a t) = (∑ t ∈ Finset.range T, b t) + M * (z T - z 0) := by
  have h : (∑ t ∈ Finset.range T, M * (z (t+1) - z t)) =
      ∑ t ∈ Finset.range T, (a t - b t) :=
    Finset.sum_congr rfl (fun t ht => hd t (Finset.mem_range.mp ht))
  rw [← Finset.mul_sum, Finset.sum_range_sub, Finset.sum_sub_distrib] at h
  linarith only [h]

theorem eligible_mass {N ε g z b : ℝ} (he : 0 ≤ ε) (hg : 2*g ≤ N)
    (hz : z ≤ 3*(N-2*g) + 6*g*ε) (hb : b ≤ 3*z) :
    b ≤ 9*N*(1+ε) - 18*g := by
  linarith only [hz, hb, mul_le_mul_of_nonneg_right hg he]

/-- One set of expected values and scalar conditions supplied by the
physical model. The event 'recovery' is contained in 'eligible'. -/
structure Run (T : ℕ) (N M ε q : ℝ) where
  z : ℕ → ℝ
  a : ℕ → ℝ
  b : ℕ → ℝ
  g : ℕ → ℝ
  drift : ∀ t < T, M * (z (t+1) - z t) = a t - b t
  incidence_le : ∀ t < T, b t ≤ 3*z t
  matching : ∀ t < T, 2*g t ≤ N
  leak : ∀ t < T, z t ≤ 3*(N-2*g t) + 6*g t*ε
  throughput : (T : ℝ)*N*q ≤ 2*∑ t ∈ Finset.range T, g t

variable {T : ℕ} {N M ε q : ℝ}

/-- Signed transient term, with no stationarity assumption. -/
theorem Run.budget (r : Run T N M ε q) (he : 0 ≤ ε) :
    (∑ t ∈ Finset.range T, r.a t) ≤ (T : ℝ)*9*N*(1-q+ε) + M*(r.z T-r.z 0) := by
  have h : (∑ t ∈ Finset.range T, r.b t) ≤
      ∑ t ∈ Finset.range T, (9*N*(1+ε) - 18*r.g t) := by
    refine Finset.sum_le_sum ?_
    intro t hi
    have ht := Finset.mem_range.mp hi
    exact eligible_mass he (r.matching t ht) (r.leak t ht) (r.incidence_le t ht)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range,
      ← Finset.mul_sum] at h
  rw [drift_sum T M r.z r.a r.b r.drift]
  linarith only [h, r.throughput]

theorem Run.finite_bound (r : Run T N M ε q) (he : 0 ≤ ε)
    (ht : 0 < (T : ℝ)) (hm : 0 ≤ M) (hz : 0 ≤ r.z 0) (hz' : r.z T ≤ 3*N) :
    (∑ t ∈ Finset.range T, r.a t) / (T : ℝ) ≤ 9*N*(1-q+ε) + 3*N*M/(T : ℝ) := by
  apply (div_le_iff₀ ht).mpr
  rw [add_mul, div_mul_cancel₀ _ ht.ne']
  have h := mul_le_mul_of_nonneg_left (show r.z T - r.z 0 ≤ 3*N by linarith) hm
  linarith only [r.budget he, h]

theorem Run.stationary_bound (r : Run T N M ε q) (he : 0 ≤ ε)
    (ht : 0 < (T : ℝ)) (hz : r.z T = r.z 0) :
    (∑ t ∈ Finset.range T, r.a t) / (T : ℝ) ≤ 9*N*(1-q+ε) := by
  apply (div_le_iff₀ ht).mpr
  have h := r.budget he
  rw [hz, sub_self, mul_zero] at h
  linarith only [h]


/-! ## The graph threshold in section 08 -/

/-- For any finite gate law, a crossing edge flagged strong contributes at
least δ²/64 in expectation. f is the actual mass on that edge, including
any contributions beyond the three sites used by the local witness. -/
theorem flagged_edge {ι : Type*} (I : Finset ι) (p m f : ι → ℝ)
    {g : Gate} {δ : ℝ} (r : Recovery g δ ε) (w : ι → Gate) (d : ∀ i, Spread (w i))
    (hδ : 0 < δ) (hδ' : δ ≤ 2/3) (he : 0 ≤ ε) (ht : ε ≤ δ^2/384)
    (hp : ∀ i ∈ I, 0 ≤ p i)
    (hm : ∀ i ∈ I, Real.sqrt (contract g (d i)) ≤ m i + Real.sqrt (12*ε))
    (hf : ∀ i ∈ I, (m i)^2 ≤ f i)
    (hw : 1/2 ≤ ∑ i ∈ I, if δ/2 ≤ (w i).s then p i else 0) :
    δ^2/64 ≤ ∑ i ∈ I, p i * f i := by
  have h : (∑ i ∈ I, if δ/2 ≤ (w i).s then p i else 0) * (δ^2/32) ≤
      ∑ i ∈ I, p i * f i := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro i hi
    split
    · next hs =>
      exact mul_le_mul_of_nonneg_left
        ((crossing r (d i) hδ hδ' he ht hs (hm i hi)).trans (hf i hi)) (hp i hi)
    · rw [zero_mul]
      exact mul_nonneg (hp i hi) ((sq_nonneg _).trans (hf i hi))
  linarith only [h, mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ δ^2/32)]

/-- Expected missing eligible edges. success t sums the per-edge recovery
probabilities before the division by the number of proposals. -/
theorem Run.missing_bound (r : Run T N M ε q) (ht : 0 < (T : ℝ))
    (success missing : ℕ → ℝ)
    (hs : (T : ℝ)*N*q = 2 * ∑ t ∈ Finset.range T, success t)
    (hm : ∀ t < T, success t ≤ r.g t - missing t / 2) :
    (∑ t ∈ Finset.range T, missing t) / (T : ℝ) ≤ N*(1-q) := by
  have h : (∑ t ∈ Finset.range T, missing t) ≤
      ∑ t ∈ Finset.range T, (N - 2 * success t) := by
    refine Finset.sum_le_sum ?_
    intro t hi
    have hi' := Finset.mem_range.mp hi
    linarith only [r.matching t hi', hm t hi']
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range,
      ← Finset.mul_sum] at h
  apply (div_le_iff₀ ht).mpr
  linarith only [h, hs]

/-- For any drift budget, including the stationary and finite budgets above,
bound the time-averaged expected number of flagged cross-pair edges. -/
theorem Run.extra_bound (r : Run T N M ε q) (ht : 0 < (T : ℝ))
    {δ B : ℝ} (hd : 0 < δ) (extra : ℕ → ℝ)
    (hc : ∀ t < T, δ^2/64 * extra t ≤ r.a t)
    (hb : (∑ t ∈ Finset.range T, r.a t) / (T : ℝ) ≤ B) :
    (∑ t ∈ Finset.range T, extra t) / (T : ℝ) ≤ 64*B/δ^2 := by
  have h : (∑ t ∈ Finset.range T, δ^2/64 * extra t) ≤ ∑ t ∈ Finset.range T, r.a t :=
    Finset.sum_le_sum (fun t hi => hc t (Finset.mem_range.mp hi))
  rw [← Finset.mul_sum] at h
  apply (div_le_iff₀ ht).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < δ^2)).mpr
  linarith only [h, (div_le_iff₀ ht).mp hb]

/-! ## A saturated instance of the scalar estimates -/

def oneAxis : Gate := ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, by norm_num,
  le_rfl, by norm_num⟩

def diagonal : Spread oneAxis :=
  ⟨0, 1, 1, le_rfl, by norm_num, by norm_num, by norm_num [oneAxis, Gate.s, diff]⟩

theorem attainable :
    Nonempty (Recovery oneAxis (2/3) 0) ∧ oneAxis.s = 2 ∧
    contract oneAxis diagonal = oneAxis.s * oneAxis.s / 2 := by
  constructor
  · refine ⟨⟨Real.sqrt 2, 0, ?_, ?_, ?_⟩⟩
    · norm_num [oneAxis, Gate.stay, Gate.move, mass, Real.sq_sqrt]
    · norm_num
    · norm_num
  · norm_num [oneAxis, Gate.s, diff, contract, diagonal]

/-! ## Finite histories

This section derives the expected Run conditions from finite snapshots.
A common history type suffices by padding with zero masses. Only the first
moment of the next state is required. No independence between steps is used.
-/

structure Law (H : Type*) where
  support : Finset H
  p : H → ℝ
  nonneg : ∀ h ∈ support, 0 ≤ p h
  total : ∑ h ∈ support, p h = 1

variable {H : Type*}

def Law.mean (μ : Law H) (f : H → ℝ) : ℝ := ∑ h ∈ μ.support, μ.p h * f h

theorem Law.const (μ : Law H) (a : ℝ) : μ.mean (fun _ => a) = a := by
  unfold mean
  rw [← Finset.sum_mul, μ.total, one_mul]

theorem Law.linear (μ : Law H) (f g : H → ℝ) (a b : ℝ) :
    μ.mean (fun h => a * f h + b * g h) = a * μ.mean f + b * μ.mean g := by
  unfold mean
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem Law.mono (μ : Law H) {f g : H → ℝ} (hfg : ∀ h ∈ μ.support, f h ≤ g h) :
    μ.mean f ≤ μ.mean g :=
  Finset.sum_le_sum (fun h hh => mul_le_mul_of_nonneg_left (hfg h hh) (μ.nonneg h hh))

/-- i counts proposals. A and B already sum the edge masses for the given
snapshot, with A averaged over its gate law. next is the conditional mean
of Z after one uniform proposal. S sums recovery probabilities over edges. -/
structure Histories (H : Type*) (T : ℕ) (N M ε q : ℝ) where
  law : ℕ → Law H
  Z : ℕ → H → ℝ
  A : ℕ → H → ℝ
  B : ℕ → H → ℝ
  G : ℕ → H → ℝ
  S : ℕ → H → ℝ
  nextZ : ℕ → H → ℝ
  tower : ∀ i < T, (law (i+1)).mean (Z (i+1)) = (law i).mean (nextZ i)
  step : ∀ i < T, ∀ h ∈ (law i).support,
    M*(nextZ i h - Z i h) = A i h - B i h
  repair : ∀ i < T, ∀ h ∈ (law i).support, B i h ≤ 3*Z i h
  slots : ∀ i < T, ∀ h ∈ (law i).support, 2*G i h ≤ N
  leakage : ∀ i < T, ∀ h ∈ (law i).support, Z i h ≤ 3*(N-2*G i h) + 6*G i h*ε
  possible : ∀ i < T, ∀ h ∈ (law i).support, S i h ≤ G i h
  score : (T : ℝ)*N*q = 2 * ∑ i ∈ Finset.range T, (law i).mean (S i)

/-- Construct all expected run conditions, including the drift equality. -/
def Histories.run (x : Histories H T N M ε q) : Run T N M ε q where
  z i := (x.law i).mean (x.Z i)
  a i := (x.law i).mean (x.A i)
  b i := (x.law i).mean (x.B i)
  g i := (x.law i).mean (x.G i)
  drift := by
    intro i hi
    rw [x.tower i hi]
    have heq : (x.law i).mean (fun h => M*x.nextZ i h + (-M)*x.Z i h) =
        (x.law i).mean (fun h => 1*x.A i h + (-1)*x.B i h) := by
      unfold Law.mean
      refine Finset.sum_congr rfl ?_
      intro h hh
      exact congrArg ((x.law i).p h * ·) (by linarith only [x.step i hi h hh])
    rw [Law.linear, Law.linear] at heq
    linarith only [heq]
  incidence_le := by
    intro i hi
    have hs : (x.law i).mean (x.B i) ≤
        (x.law i).mean (fun h => 3*x.Z i h + 0*x.Z i h) := by
      apply Law.mono
      intro h hh
      linarith only [x.repair i hi h hh]
    rw [Law.linear] at hs
    linarith only [hs]
  matching := by
    intro i hi
    have hs : (x.law i).mean (fun h => 2*x.G i h + 0*x.G i h) ≤
        (x.law i).mean (fun _ => N) := by
      apply Law.mono
      intro h hh
      linarith only [x.slots i hi h hh]
    rw [Law.linear, Law.const] at hs
    linarith only [hs]
  leak := by
    intro i hi
    have hs : (x.law i).mean (x.Z i) ≤
        (x.law i).mean (fun h => 3*N + (6*ε-6)*x.G i h) := by
      apply Law.mono
      intro h hh
      linarith only [x.leakage i hi h hh]
    rw [Law.linear _ (fun _ => N) (x.G i) 3 (6*ε-6), Law.const] at hs
    linarith only [hs]
  throughput := by
    rw [x.score]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum (fun i hi =>
      (x.law i).mono (x.possible i (Finset.mem_range.mp hi)))

theorem Histories.bound (x : Histories H T N M ε q) (he : 0 ≤ ε)
    (ht : 0 < (T : ℝ)) (hm : 0 ≤ M)
    (hz : ∀ h ∈ (x.law 0).support, 0 ≤ x.Z 0 h)
    (hz' : ∀ h ∈ (x.law T).support, x.Z T h ≤ 3*N) :
    (∑ i ∈ Finset.range T, (x.law i).mean (x.A i)) / (T : ℝ)
      ≤ 9*N*(1-q+ε) + 3*N*M/(T : ℝ) := by
  apply x.run.finite_bound he ht hm
  · change 0 ≤ (x.law 0).mean (x.Z 0)
    exact ((x.law 0).const 0).symm.le.trans ((x.law 0).mono hz)
  · change (x.law T).mean (x.Z T) ≤ 3*N
    exact ((x.law T).mono (g := fun _ => 3*N) hz').trans ((x.law T).const (3*N)).le

#print axioms diff_nonneg
#print axioms diff_triangle
#print axioms Gate.range_s
#print axioms Gate.axes
#print axioms Gate.split
#print axioms small_mass
#print axioms Gate.major_site
#print axioms Recovery.strength
#print axioms Recovery.threshold
#print axioms polar_loss
#print axioms contract_lower
#print axioms crossing
#print axioms overlap_excluded
#print axioms shared_excluded
#print axioms spectator_balance
#print axioms edge_balance
#print axioms incidence
#print axioms uniform_proposal
#print axioms drift_sum
#print axioms eligible_mass
#print axioms Run.budget
#print axioms Run.finite_bound
#print axioms Run.stationary_bound
#print axioms flagged_edge
#print axioms Run.missing_bound
#print axioms Run.extra_bound
#print axioms attainable
#print axioms Law.const
#print axioms Law.linear
#print axioms Law.mono
#print axioms Histories.run
#print axioms Histories.bound

end Distinctions.Recursion.C11
