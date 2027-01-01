module

public import Distinctions.Physics.Inventory

@[expose] public section

/-!
# From block inventories to one total inventory

`draw` integrates a function of n independent block outcomes. We test the
ordered product against any vector predicted from the list of inventories.
This avoids assuming that the coarser conditional mean factors as a product.
-/

noncomputable section
namespace Distinctions.FiniteGroupAvg
open Finset FiniteProbInfo
open scoped RealInnerProductSpace
variable {Ω Γ E G : Type} [Fintype Ω] [Fintype Γ] [DecidableEq Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G] [Fintype (commutator G)]
  {P : Law Ω} {obs : Ω → Γ} {R : G →* Module.End ℝ E}
  {g : Ω → G} {M : Γ → Module.End ℝ E}

omit [Fintype Ω] [Fintype Γ] [DecidableEq Γ] [Fintype (commutator G)] in
/-- Build a witness in the sample space from the combinatorial length lemma. -/
theorem witness_of_full_support {A : Type} (letter : A → G) {B : ℕ}
    (hB : ∀ k : commutator G, ∃ l r : List A, l.length = B ∧ r.length = B ∧
      l.Perm r ∧ product letter l = product letter r * k.val)
    (word : Ω → List A) (full : ∀ w : List A, w.length = B → ∃ i, word i = w)
    (same : ∀ i j, (word i).Perm (word j) → obs i = obs j) :
    ∀ k : commutator G, ∃ i j, obs i = obs j ∧
      product letter (word i) = product letter (word j) * k.val := by
  intro k
  obtain ⟨l, r, hl, hr, hp, he⟩ := hB k
  obtain ⟨i, hi⟩ := full l hl
  obtain ⟨j, hj⟩ := full r hr
  exact ⟨i, j, same i j (by rwa [hi, hj]), by rwa [hi, hj]⟩

def draw (P : Law Ω) : ℕ → (List Ω → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => P.mean fun i => draw P n fun l => f (i :: l)

private theorem interchange {T : Type} [Fintype T] (Q : Law T) (n : ℕ) (f : T → List Ω → ℝ) :
    Q.mean (fun i => draw P n (f i)) = draw P n (fun l => Q.mean fun i => f i l) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [draw, Law.mean]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have e := ih (fun i l => f i (j::l))
    unfold Law.mean at e
    rw [← e, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

def score (x y : E) := 2 * ⟪x, y⟫ - ‖y‖^2

omit [Fintype (commutator G)] in
private theorem replace_one (h : Block R P obs g M) (v : E)
    (T : Module.End ℝ E) (Y : Γ → E) :
    P.mean (fun i => score (T (R (g i) v)) (Y (obs i))) =
      P.mean (fun i => score (T (M (obs i) v)) (Y (obs i))) := by
  have ho : ∑ i, P.mass i * ⟪T (R (g i) v - M (obs i) v), Y (obs i)⟫ = 0 := by
    rw [← sum_fiberwise univ obs]
    refine sum_eq_zero fun j _ => ?_
    have hz := congrArg (fun x => ⟪T x, Y j⟫) (h.conditional v j)
    simp only [map_sum, map_smul, map_zero, sum_inner, real_inner_smul_left, inner_zero_left] at hz
    exact Eq.trans (sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]) hz
  unfold Law.mean
  rw [← sub_eq_zero, ← sum_sub_distrib]
  refine Eq.trans ?_ (show 2 * (∑ i, P.mass i * ⟪T (R (g i) v - M (obs i) v), Y (obs i)⟫) =
    0 by rw [ho, mul_zero])
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [score, map_sub, inner_sub_left]
  ring

/-- Chronological list, with the earliest event on the right of the product. -/
def ordered (g : Ω → G) (l : List Ω) := (l.reverse.map g).prod

omit [Fintype Ω] [Fintype (commutator G)] in
@[simp] theorem ordered_cons (i : Ω) (l : List Ω) :
    ordered g (i :: l) = ordered g l * g i := by simp [ordered]

omit [Fintype (commutator G)] in
/-- The residual norm controls every prediction using the block labels.
A fixed leftover word can act after the full blocks. -/
theorem prediction_bound (h : Block R P obs g M) (n : ℕ) (v : E) (tail : G)
    (Y : List Γ → E) :
    draw P n (fun l => score (R (tail * ordered g l) v) (Y (l.map obs))) ≤
      expected P obs M n v := by
  induction n generalizing v Y with
  | zero =>
    rw [draw, expected]
    have hh := sq_nonneg ‖R (tail * ordered g []) v - Y []‖
    rw [norm_sub_sq_real, h.iso] at hh
    simp only [List.map_nil, score]
    linarith
  | succ n ih =>
    rw [draw, expected]
    calc
      _ = P.mean (fun i => draw P n (fun l =>
          score (R (tail * ordered g l) (M (obs i) v)) (Y (obs i :: l.map obs)))) := by
        rw [interchange, interchange P n (fun i l =>
          score (R (tail * ordered g l) (M (obs i) v)) (Y (obs i :: l.map obs)))]
        apply congrArg (draw P n)
        funext l
        simp only [ordered_cons, ← mul_assoc, map_mul R (tail * ordered g l),
          Module.End.mul_apply, List.map_cons]
        exact replace_one h v (R (tail * ordered g l)) (fun j => Y (j :: l.map obs))
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (ih (M (obs i) v) (fun s => Y (obs i :: s))) (P.nonneg i)


theorem Conditional.mean_score {X : Ω → E} {Y : Γ → E} (h : Conditional P obs X Y) :
    P.mean (fun i => score (X i) (Y (obs i))) = P.mean (fun i => ‖Y (obs i)‖^2) := by
  have he (i : Ω) : score (X i) (Y (obs i)) = ‖X i‖^2 - ‖X i - Y (obs i)‖^2 := by
    rw [score, norm_sub_sq_real]; ring
  simp_rw [he]
  rw [P.mean_sub, ← h.pythagoras, add_sub_cancel_left]

/-- The joint law factors into an independent remainder and t/B fresh blocks.
The reported inventory can forget arbitrary information provided it determines
the projected action. The final condition specifies the ordered-product mean.
Neither a contraction rate nor a bound on the coarse mean is an input. -/
theorem block_contraction [Nonempty Ω] (h : Block R P obs g M) :
    ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧
    ∀ {Λ Δ C : Type} [Fintype Λ] [Fintype Δ] [Fintype C] [DecidableEq C]
      (t B : ℕ) (_ : 0 < B) (Q : Law Λ) (D : Law Δ)
      (rem : Λ → Δ) (path : Λ → List Ω) (tail : Δ → G)
      (coarse : Δ → List Γ → C) (label : Λ → C)
      (rep : C → G) (N : C → Module.End ℝ E) (v : E),
      (∀ f : Δ → List Ω → ℝ, Q.mean (fun i => f (rem i) (path i)) =
        D.mean (fun j => draw P (t/B) (f j))) →
      (∀ i, label i = coarse (rem i) ((path i).map obs)) →
      (∀ i, R (tail (rem i) * ordered g (path i)) (average R (commutator G) v) =
        R (rep (label i)) (average R (commutator G) v)) →
      Conditional Q label (fun i => R (tail (rem i) * ordered g (path i)) v)
        (fun j => N j v) →
      Q.mean (fun i => ‖N (label i) v - R (rep (label i)) (average R (commutator G) v)‖^2) ≤
        α^(t/B) * ‖v - average R (commutator G) v‖^2 := by
  obtain ⟨α, ha, ha', rate⟩ := h.rate
  refine ⟨α, ha, ha', ?_⟩
  intro Λ Δ C _ _ _ _ t B _ Q D rem path tail coarse label rep N v iid lab projected conditional
  let u := average R (commutator G) v
  let Z (j : C) := N j v - R (rep j) u
  let X (i : Λ) := R (tail (rem i) * ordered g (path i)) (v-u)
  have hz : Conditional Q label X Z := by
    intro j
    refine Eq.trans (sum_congr rfl fun i hi => ?_) (conditional j)
    have he := projected i
    rw [(mem_filter.mp hi).2] at he
    unfold X Z u
    rw [map_sub, he, sub_sub_sub_cancel_right]
  change Q.mean (fun i => ‖Z (label i)‖^2) ≤ _
  rw [← hz.mean_score]
  simp_rw [lab]
  let f (j : Δ) (l : List Ω) := score (R (tail j * ordered g l) (v-u)) (Z (coarse j (l.map obs)))
  rw [show Q.mean (fun i => score (X i) (Z (coarse (rem i) ((path i).map obs)))) =
      D.mean (fun j => draw P (t/B) (f j)) from iid f]
  refine le_trans ?_ (rate (t/B) (v-u) (kill_remainder R _ v))
  conv_rhs => rw [← D.mean_const (expected P obs M (t/B) (v-u))]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (prediction_bound h (t/B) (v-u) (tail j) (fun s => Z (coarse j s))) (D.nonneg j)

end Distinctions.FiniteGroupAvg
