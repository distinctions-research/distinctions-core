module

public import Distinctions.Forgetting.Reset

@[expose] public section

/-!
# A joint information price for depth and viability

Finite classical channels, with randomized decoders and tests. This is
Theorem 7, Eq. (8), of What a Returning Observer Can Measure in nats.
Support is checked before forming KL, including at the binary endpoints.
The hidden cost of forgetting the label pays for depth identification,
while the visible cost pays for the viability test on the same state.
-/

noncomputable section
namespace Distinctions.Work.Clock
open Finset FiniteProbInfo

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

def binary (p q : ℝ) := p * Real.log (p/q) + (1-p) * Real.log ((1-p)/(1-q))

private theorem complement (P : Law Bool) : 1 - P.mass true = P.mass false := by
  have ht := P.total
  rw [Fintype.sum_bool] at ht
  linarith

theorem test_le (P Q : Law Ω) (h : P.Supported Q) (f : Ω → Law Bool) :
    binary ((P.step f).mass true) ((Q.step f).mass true) ≤ P.kl Q h := by
  have hs := P.step_le Q f h
  rw [Law.kl,Fintype.sum_bool] at hs
  rwa [binary,complement,complement]

def uniform (J : Type*) [Fintype J] [Nonempty J] : Law J where
  mass _ := 1 / Fintype.card J
  nonneg _ := by positivity
  total := by
    have hn : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [hn]

variable [DecidableEq Ω]

theorem marginal (A : Law I) (G : Law Ω) :
    (A.joint (fun _ => G)).map Prod.snd = G := by
  ext y
  change (A.step (fun _ => G)).mass y = _
  rw [Law.step_mass]
  simp [← sum_mul,A.total]

theorem forget_label (P : Law (I × Ω)) (A : Law I) (G : Law Ω)
    (h : P.Supported (A.joint (fun _ => G))) :
    P.refresh (A.joint (fun _ => G)) Prod.snd h = A.joint (fun _ => P.map Prod.snd) := by
  ext ⟨i,x⟩
  change A.mass i * G.mass x * ((P.map Prod.snd).mass x /
    ((A.joint (fun _ => G)).map Prod.snd).mass x) = A.mass i * (P.map Prod.snd).mass x
  rw [marginal]
  rcases (G.nonneg x).eq_or_lt with hz|hp
  · have hr := P.map_supported _ Prod.snd h
    rw [marginal] at hr
    have hm : (P.map Prod.snd).mass x = 0 := by
      apply le_antisymm _ ((P.map Prod.snd).nonneg x)
      exact not_lt.mp (fun hx => (hr x hx).ne hz)
    simp [hm]
  field_simp
  ring

variable [DecidableEq I]

def score (g : Ω → Law I) (z : I × Ω) : Law Bool :=
  (g z.2).map (fun i => decide (z.1 = i))

omit [DecidableEq Ω] in
theorem chance [Nonempty I] (R : Law Ω) (g : Ω → Law I) :
    (((uniform I).joint (fun _ => R)).step (score g)).mass true = 1 / Fintype.card I := by
  rw [Law.step_mass,Fintype.sum_prod_type,sum_comm]
  simp [score,Law.map,sum_filter,Law.joint,uniform,← mul_sum,Law.total]

variable [Nonempty I]

theorem price (P : Law (I × Ω)) (G : Law Ω)
    (h : P.Supported ((uniform I).joint (fun _ => G))) (g : Ω → Law I) (f : Ω → Law Bool) :
    binary ((P.step (score g)).mass true) (1 / Fintype.card I) +
      binary (((P.map Prod.snd).step f).mass true) ((G.step f).mass true) ≤
    P.kl ((uniform I).joint (fun _ => G)) h := by
  have hv := test_le _ _ (P.map_supported _ Prod.snd h) f
  have hh := test_le _ _ (P.supported_refresh _ Prod.snd h) (score g)
  rw [P.kl_chain _ Prod.snd h,add_comm]
  apply add_le_add
  · conv_lhs at hv => rw [marginal]
    exact hv
  · conv_lhs at hh => rw [forget_label _ (uniform I) G, chance]
    exact hh

omit [DecidableEq Ω] [DecidableEq I] in
theorem support (X : I → Law Ω) (G : Law Ω) (h : ∀ i, (X i).Supported G) :
    ((uniform I).joint X).Supported ((uniform I).joint (fun _ => G)) := by
  rintro ⟨i,x⟩ hi
  have hp : 0 < (uniform I).mass i * (X i).mass x := hi
  exact mul_pos (pos_of_mul_pos_left hp ((X i).nonneg x))
    (h i x (pos_of_mul_pos_right hp ((uniform I).nonneg i)))

omit [DecidableEq Ω] [DecidableEq I] in
theorem average (X : I → Law Ω) (G : Law Ω) (h : ∀ i, (X i).Supported G) :
    ((uniform I).joint X).kl ((uniform I).joint (fun _ => G)) (support X G h) =
      (uniform I).mean (fun i => (X i).kl G (h i)) := by
  rw [Law.mean, Law.kl, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Law.kl, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hp : (uniform I).mass i ≠ 0 := by
    have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [uniform,hn]
  simp only [Law.joint, mul_div_mul_left _ _ hp,mul_assoc]

/-- Joint price for an arbitrary uniformly indexed ensemble. -/
theorem ensemble (X : I → Law Ω) (G : Law Ω) (h : ∀ i, (X i).Supported G)
    (g : Ω → Law I) (f : Ω → Law Bool) :
    binary ((((uniform I).joint X).step (score g)).mass true) (1 / Fintype.card I) +
      binary ((((uniform I).step X).step f).mass true) ((G.step f).mass true) ≤
    (uniform I).mean (fun i => (X i).kl G (h i)) := by
  rw [← average]
  exact price _ _ (support X G h) g f

/-- Arbitrary sampled depths of one stationary-reference dynamics, including
repeated depths. The channel receives no information about the chosen label. -/
theorem orbit (A : ℕ → Law Ω) (K : Ω → Law Ω) (G : Law Ω)
    (hA : ∀ n, A (n+1) = (A n).step K) (hs : G.step K = G) (h : (A 0).Supported G)
    (d : I → ℕ) (g : Ω → Law I) (f : Ω → Law Bool) :
    binary ((((uniform I).joint (A ∘ d)).step (score g)).mass true) (1 / Fintype.card I) +
      binary ((((uniform I).step (A ∘ d)).step f).mass true) ((G.step f).mass true) ≤
    (A 0).kl G h := by
  have hb (n : ℕ) : ∃ hn : (A n).Supported G, (A n).kl G hn ≤ (A 0).kl G h := by
    induction n with
    | zero => exact ⟨h,le_rfl⟩
    | succ n ih =>
      obtain ⟨hn,hle⟩ := ih
      rw [hA]
      refine ⟨(A n).step_stationary G K hn hs,?_⟩
      have he := Law.kl_congr ((A n).step K) _ ((A n).step_supported G K hn)
        ((A n).step_stationary G K hn hs) rfl hs
      exact he.symm.le.trans (((A n).step_le G K hn).trans hle)
  choose hn hle using hb
  refine (ensemble (A ∘ d) G (fun i => hn (d i)) g f).trans ?_
  calc
    _ ≤ (uniform I).mean (fun _ => (A 0).kl G h) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle (d i)) ((uniform I).nonneg i)
    _ = _ := Law.mean_const _ _

/-- With perfect decoding and survival the full price is at least log(N/r).
Support forces the reference success probability r to be strictly positive. -/
theorem perfect (A : ℕ → Law Ω) (K : Ω → Law Ω) (G : Law Ω)
    (hA : ∀ n, A (n+1) = (A n).step K) (hs : G.step K = G) (h : (A 0).Supported G)
    (d : I → ℕ) (g : Ω → Law I) (f : Ω → Law Bool)
    (hp : (((uniform I).joint (A ∘ d)).step (score g)).mass true = 1)
    (hv : (((uniform I).step (A ∘ d)).step f).mass true = 1) :
    0 < (G.step f).mass true ∧
    Real.log (Fintype.card I / (G.step f).mass true) ≤ (A 0).kl G h := by
  have hsup (n : ℕ) : (A n).Supported G := by
    induction n with
    | zero => exact h
    | succ n ih => rw [hA]; exact (A n).step_stationary G K ih hs
  have hm := Law.map_supported _ _ Prod.snd (support (A ∘ d) G (fun i => hsup (d i)))
  rw [marginal] at hm
  have hr := Law.step_supported _ _ f hm true (by exact lt_of_lt_of_eq zero_lt_one hv.symm)
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨hr,?_⟩
  have he := orbit A K G hA hs h d g f
  simp only [hp,hv,binary,one_div,inv_inv,one_mul,sub_self,zero_mul,add_zero] at he
  rw [Real.log_div hn hr.ne']
  simpa only [Real.log_inv,sub_eq_add_neg] using he

end Distinctions.Work.Clock
