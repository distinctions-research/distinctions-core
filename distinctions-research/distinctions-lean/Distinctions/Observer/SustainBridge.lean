module

public import Distinctions.Observer.SustainCounts
public import Distinctions.Observer.SustainGate
public import Distinctions.Observer.SustainKernel

@[expose] public section

/-!
# From the installed reader to the population kernel

The first input bit of a newcomer is fair. Allow an arbitrary
assignment of the other bit and all pilot bits to each possible draw.
The joint count and reserve law is the same for every such assignment.

A separate set of tests bounds what a reader can infer under fresh,
independent fair pilot bits. The decoder may randomize or abstain.
-/

noncomputable section
namespace Distinctions.Observer.Recruit

open Finset

theorem actual_gate (y z x r : Reader) (h : Pilot) (c : Bool) :
    sense (step y z h (x,r,c)).1 = Census.rule (sense y) (sense z) (sense x) r.1 c := by
  cases c <;> simp [step, probe, coincidence, Census.rule, Census.accepts, swapIn] <;>
    split <;> simp [calibration]

/-- The overhead is one unit. The direction of a successful exchange
determines a further transfer of three units. -/
def tariff (before after : Bool) : ℤ :=
  if before = after then -1 else if before then 2 else -4

theorem actual_tariff (y z x r : Reader) (h : Pilot) (c : Bool) :
    tariff c (step y z h (x,r,c)).2.2 =
    if Census.accepts (sense y) (sense z) (sense x) r.1 c then Census.payment c else -1 := by
  cases c <;> simp [step, probe, coincidence, Census.accepts, swapIn, Census.payment] <;>
    split <;> rfl

section Population

variable {I : Type*} [DecidableEq I] [Fintype I]

def signs (r : I → Reader) := fun i => sense (r i)

/-- The entire local exchange. h.1 is the pilot triple and h.2 the
newcomer's private axis. t supplies the positions and the fair sign. -/
def exchange (r : I → Reader) (c : Bool) (t : Census.Draw I) (h : Pilot × Bool) : Cell :=
  let (y,z,x) := t.1
  step (r y) (r z) h.1 (r x, (t.2, h.2), c)

def replace (r : I → Reader) (c : Bool) (t : Census.Draw I) (h : Pilot × Bool) :=
  Function.update r t.1.2.2 (exchange r c t h).1

omit [Fintype I] in
theorem projected (r : I → Reader) (c : Bool) (t : Census.Draw I) (h : Pilot × Bool) :
    signs (replace r c t h) = Census.update (signs r) c t := by
  rcases t with ⟨⟨y,z,x⟩,a⟩
  funext i
  by_cases e : i = x
  · subst i
    simp [signs, replace, Census.update, exchange, actual_gate]
  · simp [signs, replace, Census.update, e]

def result (r : I → Reader) (c b : Bool) (t : Census.Draw I) (h : Pilot × Bool)
    (g : ℤ → ℤ → ℝ) : ℝ :=
  g ((Census.number (signs (replace r c t h)) b : ℤ) - Census.number (signs r) b)
    (tariff c (exchange r c t h).2.2)

theorem outcome (r : I → Reader) (c b : Bool) (t : Census.Draw I) (h : Pilot × Bool)
    (g : ℤ → ℤ → ℝ) :
    result r c b t h g = Census.payoff (signs r) c b t g := by
  rw [result, projected]
  simp only [exchange, actual_tariff, Census.payoff, Census.hit, signs]

abbrev Extras (I : Type*) := Bool → Census.Draw I → Pilot × Bool

def trials (p : ℝ) (r : I → Reader) (c b : Bool) (extra : Extras I)
    (g : ℤ → ℤ → ℝ) : ℝ :=
  p * (∑ t ∈ Census.samples I, result r c b t (extra c t) g) / (Census.samples I).card

def sample (e : ℝ) (r : I → Reader) (b : Bool) (extra : Extras I) (g : ℤ → ℤ → ℝ) :=
  trials (1-e) r true b extra g + trials e r false b extra g

theorem actual_law (e : ℝ) (s : I → Bool) (b : Bool) (g : ℤ → ℤ → ℝ)
    (n : 3 ≤ Fintype.card I) :
    Census.observe e s b g = (law e (Census.number s b) (Census.number s (!b))).avg g :=
  Census.exact_law e s b g n

/-- The sample average of every observable equals its seven-outcome average. -/
theorem gate_law (e : ℝ) (r : I → Reader) (b : Bool) (extra : Extras I)
    (g : ℤ → ℤ → ℝ) (n : 3 ≤ Fintype.card I) :
    sample e r b extra g =
      (law e (Census.number (signs r) b) (Census.number (signs r) (!b))).avg g := by
  rw [← actual_law _ _ _ _ n]
  simp only [sample, trials, outcome, Census.observe, Census.branch]

/-- At size 32n and spent probability 1/64, the concrete one-step sampler
gives precisely the kernel used for the reserve and stopping arguments. -/
theorem gate_kernel (r : I → Reader) (b : Bool) (extra : Extras I)
    (g : ℤ → ℤ → ℝ) (n k : ℤ) (pos : 1 ≤ n) (size : (Fintype.card I : ℤ) = 32*n)
    (count : (Census.number (signs r) b : ℤ) = k) :
    sample (1/64) r b extra g = (kernel n k).avg g := by
  have tot := Census.population (signs r) b
  have other : (Census.number (signs r) (!b) : ℤ) = 32*n-k := by omega
  have first : (Census.number (signs r) b : ℝ) = k := by exact_mod_cast count
  have second : (Census.number (signs r) (!b) : ℝ) = ((32*n-k : ℤ) : ℝ) := by
    exact_mod_cast other
  rw [gate_law _ _ _ _ _ (by omega), first, second, kernel]

end Population

/-! ## Decoders on finite, uniform inputs -/

/-- A decision rule may randomize or leave some mass unused. Its input is
the whole observation, so no factorization across readings is assumed. -/
structure Decoder (O K : Type*) [Fintype K] where
  mass : O → K → ℝ
  nonneg : ∀ o k, 0 ≤ mass o k
  budget : ∀ o, ∑ k, mass o k ≤ 1

namespace Decoder

variable {O K Ω : Type*} [Fintype K]

def certain [DecidableEq K] (f : O → K) : Decoder O K where
  mass o k := if f o = k then 1 else 0
  nonneg o k := by split <;> norm_num
  budget o := by simp

theorem alternatives (d : Decoder O K) (o : O) {i j : K} (ne : i ≠ j) :
    d.mass o i + d.mass o j ≤ 1 := by
  classical
  have h := sum_le_sum_of_subset_of_nonneg (f := d.mass o)
    (subset_univ ({i,j} : Finset K)) (fun k _ _ => d.nonneg o k)
  simpa [ne] using h.trans (d.budget o)

variable [Fintype Ω]

def accuracy (d : Decoder O K) (view : Ω → O) (key : Ω → K) :=
  (∑ w, d.mass (view w) (key w)) / Fintype.card Ω

/-- Pair indistinguishable inputs with different right answers. -/
theorem paired [Nonempty Ω] (d : Decoder O K) (view : Ω → O) (key : Ω → K)
    (τ : Ω → Ω) (inv : Function.Involutive τ)
    (same : ∀ w, view (τ w) = view w) (diff : ∀ w, key (τ w) ≠ key w) :
    d.accuracy view key ≤ 1/2 := by
  let score w := d.mass (view w) (key w)
  have flip : (∑ w, score (τ w)) = ∑ w, score w :=
    Equiv.sum_comp (Equiv.ofBijective τ inv.bijective) score
  have atMost (w) : score (τ w) + score w ≤ 1 := by
    simp only [score, same]
    exact d.alternatives _ (diff w)
  have h := sum_le_sum (s := univ) (fun w _ => atMost w)
  rw [sum_add_distrib, flip, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos (α := Ω)))).mpr
  linarith

end Decoder

namespace PilotTest

/-- Drop the indicated pilot or reading, retaining the other two. -/
def two (i : Fin 3) (h : Pilot) : Port :=
  if i = 0 then (h.2.1,h.2.2) else if i = 1 then (h.1,h.2.2) else (h.1,h.2.1)

def flip (i : Fin 3) (h : Pilot) : Pilot :=
  if i = 0 then (!h.1,h.2) else if i = 1 then (h.1,!h.2.1,h.2.2) else (h.1,h.2.1,!h.2.2)

theorem flip_twice (i : Fin 3) : Function.Involutive (flip i) :=
  (show ∀ j h, flip j (flip j h) = h by decide) i

theorem different : ∀ i h, port (flip i h) ≠ port h := by decide

/-- Each choice of two raw pilots leaves the target port ambiguous. -/
theorem two_pilots (d : Decoder Port Port) (i : Fin 3) :
    d.accuracy (two i) port ≤ 1/2 :=
  d.paired _ _ (flip i) (flip_twice i)
    ((show ∀ j h, two j (flip j h) = two j h by decide) i) (different i)

/-- The same bound on two masked readings holds even after fixing both
teacher signs and the probe. The decoder can be chosen separately for each. -/
theorem two_masked (d : Decoder Port Port) (i : Fin 3) (y z a : Bool) :
    d.accuracy (fun h => two i (readings y z a h)) port ≤ 1/2 :=
  d.paired _ _ (flip i) (flip_twice i)
    ((show ∀ j y z a h, two j (readings y z a (flip j h)) =
       two j (readings y z a h) by decide) i y z a) (different i)

abbrev Fresh := Bool × Pilot

def masked (y z : Bool) (w : Fresh) := readings y z w.1 w.2
def address (w : Fresh) := port w.2
def change (w : Fresh) : Fresh := (!w.1, flip 2 w.2)

theorem twice : Function.Involutive change := by
  intro w
  simp [change, flip_twice 2 w.2]

theorem same (y z : Bool) (w : Fresh) : masked y z (change w) = masked y z w :=
  (hidden_probe y z w.1 w.2).1

/-- With a fresh fair probe, even the full masked triple and the two
teacher signs together give address success at most one half. -/
theorem all_masked (d : Decoder Pilot Port) (y z : Bool) :
    d.accuracy (masked y z) address ≤ 1/2 :=
  d.paired _ _ change twice (same y z) (fun w => different 2 w.2)

theorem probe_bound (d : Decoder Pilot Bool) (y z : Bool) :
    d.accuracy (masked y z) Prod.fst ≤ 1/2 :=
  d.paired _ _ change twice (same y z) (by intro w; simp [change])

/-- Explicit version with both teacher signs supplied to a single decoder. -/
theorem known_teachers (d : Decoder (Bool × Bool × Pilot) Port) (y z : Bool) :
    d.accuracy (fun w => (y,z,masked y z w)) address ≤ 1/2 :=
  d.paired _ _ change twice (fun w => by rw [same]) (fun w => different 2 w.2)

/-- Guessing that the probe is false attains the address bound. -/
theorem sharp_masked (y z : Bool) :
    (Decoder.certain (fun v => port (readings y z false v))).accuracy
      (masked y z) address = 1/2 := by
  have good : ∀ y z w, port (readings y z false (masked y z w)) = address w ↔
      w.1 = false := by decide
  simp only [Decoder.accuracy, Decoder.certain, good]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [Fresh, Pilot, Fintype.card_prod]

/-- A total probe guess is exactly fair even with randomization. -/
theorem fair_probe (d : Decoder Pilot Bool) (y z : Bool)
    (total : ∀ v, ∑ k, d.mass v k = 1) :
    d.accuracy (masked y z) Prod.fst = 1/2 := by
  let score w := d.mass (masked y z w) w.1
  have perm : (∑ w, score (change w)) = ∑ w, score w :=
    Equiv.sum_comp (Equiv.ofBijective change twice.bijective) score
  have pair (w : Fresh) : score (change w) + score w = 1 := by
    simp only [score, same]
    have h := total (masked y z w)
    rw [Fintype.sum_bool] at h
    change d.mass _ (!w.1) + d.mass _ w.1 = 1
    cases w.1
    · exact h
    · exact (add_comm _ _).trans h
  have h := sum_congr (s₂ := univ) rfl (fun w _ => pair w)
  rw [sum_add_distrib, perm, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  apply (div_eq_iff (Nat.cast_pos.mpr (Fintype.card_pos (α := Fresh)) : (0 : ℝ) < _).ne').mpr
  linarith

/-- Every port has two preimages among the eight pilot triples. -/
theorem balanced (f : Port → ℝ) : (∑ h, f (port h)) = 2 * (∑ k, f k) := by
  simp [Fintype.sum_prod_type, Fintype.sum_bool, Pilot, Port, port]
  ring

theorem blind (d : Decoder Unit Port) :
    d.accuracy (fun _ => ()) port ≤ 1/4 := by
  rw [Decoder.accuracy, balanced]
  norm_num [Pilot, Fintype.card_prod]
  linarith [d.budget ()]

/-- Any forward delivery requiring a correct blind guess is bounded by
that guess's success rate. Reverse deliveries only worsen the balance. -/
theorem blind_budget (d : Decoder Unit Port) (sales buys : ℝ)
    (limited : sales ≤ d.accuracy (fun _ => ()) port) (nonneg : 0 ≤ buys) :
    3 * (sales - buys) - 1 ≤ -1/4 :=
  blind_loss sales buys (limited.trans (blind d)) nonneg

/-- Adaptive access. The second index can depend on the first observed bit.
An index may be read twice. -/
def bit (i : Fin 3) (h : Pilot) :=
  if i = 0 then h.1 else if i = 1 then h.2.1 else h.2.2

def unused (i j : Fin 3) : Fin 3 :=
  if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2

def transcript (i : Fin 3) (next : Bool → Fin 3) (h : Pilot) : Port :=
  (bit i h, bit (next (bit i h)) h)

theorem adaptive (d : Decoder Port Port) (i : Fin 3) (next : Bool → Fin 3) :
    d.accuracy (transcript i next) port ≤ 1/2 := by
  have keep : ∀ i j h,
      bit i (flip (unused i j) h) = bit i h ∧ bit j (flip (unused i j) h) = bit j h := by
    decide
  let τ (h : Pilot) := flip (unused i (next (bit i h))) h
  have first (h) : bit i (τ h) = bit i h := (keep i _ h).1
  apply d.paired _ _ τ
  · intro h
    change flip (unused i (next (bit i (τ h)))) (τ h) = h
    rw [first]
    exact flip_twice _ h
  · intro h
    simp only [transcript, first]
    exact congrArg (Prod.mk (bit i h)) (keep i _ h).2
  · exact fun h => different _ h

/-- Fill the unobserved pilot with false to attain the bound for each
fixed choice of two positions. -/
def complete (i : Fin 3) (v : Port) : Pilot :=
  if i = 0 then (false,v.1,v.2) else if i = 1 then (v.1,false,v.2) else (v.1,v.2,false)

theorem sharp_two (i : Fin 3) :
    (Decoder.certain (fun v => port (complete i v))).accuracy (two i) port = 1/2 := by
  have good : ∀ i h, port (complete i (two i h)) = port h ↔ bit i h = false := by decide
  have count : ∀ j, (univ.filter fun h => bit j h = false).card = 4 := by decide
  simp only [Decoder.accuracy, Decoder.certain, good, sum_boole, count]
  norm_num [Pilot, Fintype.card_prod]

theorem blind_exact (d : Decoder Unit Port) (total : ∑ k, d.mass () k = 1) :
    d.accuracy (fun _ => ()) port = 1/4 := by
  rw [Decoder.accuracy, balanced, total]
  norm_num [Pilot, Fintype.card_prod]

end PilotTest
end Distinctions.Observer.Recruit
