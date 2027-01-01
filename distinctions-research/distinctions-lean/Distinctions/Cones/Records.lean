module

public import Distinctions.Cones.Single

@[expose] public section

/-!
# Binary records transmitted through a sequence of calibrated links

Each link receives a classical bit, measures a local quantum state and
passes the outcome to the next site. The affine propagation of both input
distributions implies the product formula for the final distance.
-/

noncomputable section
namespace Distinctions.Cones.Cut
open Matrix FiniteMatrixQuantum Physics
open scoped Kronecker ComplexOrder

structure Channel where
  p : ℝ
  q : ℝ
  hp : p ∈ Set.Icc (0:ℝ) 1
  hq : q ∈ Set.Icc (0:ℝ) 1

def Channel.gap (c : Channel) := |c.p - c.q|

def Channel.apply (c : Channel) (r : ℝ) := r*c.p + (1-r)*c.q

theorem Channel.gap_le (c : Channel) : c.gap ≤ 1 := by
  obtain ⟨hp,hp'⟩ := c.hp
  obtain ⟨hq,hq'⟩ := c.hq
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def run (l : List Channel) (x : ℝ) := l.foldl (fun p c => c.apply p) x

theorem run_gap (l : List Channel) (x y : ℝ) :
    |run l x - run l y| = (l.map Channel.gap).prod * |x-y| := by
  induction l generalizing x y with
  | nil => simp [run]
  | cons c l ih =>
    change |run l (c.apply x) - run l (c.apply y)| = _
    rw [ih, show c.apply x - c.apply y = (c.p - c.q)*(x-y) by unfold Channel.apply; ring,
      abs_mul, List.map_cons, List.prod_cons, Channel.gap]
    ring

def OneUse (A : Blocks) (c : Channel) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (ρ : Op (Fin 2 × ι))
    (σ : Qubit) (B : Op (Fin 2 × ι)), Density ρ ∧ Density σ ∧ Binary B ∧
    c.p = (1 + mean (out A 0 ρ σ) B)/2 ∧ c.q = (1 + mean (out A 1 ρ σ) B)/2

private theorem prob {ι : Type} [Fintype ι] [DecidableEq ι] {ρ B : Op ι}
    (hr : Density ρ) (hb : Binary B) : (1 + mean ρ B)/2 ∈ Set.Icc (0:ℝ) 1 := by
  have h := abs_le.mp (binary_mean_abs hr hb)
  constructor <;> linarith

theorem one_bound {A : Blocks} (h : Lift A) {r : ℝ} (hc : IsGreatest (values A) r)
    {c : Channel} (hu : OneUse A c) : c.gap ≤ r := by
  obtain ⟨ι,fi,de,ρ,σ,B,hr,hs,hb,hp,hq⟩ := hu
  have h₁ := out_density h 0 hr hs
  have h₂ := out_density h 1 hr hs
  have h₃ := (single_cut h hs hr).trans (hc.2 ⟨σ,hs,rfl⟩)
  have neg : Binary (-B) :=
    ⟨by rw [← sub_eq_add_neg]; exact hb.minus, by rw [sub_neg_eq_add]; exact hb.plus⟩
  have h₄ := trace_bound h₁ h₂ neg
  have h₅ := trace_bound h₁ h₂ hb
  rw [Channel.gap, hp, hq]
  apply abs_le.mpr
  simp only [mean, mul_neg, trace_neg, Complex.neg_re] at h₄ h₅ ⊢
  constructor <;> linarith

theorem one_witness {A : Blocks} (h : Lift A) {r : ℝ} (hr : r ∈ values A) :
    ∃ c, OneUse A c ∧ c.gap = r := by
  obtain ⟨σ,hs,rfl⟩ := hr
  have h₁ := out_density h 0 ready_density hs
  have h₂ := out_density h 1 ready_density hs
  obtain ⟨B,hB,hb⟩ := trace_test h₁ h₂
  have hbin := reflection_binary hB
  refine ⟨⟨_,_,prob h₁ hbin,prob h₂ hbin⟩,⟨Unit,inferInstance,inferInstance,ready,σ,B,
    ready_density,hs,hbin,rfl,rfl⟩,?_⟩
  rw [single_attained h hs] at hb
  simp only [Channel.gap]
  rw [show (1 + mean (out A 0 ready σ) B)/2 - (1 + mean (out A 1 ready σ) B)/2 =
    coefficient A σ by linarith only [hb]]
  exact abs_of_nonneg (by unfold coefficient; positivity)

variable {h T : ℕ} {A : Fin h → Blocks} {c : Fin h → ℝ}

def perfect : Channel := ⟨1,0,by constructor <;> norm_num, by constructor <;> norm_num⟩

/-- A measured relay must pass a single classical bit to its successor.
A link with more than one use may pass any binary channel. For equality
only the identity channel is needed on those links. -/
def protocols (A : Fin h → Blocks) (T : ℕ) : Set ℝ :=
  {r | ∃ (n : Fin h → ℕ) (C : Fin h → Channel), Feasible T n ∧
    (∀ i, n i = 1 → OneUse (A i) (C i)) ∧
    |run (List.ofFn C) 1 - run (List.ofFn C) 0| = r}

theorem protocol_gap (C : Fin h → Channel) :
    |run (List.ofFn C) 1 - run (List.ofFn C) 0| = ∏ i, (C i).gap := by
  rw [run_gap, List.map_ofFn, List.prod_ofFn]
  simp

theorem protocol_max (ha : ∀ i, Lift (A i)) (hc : ∀ i, IsGreatest (values (A i)) (c i))
    {r : ℝ} (hmax : IsGreatest (distances T c) r) : IsGreatest (protocols A T) r := by
  constructor
  · obtain ⟨n,hn,he⟩ := hmax.1
    choose C hC hg using fun i => one_witness (ha i) (hc i).1
    let B i := if n i = 1 then C i else perfect
    refine ⟨n,B,hn,fun i hi => by simpa [B,hi] using hC i,?_⟩
    rw [protocol_gap, ← he, relay, singles, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : n i = 1
    · simp [B,hi,hg]
    · simp [B,hi,Channel.gap,perfect]
  · rintro _ ⟨n,C,hn,hC,rfl⟩
    rw [protocol_gap]
    apply le_trans _ (hmax.2 (show relay c n ∈ distances T c from ⟨n,hn,rfl⟩))
    rw [relay,singles,Finset.prod_filter]
    apply Finset.prod_le_prod (fun i _ => abs_nonneg _)
    intro i _
    split
    · rename_i hi
      exact one_bound (ha i) (hc i) (hC i hi)
    · exact (C i).gap_le

theorem directional_records (ht : h ≤ T) :
    IsGreatest (protocols (fun _ : Fin h => directional) T) 1 ∧
    IsGreatest (protocols (fun _ : Fin h => backwards directional) T) ((1/2)^(2*h-T)) :=
  ⟨protocol_max (fun _ => directional_lift) (directional_forward ht).1 (directional_forward ht).2,
   protocol_max (fun _ => reverse_lift directional_lift) (directional_backward ht).1
     (directional_backward ht).2⟩

end Distinctions.Cones.Cut
