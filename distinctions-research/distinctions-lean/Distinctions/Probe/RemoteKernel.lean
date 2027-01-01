module

public import Distinctions.Probe.RemoteRecord
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
# Reading the binary data from §8 positive kernels

Restriction to three markers suffices. This route needs neither a
finite-rank condition nor dilation to projective measurements. We also
give the conversion from ordinary pair marginals to the hypotheses of
the monogamy and record theorems.
-/

noncomputable section
namespace Distinctions.Probe

variable {G Y Ω Δ : Type} [Fintype Ω]

/-- A decomposition into joint-outcome moments for each distant setting. -/
structure RemoteFamily (Y Ω : Type) [Fintype Ω] where
  data : Y → Remote Ω
  common : ∀ y z, (data y).overlap = (data z).overlap

namespace RemoteFamily

variable [Fintype Δ] [DecidableEq Δ]

/-- Equality of the two ordinary Alice–label marginals for the two contexts. -/
def SamePair (P : RemoteFamily Y Ω) (label : Ω → Δ) (y z : Y) : Prop :=
  ∀ x r, (∑ w ∈ Finset.univ.filter (fun w => label w = r), (P.data y).plus x w) =
          ∑ w ∈ Finset.univ.filter (fun w => label w = r), (P.data z).plus x w ∧
         (∑ w ∈ Finset.univ.filter (fun w => label w = r), (P.data y).minus x w) =
          ∑ w ∈ Finset.univ.filter (fun w => label w = r), (P.data z).minus x w

omit [Fintype Δ] in
theorem SamePair.stable {P : RemoteFamily Y Ω} {label : Ω → Δ} {y z : Y}
    (h : P.SamePair label y z) (x : Fin 2) (r : Δ) :
    (P.data y).imbalance label x r = (P.data z).imbalance label x r := by
  have he (S : Remote Ω) :
      S.imbalance label x r =
        (∑ w ∈ Finset.univ.filter (fun w => label w = r), S.plus x w) -
         ∑ w ∈ Finset.univ.filter (fun w => label w = r), S.minus x w := by
    rw [Remote.imbalance, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Remote.plus, Remote.minus]
    ring
  rw [he, he, (h x r).1, (h x r).2]

theorem SamePair.corr {P : RemoteFamily Y Ω} {label : Ω → Δ} {y z : Y}
    (h : P.SamePair label y z) (d : Δ → ℝ) (x : Fin 2) :
    (P.data y).corr (d ∘ label) x = (P.data z).corr (d ∘ label) x := by
  rw [Remote.corr_label, Remote.corr_label]
  simp only [h.stable]

def record (P : RemoteFamily (Fin 2) Ω) (b : Fin 2 → Ω → ℝ)
    (hb : ∀ y, Signed (b y)) (label : Ω → Δ) (hs : P.SamePair label 0 1) : Record Ω Δ where
  data := P.data
  bob := b
  label := fun _ => label
  hb := hb
  common := P.common 0 1
  stable := hs.stable

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

/-- Bob and Charlie may be obtained by coarse-graining any finite remote
joint outcome. The pair marginals are the standard nonsignalling inputs. -/
def joint (P : RemoteFamily (Fin 2 × Fin 2) Ω) (B : Ω → Δ) (C : Ω → Γ)
    (b : Fin 2 → Δ → ℝ) (c : Fin 2 → Γ → ℝ) (hb : ∀ y, Signed (b y)) (hc : ∀ z, Signed (c z))
    (hB : ∀ y z, P.SamePair B (y,z) (y,0)) (hC : ∀ y z, P.SamePair C (y,z) (0,z)) :
    Joint Ω where
  data y z := P.data (y,z)
  bob y _ := b y ∘ B
  charlie _ z := c z ∘ C
  hb y _ w := hb y (B w)
  hc _ z w := hc z (C w)
  common _ _ _ _ := P.common _ _
  AB x y := (P.data (y,0)).corr (b y ∘ B) x
  AC x z := (P.data (0,z)).corr (c z ∘ C) x
  marginalB x y z := (hB y z).corr (b y) x
  marginalC x y z := (hC y z).corr (c z) x

/-- The score bound directly on the two ordinary pair tables. -/
theorem pair_monogamy (P : RemoteFamily (Fin 2 × Fin 2) Ω) (B : Ω → Δ) (C : Ω → Γ)
    (b : Fin 2 → Δ → ℝ) (c : Fin 2 → Γ → ℝ) (hb : ∀ y, Signed (b y)) (hc : ∀ z, Signed (c z))
    (hB : ∀ y z, P.SamePair B (y,z) (y,0)) (hC : ∀ y z, P.SamePair C (y,z) (0,z)) :
    bellScore (fun x y => (P.data (y,0)).corr (b y ∘ B) x) ^ 2 +
    bellScore (fun x z => (P.data (0,z)).corr (c z ∘ C) x) ^ 2 ≤ 8 :=
  monogamy (P.joint B C b c hb hc hB hC)

end RemoteFamily

/-- Real positive kernels in the sense of all finite restrictions.
The labels live in an arbitrary frame set. -/
structure ProbeKernels (G Y Ω : Type) [Fintype Ω] where
  K : Y → Ω → G → G → ℝ
  positive : ∀ y w (n : ℕ) (f : Fin n → G),
    (Matrix.of fun i j => K y w (f i) (f j)).PosSemidef
  diagonal : ∀ y w g h, K y w g g = K y w h h
  normalized : ∀ y g, ∑ w, K y w g g = 1
  common : ∀ y z g h, ∑ w, K y w g h = ∑ w, K z w g h

namespace ProbeKernels

variable (P : ProbeKernels G Y Ω) (e : G) (g : Fin 2 → G)

theorem marker_positive (y : Y) (w : Ω) (t u v : ℝ) :
    0 ≤ markerForm (P.K y w e e) (P.K y w e (g 0)) (P.K y w e (g 1))
      (P.K y w (g 0) (g 1)) t u v := by
  let f : Fin 3 → G := ![e, g 0, g 1]
  have hp := P.positive y w 3 f
  have sym (i j : Fin 3) : P.K y w (f j) (f i) = P.K y w (f i) (f j) := by
    simpa using congrFun (congrFun hp.isHermitian.eq i) j
  have h := hp.2 ![-t, u, v]
  have h₁ := sym 0 1
  have h₂ := sym 0 2
  have h₃ := sym 1 2
  simp [f] at h₁ h₂ h₃
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, f, h₁, h₂, h₃,
    P.diagonal y w (g 0) e, P.diagonal y w (g 1) e] at h
  unfold markerForm
  linarith only [h]

def family : RemoteFamily Y Ω where
  data y := {
    mass := fun w => P.K y w e e
    m := fun x w => P.K y w e (g x)
    k := fun w => P.K y w (g 0) (g 1)
    normalized := P.normalized y e
    positive := P.marker_positive e g y }
  common y z := P.common y z (g 0) (g 1)

/-- The binary calibration from §3, expressed using the diagonal weight
and the measured opposing-pulse distance. -/
theorem calibrated (y : Y) (w : Ω) (x : Fin 2) {p q : ℝ}
    (hm : P.K y w e e = p + q)
    (hd : (P.K y w e e - P.K y w e (g x)) / 2 = q) :
    ((P.family e g).data y).plus x w = p ∧ ((P.family e g).data y).minus x w = q := by
  exact ⟨show (P.K y w e e + P.K y w e (g x)) / 2 = p by linarith, hd⟩

end ProbeKernels

end Distinctions.Probe
