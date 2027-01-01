module

public import Distinctions.Memory.OrbitMoment

@[expose] public section

/-!
# Analytic equations for a compact orbit

Right translates of the orbit map p are restrictions of linear operators.
For separation from a point x, average a high power of a polynomial over
the compact group. The normalized polynomial is small along all translates
of x and large near the identity translate of p(1). The average is constant
on p by left invariance of Haar measure. This gives global real analytic
equations without requiring manifold charts for the group.
-/

noncomputable section
namespace Distinctions.Memory.Orbit
open MeasureTheory Set
universe u v
variable {G : Type v} {E : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (p : G → E) (L : G → E →ₗ[ℝ] E)
  (hc : ∀ x, Continuous fun g => L g x)
  (he : ∀ g h, L g (p h) = p (h*g)) (hi : ∀ g x, L g x = p 1 → x ∈ Set.range p)

omit [Group G] [CompactSpace G] [IsTopologicalGroup G] in
/-- Sum of the squared coordinates in an arbitrary linear basis. -/
private theorem square_distance (z : E) :
    ∃ d : E → ℝ, d z = 0 ∧ (∀ y, y ≠ z → 0 < d y) ∧
      (∀ (L : G → E →ₗ[ℝ] E), (∀ x, Continuous fun g => L g x) →
        Split (fun g x => d (L g x))) := by
  let b := Module.finBasis ℝ E
  let d := fun y => ∑ i, (b.coord i y - b.coord i z)^2
  refine ⟨d,by simp [d],?_,?_⟩
  · intro y hy
    obtain ⟨i,h⟩ : ∃ i, b.coord i y ≠ b.coord i z := by
      by_contra! h
      exact hy (b.repr.injective (Finsupp.ext h))
    exact Finset.sum_pos' (fun i _ => sq_nonneg _)
      ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr h)⟩
  · intro L hc
    exact Split.sum _ (fun i g x => (b.coord i (L g x) - b.coord i z)^2)
      (fun i => ((Split.coord L hc (b.coord i)).sub (Split.const _)).pow 2)

include hc he hi

/-- The separator is invariant under each operator that acts as a
right translation on the entire representation. -/
theorem separator {x : E} (hx : x ∉ Set.range p) :
    ∃ u : E → ℝ, (∀ y, AnalyticAt ℝ u y) ∧ u x ≠ 0 ∧
      (∀ h, u (p h) = 0) ∧
      ∀ k y, (∀ g, L g (L k y) = L (k*g) y) → u (L k y) = u y := by
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  obtain ⟨d,hd,hpos,hs⟩ := square_distance (G:=G) (p 1)
  have hx' (g : G) : 0 < d (L g x) := hpos _ (fun heq => hx (hi g x heq))
  have hz : d (L 1 (p 1)) = 0 := by rw [he, one_mul, hd]
  obtain ⟨P,hP,h₁,h₂,ha,hfact⟩ := peak (hs L hc) hx' hz
  obtain ⟨n,hn⟩ := moment_gap μ (hP.continuous (p 1)) (hP.continuous x) h₁ h₂ ha
  let a (y : E) := ∫ g, P g y ^ n ∂μ
  have hshift (k : G) (z y : E) (h : ∀ g, L g z = L (k*g) y) : a z = a y := by
    calc
      a z = ∫ g, P (k*g) y ^ n ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun g =>
          congrArg (· ^ n) (hfact _ _ _ _ (congrArg d (h g)))
      _ = a y := integral_mul_left_eq_self (fun g => P g y ^ n) k
  refine ⟨fun y => a y - a (p 1), fun _ => ((hP.pow n).average μ _).sub analyticAt_const,
    sub_ne_zero.mpr hn.ne,?_,?_⟩
  · intro h
    have hh := hshift h (p h) (p 1) (fun g => by rw [he,he,one_mul])
    exact sub_eq_zero.mpr hh
  · intro k y hy
    exact congrArg (fun t => t - a (p 1)) (hshift k (L k y) y hy)

/-- An arbitrary compact orbit in a finite-dimensional linear action is
the simultaneous zero set of a family of analytic functions. -/
theorem zero_set :
    ∃ (ι : Type u) (u : ι → E → ℝ), (∀ i x, AnalyticAt ℝ (u i) x) ∧
      ∀ x, x ∈ Set.range p ↔ ∀ i, u i x = 0 := by
  let ι := {x : E // x ∉ Set.range p}
  choose u ha hn hz _ using fun i : ι => separator p L hc he hi i.2
  refine ⟨ι,u,ha,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨h,rfl⟩ i
    exact hz i h
  · intro h
    by_contra hx
    exact hn ⟨x,hx⟩ (h ⟨x,hx⟩)

end Distinctions.Memory.Orbit
