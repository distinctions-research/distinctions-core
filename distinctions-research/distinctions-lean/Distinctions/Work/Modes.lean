module

public import Distinctions.Work.Gradient

@[expose] public section

/-!
# Separating finitely many translation frequencies

A symmetric pair of shifts multiplies a cosine mode by twice the
cosine of the shift phase. Successively killing unwanted frequencies
preserves exactness. No ability to switch a source to a single
frequency is assumed.
-/

noncomputable section
namespace Distinctions.Work
open Finset

variable {X ι : Type*} [AddCommGroup X] [Module ℝ X]

theorem Exact.translate {F : X → X → ℝ} (h : Exact F) (u : X) :
    Exact (fun a v => F (a + u) v) := by
  obtain ⟨H,hH⟩ := h
  refine ⟨fun x => H (x + u), fun a v t => ?_⟩
  simpa only [add_right_comm a u] using hH (a+u) v t

theorem Exact.filter {F : X → X → ℝ} (h : Exact F) (u : X) (b : ℝ) :
    Exact (fun a v => F (a + u) v + F (a + -u) v - 2*b*F a v) := by
  obtain ⟨P,hp⟩ := h.translate u
  obtain ⟨N,hn⟩ := h.translate (-u)
  obtain ⟨H,hH⟩ := h
  exact ⟨fun x => P x + N x - 2*b*H x,fun a v t =>
    ((hp a v t).add (hn a v t)).sub ((hH a v t).const_mul (2*b))⟩

theorem Exact.unscale {F : X → X → ℝ} {r : ℝ} (hr : r ≠ 0)
    (h : Exact (fun x v => r * F x v)) : Exact F := by
  obtain ⟨H,hH⟩ := h
  refine ⟨fun x => H x / r, fun a v t => ?_⟩
  simpa only [mul_div_cancel_left₀ _ hr] using (hH a v t).div_const r

private theorem cos_square {a b : ℝ} (h : ∀ t : ℝ, Real.cos (t*a) = Real.cos (t*b)) :
    a^2 = b^2 := by
  have hd (x t : ℝ) : HasDerivAt (fun s : ℝ => Real.cos (s*x)) (-Real.sin (t*x)*x) t := by
    simpa using ((hasDerivAt_id' t).mul_const x).cos
  have hs : (fun s : ℝ => -Real.sin (s*a)*a) = (fun s : ℝ => -Real.sin (s*b)*b) := by
    funext t
    have he := hd a t
    rw [funext h] at he
    exact he.unique (hd b t)
  have hd' (x : ℝ) : HasDerivAt (fun s : ℝ => -Real.sin (s*x)*x) (-(x^2)) 0 := by
    simpa [pow_two] using (((hasDerivAt_id' (0:ℝ)).mul_const x).sin.neg.mul_const x)
  have he := hd' a
  rw [hs] at he
  exact neg_injective (he.unique (hd' b))

/-- Distinct real frequencies, modulo reversal, are separable by a symmetric shift. -/
theorem separate {p q : X →ₗ[ℝ] ℝ} (h₁ : p ≠ q) (h₂ : p ≠ -q) :
    ∃ x : X, Real.cos (p x) ≠ Real.cos (q x) := by
  by_contra! h
  have hs (x : X) : p x ^ 2 = q x ^ 2 :=
    cos_square fun t => by simpa using h (t • x)
  obtain ⟨x,hx⟩ : ∃ x : X, p x ≠ q x := by
    by_contra! hn
    exact h₁ (LinearMap.ext hn)
  have hpx := (sq_eq_sq_iff_eq_or_eq_neg.mp (hs x)).resolve_left hx
  have hq : q x ≠ 0 := by intro hz; simp [hz] at hpx; exact hx (hpx.trans hz.symm)
  apply h₂
  ext y
  have ht := hs (x+y)
  rw [map_add,map_add,hpx] at ht
  change p y = -q y
  apply mul_left_cancel₀ hq
  nlinarith [hs y]

variable (p q : ι → X →ₗ[ℝ] ℝ)

def response (s : Finset ι) (w : ι → ℝ) (a v : X) : ℝ :=
  ∑ i ∈ s, w i * (Real.cos (p i a) * q i v)

theorem Exact.reject {s : Finset ι} {w : ι → ℝ} (h : Exact (response p q s w))
    (u : X) (b : ℝ) : Exact (response p q s (fun i => 2 * (Real.cos (p i u) - b) * w i)) := by
  convert h.filter u b using 1
  funext a v
  simp only [response, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [map_add,map_add,map_neg,Real.cos_add,Real.cos_add,Real.cos_neg,Real.sin_neg]
  ring

theorem isolate (i : ι) (hs : ∀ j, j ≠ i → p i ≠ p j ∧ p i ≠ -p j)
    (s : Finset ι) (hi : i ∈ s) (w : ι → ℝ) (hw : w i ≠ 0)
    (h : Exact (response p q s w)) : Exact (fun a v => Real.cos (p i a) * q i v) := by
  classical
  have go (t : Finset ι) (hit : i ∉ t) (b : ι → ℝ) (hb : b i ≠ 0)
      (hg : Exact (response p q (insert i t) b)) :
      Exact (fun a v => Real.cos (p i a) * q i v) := by
    induction t using Finset.induction_on generalizing b with
    | empty =>
      apply Exact.unscale hb
      simpa [Exact,response] using hg
    | @insert j t hj ih =>
      have hji : j ≠ i := by intro he; subst j; simp at hit
      obtain ⟨u,hu⟩ := separate (hs j hji).1 (hs j hji).2
      apply ih (fun h => hit (mem_insert_of_mem h))
        (fun k => 2 * (Real.cos (p k u) - Real.cos (p j u)) * b k)
        (mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hu)) hb)
      rw [insert_comm] at hg
      have hj' : j ∉ insert i t := by simp [hj,hji]
      simpa only [Exact,response,sum_insert hj',sub_self,mul_zero,zero_mul,zero_add] using
        Exact.reject p q hg u (Real.cos (p j u))
  exact go (s.erase i) (by simp) w hw (by rwa [insert_erase hi])

/-- One meter for the entire real cosine spectrum suffices. -/
theorem longitudinal [Fintype ι] (sep : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ -p j)
    {c : X → X → ℝ} (hc : Returns c)
    (hr : Reads c (fun a v => ∑ i, Real.cos (p i a) * q i v))
    (i : ι) (hi : p i ≠ 0) (u v : X) : p i u * q i v = p i v * q i u := by
  have he : Exact (response p q univ (fun _ => 1)) := by
    simpa [Exact,response] using hc.exact_of_reads hr
  have hh := isolate p q i (fun j hj => sep i j hj.symm) univ (mem_univ _) _ one_ne_zero he
  obtain ⟨a,ha⟩ := separate hi (by simpa using hi)
  have hf : ∃ x : X, Real.cos (p i x) ≠ Real.cos 0 := ⟨a,by simpa using ha⟩
  exact hh.longitudinal hf u v

end Distinctions.Work
