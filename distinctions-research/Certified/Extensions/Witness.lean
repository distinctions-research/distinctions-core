module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

/-! # Shortest distinguishing word via reachable spans
Finding a distinguishing experiment §3. The compressed sets contain
actual reachable vectors. No assumption about sign matrices is needed.
The choice of basis is abstract. No run time is claimed in this file. -/
namespace Distinctions.Witness
open Submodule

variable {A V : Type} [AddCommGroup V] [Module ℚ V]
variable (T : A → V →ₗ[ℚ] V) (v : V)

def run : List A → V
  | [] => v
  | a :: w => T a (run w)

def step (s : Set V) : Set V := {x | ∃ a y, y ∈ s ∧ T a y = x}

noncomputable def thin (s : Set V) : Set V :=
  (exists_linearIndependent ℚ s).choose

theorem thin_spec (s : Set V) :
    thin s ⊆ s ∧ span ℚ (thin s) = span ℚ s ∧
    LinearIndependent ℚ (fun x : thin s => (x : V)) :=
  (exists_linearIndependent ℚ s).choose_spec

noncomputable def panel : ℕ → Set V
  | 0 => {v}
  | n+1 => thin (step T (panel n))

theorem independent (n : ℕ) :
    LinearIndependent ℚ (fun x : panel T v (n+1) => (x : V)) :=
  (thin_spec _).2.2

/-- Every retained vector comes with an experiment of the stated length. -/
theorem tagged (n : ℕ) (x : V) (hx : x ∈ panel T v n) :
    ∃ w : List A, w.length = n ∧ run T v w = x := by
  induction n generalizing x with
  | zero =>
    change x = v at hx
    exact ⟨[],rfl,hx.symm⟩
  | succ n ih =>
    obtain ⟨a,y,hy,rfl⟩ := (thin_spec (step T (panel T v n))).1 hx
    obtain ⟨w,hw,rfl⟩ := ih y hy
    exact ⟨a::w,by simp [hw],rfl⟩

/-- Products discarded in any earlier round remain in the current span. -/
theorem spans (w : List A) : run T v w ∈ span ℚ (panel T v w.length) := by
  induction w with
  | nil => exact subset_span (by simp [panel,run])
  | cons a w ih =>
    simp only [List.length_cons, panel, (thin_spec _).2.1,run]
    let P := span ℚ (step T (panel T v w.length))
    have h : span ℚ (panel T v w.length) ≤ P.comap (T a) := by
      apply span_le.mpr
      intro y hy
      exact show T a y ∈ P from subset_span ⟨a,y,hy,rfl⟩
    exact h ih

theorem test (L : V →ₗ[ℚ] ℚ) (n : ℕ) :
    (∃ w : List A, w.length = n ∧ L (run T v w) ≠ 0) ↔
    ∃ x ∈ panel T v n, L x ≠ 0 := by
  constructor
  · rintro ⟨w,rfl,hw⟩
    by_contra! h
    have hz : span ℚ (panel T v w.length) ≤ LinearMap.ker L := span_le.mpr
      (fun x hx => LinearMap.mem_ker.mpr (h x hx))
    exact hw (LinearMap.mem_ker.mp (hz (spans T v w)))
  · rintro ⟨x,hx,hL⟩
    obtain ⟨w,hw,rfl⟩ := tagged T v n x hx
    exact ⟨w,hw,hL⟩

theorem first_even (L : V →ₗ[ℚ] ℚ) (n : ℕ) (even : n % 2 = 0)
    (hit : ∃ x ∈ panel T v n, L x ≠ 0)
    (prev : ∀ m < n, m%2 = 0 → ∀ x ∈ panel T v m, L x = 0) :
    ∃ w : List A, w.length = n ∧ w.length%2 = 0 ∧ L (run T v w) ≠ 0 ∧
      ∀ u : List A, u.length%2 = 0 → L (run T v u) ≠ 0 → w.length ≤ u.length := by
  obtain ⟨w,hw,hit'⟩ := (test T v L n).mpr hit
  refine ⟨w,hw,hw.symm ▸ even,hit',?_⟩
  intro u hu hl
  rw [hw]
  by_contra! lt
  obtain ⟨x,hx,hne⟩ := (test T v L u.length).mp ⟨u,rfl,hl⟩
  exact hne (prev _ lt hu x hx)

variable {I : Type}
def multiply (u : I → ℚ) : (I → ℚ) →ₗ[ℚ] (I → ℚ) where
  toFun x i := u i * x i
  map_add' x y := by funext i; exact mul_add _ _ _
  map_smul' c x := by funext i; exact mul_left_comm _ _ _

theorem diagonal (u : A → I → ℚ) (w : List A) (i : I) :
    run (fun a => multiply (u a)) (fun _ => 1) w i = (w.map (fun a => u a i)).prod := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change u a i * _ = _
    rw [ih, List.map_cons, List.prod_cons]
end Distinctions.Witness
