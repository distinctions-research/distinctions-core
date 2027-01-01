module

public import Distinctions.Observer.LearnerQuantum
public import Mathlib.Data.Matrix.Basic

@[expose] public section

/-!
# Every forbidden output has zero amplitude

The external choice of site and the Kraus index label a term in the
channel expansion. They never enter the learner. Each allowed local
matrix preserves the chosen ray. This condition is stable under arbitrary
finite products on that site. Coherent sums over all received words
are taken before squaring the norm.
-/

noncomputable section
namespace Distinctions.Observer.LearnerGate

open Scheduled Finset

abbrev Site := Matrix Bool Bool ℂ
abbrev Noise := Matrix Word Word ℂ

/-- The chosen computational ray is invariant, possibly with zero amplitude. -/
def Keeps (b : Bool) (A : Site) : Prop := A (!b) b = 0

theorem Keeps.mul {b : Bool} {A B : Site} (ha : Keeps b A) (hb : Keeps b B) :
    Keeps b (A * B) := by
  unfold Keeps at *
  rw [Matrix.mul_apply,Fintype.sum_bool]
  cases b <;> simp_all

theorem Keeps.word {b : Bool} {l : List Site} (h : ∀ A ∈ l, Keeps b A) :
    Keeps b l.prod := by
  induction l with
  | nil => cases b <;> simp [Keeps, Matrix.one_apply]
  | cons a l ih =>
    rw [List.prod_cons]
    exact (h a (by simp)).mul (ih fun B hb => h B (List.mem_cons_of_mem _ hb))

/-- If a channel fixes the pure input, its probability at the opposite
output vanishes. Each individual Kraus column must then preserve the ray. -/
theorem component_keeps {I : Type*} [Fintype I] (b : Bool) (A : I → Site)
    (h : ∑ i, ‖A i (!b) b‖^2 = 0) (i : I) : Keeps b (A i) := by
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖A j (!b) b‖).mp h i (mem_univ _)))

def atSite (A : Site) (f : Fault) : Noise := Matrix.of fun v u =>
  match f with
  | .clean => if v = u then 1 else 0
  | .left => if v.2 = u.2 then A v.1 u.1 else 0
  | .right => if v.1 = u.1 then A v.2 u.2 else 0

/-- Support can include coherent combinations of all three elementary
changes. Their realizability by a single-site channel is unnecessary. -/
def Admissible (b : Bool) (M : Noise) :=
  ∀ u v, M v u ≠ 0 → ∃ f, v = expose b u f

private theorem two {a c b : Bool} {A : Site} (ha : Keeps b A) (hv : A c a ≠ 0) :
    c = a ∨ c = b := by
  unfold Keeps at ha
  cases a <;> cases b <;> cases c <;> simp_all

theorem allowed {b : Bool} {A : Site} (ha : Keeps b A) (f : Fault) :
    Admissible b (atSite A f) := by
  rintro ⟨u,v⟩ ⟨p,q⟩ h
  cases f
  · have he : (p,q) = (u,v) := by
      by_contra hn
      simp [atSite,hn] at h
    exact ⟨.clean,he⟩
  · simp [atSite] at h
    obtain ⟨rfl,hp⟩ := h
    rcases two ha hp with rfl|rfl
    · exact ⟨.clean,rfl⟩
    · exact ⟨.left,rfl⟩
  · simp [atSite] at h
    obtain ⟨rfl,hq⟩ := h
    rcases two ha hq with rfl|rfl
    · exact ⟨.clean,rfl⟩
    · exact ⟨.right,rfl⟩

variable {n : ℕ}

/-- Index jobs by the number still due, in decreasing order. Input
zero is the flush qubit. The last wire value is tested by an arbitrary
complex functional F on the final classical coordinates. -/
def amplitude (U : Equiv.Perm (Wires n)) (A : ℕ → Noise)
    (x y : ℕ → Bool) (F : Word × Address n → ℂ) :
    ℕ → Word × Address n → ℂ
  | 0, s => F s
  | k+1, s => ∑ p : Word, A (k+1) p s.1 *
      (if (U (x k,p,s.2)).1 = y (k+1) then
        amplitude U A x y F k (U (x k,p,s.2)).2 else 0)

def mistakes (x y : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => (if y (k+1) = x (k+1) then 0 else 1) + mistakes x y k

theorem forbidden {U : Equiv.Perm (Wires n)} {ds : Program} {b : Bool}
    {A : ℕ → Noise} (ha : ∀ i, Admissible b (A i))
    (x y : ℕ → Bool) (F : Word × Address n → ℂ)
    {k m : ℕ} {a : Address n} (hw : Works U ds b k a m) (hex : m < mistakes x y k) :
    amplitude U A x y F k (send ds a (x k)) = 0 := by
  induction k generalizing a m with
  | zero => simp [mistakes] at hex
  | succ k ih =>
    rw [amplitude]
    apply sum_eq_zero
    intro p _
    by_cases hz : A (k+1) p (send ds a (x (k+1))).1 = 0
    · rw [hz,zero_mul]
    obtain ⟨f,rfl⟩ := ha (k+1) _ p hz
    obtain ⟨z,a',he,hl,hr⟩ := hw.2 (x (k+1)) f
    change _ * (if (U (x k, _, a)).1 = _ then
      amplitude U A x y F k (U (x k, _, a)).2 else _) = 0
    rw [he]
    dsimp only
    split
    · rename_i hy
      subst z
      rw [mistakes] at hex
      rw [ih hr (by omega),mul_zero]
    · exact mul_zero _

/-- One unitary suffices for every site history and every finite sequence
of local ray-preserving Kraus components per gap. -/
theorem all_words (N m : ℕ) (hm : 0 < m) (b : Bool)
    (l : ℕ → List Site) (hl : ∀ i, ∀ A ∈ l i, Keeps b A)
    (f : ℕ → Fault) (x y : ℕ → Bool) (F : Word × Address (N+1) → ℂ)
    (hex : m < mistakes x y N) :
    let U := gate (policy_systematic N m) (N+1)
    amplitude U (fun i => atSite (l i).prod (f i)) x y F N
      (U (x N,(false,true),start N)).2 = 0 := by
  obtain ⟨h₀,hw,_⟩ := adaptive_gate N m hm
  dsimp only
  rw [h₀]
  exact forbidden (fun i => allowed (Keeps.word (hl i)) (f i)) x y F (hw b) hex

end Distinctions.Observer.LearnerGate
