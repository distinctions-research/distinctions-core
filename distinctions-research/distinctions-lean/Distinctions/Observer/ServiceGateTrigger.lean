module

public import Distinctions.Observer.ServiceGate
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# An ordinary search with a reversible trigger

The positive tag contains the service parents and outputs. Their
reversals occupy the negative tag. The remaining tag is ordinary.
A single unitary performs every prescribed service operation and keeps
the original search on ordinary columns outside the trigger and its
reversal. Before the first trigger only the reversed test costs error.
-/

noncomputable section
namespace Distinctions.Observer.ServiceGate

open Submodule Finset
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- O is ordinary, A is the forward service tag, D the trigger.
The domain S can use only occupied service parents, leaving the
rest of A available for future outputs. -/
structure Tags (Θ : E ≃ₗᵢ⋆[ℂ] E) (F : E ≃ₗᵢ[ℂ] E) (S : Submodule ℂ E)
    (V : S →ₗᵢ[ℂ] E) (O A D : Submodule ℂ E) : Prop where
  reversal : Function.Involutive Θ
  search : ∀ x, Θ (F (Θ (F x))) = x
  ordinary : ∀ x ∈ O, Θ (F x) ∈ O
  disjoint : A ≤ Oᗮ
  reverse : ∀ x ∈ A, Θ x ∈ (O ⊔ A)ᗮ
  trigger : D ≤ O
  included : D ≤ S
  parents : S ≤ D ⊔ A
  outputs : ∀ s : S, V s ∈ A

variable {Θ : E ≃ₗᵢ⋆[ℂ] E} {F : E ≃ₗᵢ[ℂ] E} {S O A D : Submodule ℂ E}
    {V : S →ₗᵢ[ℂ] E}

def untouched (Θ : E ≃ₗᵢ⋆[ℂ] E) (F : E ≃ₗᵢ[ℂ] E) (O D : Submodule ℂ E) :
    Submodule ℂ E where
  carrier := {x | x ∈ O ∧ x ∈ Dᗮ ∧ Θ (F x) ∈ Dᗮ}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hx',hx''⟩ ⟨hy,hy',hy''⟩
    exact ⟨O.add_mem hx hy, Dᗮ.add_mem hx' hy',
      by rw [map_add,map_add]; exact Dᗮ.add_mem hx'' hy''⟩
  smul_mem' := by
    rintro z x ⟨hx,hx',hx''⟩
    exact ⟨O.smul_mem z hx, Dᗮ.smul_mem z hx',
      by rw [map_smul,Θ.map_smulₛₗ]; exact Dᗮ.smul_mem _ hx''⟩

/-- Execute an arbitrary unitary between visits. It can rearrange
the next input and all spectator registers. -/
def path (G : E ≃ₗᵢ[ℂ] E) (R : ℕ → E ≃ₗᵢ[ℂ] E) (x : E) : ℕ → E
  | 0 => x
  | n+1 => R n (G (path G R x n))

private theorem telescoping (U F : E ≃ₗᵢ[ℂ] E) (R : ℕ → E ≃ₗᵢ[ℂ] E)
    (x : E) (ε : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, ‖U (path F R x i) - F (path F R x i)‖ ≤ ε i) :
    ‖path U R x n - path F R x n‖ ≤ ∑ i ∈ range n, ε i := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [path,path,← map_sub,LinearIsometryEquiv.norm_map,sum_range_succ]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (U (path F R x n)) _).trans ?_
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact add_le_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

variable [FiniteDimensional ℂ E]

/-- Reversal of the trigger could bring nominal inputs into the modified
space. If the trigger has not yet fired, only the projection of the
reverse search input onto D can contribute. -/
private theorem before {U : E ≃ₗᵢ[ℂ] E} (h : Tags Θ F S V O A D)
    (hrev : ∀ y ∈ D, Θ (F y) ∈ Dᗮ)
    (hu : ∀ x ∈ untouched Θ F O D, U x = F x)
    (x : E) (ho : x ∈ O) (hd : x ∈ Dᗮ) :
    ‖U x - F x‖ ≤ 2 * ‖D.orthogonalProjection (Θ (F x))‖ := by
  let p := D.orthogonalProjection (Θ (F x))
  let w := x - Θ (F p)
  have hw : w ∈ untouched Θ F O D := by
    refine ⟨O.sub_mem ho (h.ordinary _ (h.trigger p.property)),
      Dᗮ.sub_mem hd (hrev _ p.property), ?_⟩
    dsimp only [w]
    rw [map_sub,map_sub,h.search]
    exact sub_orthogonalProjection_mem_orthogonal _
  apply (near F _ hu x w hw).trans_eq
  dsimp only [w]
  rw [sub_sub_cancel,Θ.norm_map,F.norm_map]
  rfl

/-- Stationary unitary with microscopic reversal and a false activation
estimate at the first service call. The path hypotheses concern the
nominal process only. -/
theorem tagged (h : Tags Θ F S V O A D) (hrev : ∀ y ∈ D, Θ (F y) ∈ Dᗮ) :
    ∃ U : E ≃ₗᵢ[ℂ] E, (∀ a : S, U a = V a) ∧ (∀ x, Θ (U (Θ x)) = U.symm x) ∧
      (∀ x ∈ untouched Θ F O D, U x = F x) ∧
      ∀ (R : ℕ → E ≃ₗᵢ[ℂ] E) (x : E) (n : ℕ),
        (∀ i < n, path F R x i ∈ O ∧ path F R x i ∈ Dᗮ) →
        ∀ a : S, ‖U (path U R x n) - V a‖ ≤
          2 * (∑ i ∈ range n, ‖D.orthogonalProjection (Θ (F (path F R x i)))‖) +
            ‖path F R x n - a‖ := by
  let W := untouched Θ F O D
  have hw : ∀ x ∈ W, Θ (F x) ∈ W := by
    rintro x ⟨hx,hd,hf⟩
    exact ⟨h.ordinary _ hx, hf, by rw [h.search]; exact hd⟩
  have hs : ∀ a b : S, ⟪(a:E), Θ (V b)⟫_ℂ = 0 := by
    intro a b
    exact (mem_orthogonal _ _).mp (h.reverse _ (h.outputs b)) _
      ((h.parents.trans (sup_le_sup_right h.trigger A)) a.property)
  have hx : ∀ a : S, (a:E) ∈ Wᗮ := by
    intro a
    apply (mem_orthogonal' W _).mpr
    rintro x ⟨ho,hd,_⟩
    obtain ⟨u,hu,v,hv,e⟩ := mem_sup.mp (h.parents a.property)
    rw [← e,inner_add_left,(mem_orthogonal _ _).mp hd _ hu,
      (mem_orthogonal' _ _).mp (h.disjoint hv) x ho, add_zero]
  have hy : ∀ b : S, Θ (V b) ∈ Wᗮ := by
    intro b
    apply (mem_orthogonal W _).mpr
    rintro x ⟨ho,_,_⟩
    exact (mem_orthogonal _ _).mp (h.reverse _ (h.outputs b)) x (mem_sup_left ho)
  obtain ⟨U,hu,hw',hr⟩ := reversible Θ F S W V h.reversal h.search hw hs hx hy
  refine ⟨U,hu,hr,hw',?_⟩
  intro R x n hn a
  rw [← hu, ← map_sub,U.norm_map,mul_sum]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (path F R x n) _).trans
  refine add_le_add ?_ le_rfl
  exact telescoping U F R x _ n fun i hi => before h hrev hw' _ (hn i hi).1 (hn i hi).2

end Distinctions.Observer.ServiceGate
