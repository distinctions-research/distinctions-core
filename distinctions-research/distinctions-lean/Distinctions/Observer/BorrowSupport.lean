module

public import Distinctions.Observer.BorrowPacket
public import Distinctions.Observer.BorrowLaunch

@[expose] public section

/-!
# Exact service for a specified set of legal words

The input space consists of arbitrary complex amplitudes on the
legal words. Restoration uses the inclusion in the physical space:
every forbidden word must have zero amplitude after receipt.
-/

noncomputable section
namespace Distinctions.Observer.Borrow

open Module
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι]

def liftMap (q : ι → Prop) [DecidablePred q] :
    EuclideanSpace ℂ {i // q i} →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun x := (WithLp.equiv 2 (ι → ℂ)).symm (fun i => if h : q i then x ⟨i,h⟩ else 0)
  map_add' x y := by
    ext i
    change (if h : q i then x ⟨i,h⟩ + y ⟨i,h⟩ else 0) =
      (if h : q i then x ⟨i,h⟩ else 0) + (if h : q i then y ⟨i,h⟩ else 0)
    split <;> simp
  map_smul' z x := by
    ext i
    change (if h : q i then z • x ⟨i,h⟩ else 0) = z • (if h : q i then x ⟨i,h⟩ else 0)
    split <;> simp

theorem lifted (q : ι → Prop) [DecidablePred q] (x : EuclideanSpace ℂ {i // q i}) (i : ι) :
    liftMap q x i = if h : q i then x ⟨i,h⟩ else 0 := rfl

def inclusion (q : ι → Prop) [DecidablePred q] :
    EuclideanSpace ℂ {i // q i} →ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  (liftMap q).isometryOfInner (by
    classical
    intro x y
    rw [PiLp.inner_apply,PiLp.inner_apply]
    let f : {i // q i} ↪ ι := ⟨Subtype.val,Subtype.val_injective⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f)) (by
      intro i _ hi
      have hz : ¬q i := fun h => hi (Finset.mem_map.mpr ⟨⟨i,h⟩,Finset.mem_univ _,rfl⟩)
      simp [lifted,hz])]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [lifted,f,i.property])

def restricted (p : ι → ι) (q : ι → Prop) (g : ∀ i, q i → q (p i)) :
    {i // q i} → {i // q i} := fun i => ⟨p i.val,g _ i.property⟩

omit [Fintype ι] in
theorem twice_restricted {p : ι → ι} {q : ι → Prop} (hp : Function.Involutive p)
    (g : ∀ i, q i → q (p i)) : Function.Involutive (restricted p q g) :=
  fun i => Subtype.ext (hp i.val)

/-- The legal-space exchange really carries each amplitude to the
opposite packet, even in the larger coordinates. -/
theorem carry {p : ι → ι} {q : ι → Prop} [DecidablePred q]
    (hp : Function.Involutive p) (g : ∀ i, q i → q (p i))
    (x : EuclideanSpace ℂ {i // q i}) :
    move p hp (inclusion q x) =
      inclusion q (move (restricted p q g) (twice_restricted hp g) x) := by
  ext i
  rw [moved]
  change liftMap q x (p i) = liftMap q _ i
  rw [lifted,lifted]
  by_cases hi : q i
  · rw [dif_pos hi,dif_pos (g i hi),moved]
    rfl
  · have hn : ¬q (p i) := fun h => hi (hp i ▸ g (p i) h)
    rw [dif_neg hi,dif_neg hn]

def Works (p : ι → ι) (hp : Function.Involutive p) (q : ι → Prop) [DecidablePred q]
    (g : ∀ i, q i → q (p i)) : Prop :=
  Machine (move p hp) (move (restricted p q g) (twice_restricted hp g)) (inclusion q)

theorem works_iff {p : ι → ι} {q r : ι → Prop} [DecidablePred q] [DecidablePred r]
    (hp : Function.Involutive p) (g : ∀ i, q i → q (p i)) (h : Representatives p r) :
    Works p hp q g ↔ Fintype.card {i // q i} ≤ Fintype.card {i // r i} := by
  unfold Works
  rw [reversible,permutation_criterion _ _ hp (twice (twice_restricted hp g)) h,finrank_euclideanSpace]

end Distinctions.Observer.Borrow
