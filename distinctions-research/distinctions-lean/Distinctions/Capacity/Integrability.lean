module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Recovering a potential from oriented differences

An active edge from i to j reports w(i,j), interpreted as the value
at j minus the value at i. All walks are finite. The graph itself need
not be finite or connected. Each connected component may choose its
own origin.
-/
namespace Distinctions.Capacity
open Relation
variable {ι : Type*} {E : ι → ι → Prop} {w : ι → ι → ℝ}

/-- A walk records the sum along its oriented edges, including multiplicity. -/
inductive Walk (E : ι → ι → Prop) (w : ι → ι → ℝ) (i : ι) : ι → ℝ → Prop
  | nil : Walk E w i i 0
  | step {j k r} : Walk E w i j r → E j k → Walk E w i k (r + w j k)

def Conservative (E : ι → ι → Prop) (w : ι → ι → ℝ) : Prop :=
  ∀ i r, Walk E w i i r → r = 0

def Potential (E : ι → ι → Prop) (w : ι → ι → ℝ) (f : ι → ℝ) : Prop :=
  ∀ i j, E i j → w i j = f j - f i

def Connected (E : ι → ι → Prop) : Prop :=
  ∀ i j, ReflTransGen E i j

theorem along {α : Type*} (f : ι → α) (h : ∀ i j, E i j → f i = f j)
    {i j} (p : ReflTransGen E i j) : f i = f j := by
  induction p with
  | refl => rfl
  | tail _ e ih => exact ih.trans (h _ _ e)

namespace Walk
variable {i j k : ι} {r s : ℝ}

theorem single (h : E i j) : Walk E w i j (w i j) := by
  simpa using (Walk.nil (w:=w)).step h

theorem exists_sum (p : ReflTransGen E i j) : ∃ r, Walk E w i j r := by
  induction p with
  | refl => exact ⟨_,.nil⟩
  | tail _ e ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,h.step e⟩

theorem append (h : Walk E w i j r) (h' : Walk E w j k s) : Walk E w i k (r+s) := by
  induction h' with
  | nil => simpa using h
  | step _ e ih => simpa only [add_assoc] using ih.step e

theorem telescopes {f : ι → ℝ} (h : Walk E w i j r) (hf : Potential E w f) :
    r = f j - f i := by
  induction h with
  | nil => exact (sub_self _).symm
  | step _ e ih => rw [ih,hf _ _ e]; linarith

theorem unique_sum (hc : Conservative E w) (p : ReflTransGen E j i)
    (h : Walk E w i j r) (h' : Walk E w i j s) : r = s := by
  obtain ⟨u,hu⟩ := exists_sum (w:=w) p
  exact add_right_cancel ((hc _ _ (h.append hu)).trans (hc _ _ (h'.append hu)).symm)

end Walk

private theorem backwards (hs : Symmetric E) {i j} (p : ReflTransGen E i j) :
    ReflTransGen E j i := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.head (hs e)

/-- No prior antisymmetry of the data is needed. Two-step loops test it. -/
theorem conservative_iff (hs : Symmetric E) :
    Conservative E w ↔ ∃ f, Potential E w f := by
  constructor
  · intro hc
    let s : Setoid ι := ⟨ReflTransGen E,⟨fun _ => .refl,backwards hs,fun p q => p.trans q⟩⟩
    let root (i : ι) := (Quotient.mk s i).out
    have hr (i : ι) : ReflTransGen E (root i) i :=
      @Quotient.exact ι s _ _ (Quotient.out_eq (Quotient.mk s i))
    choose f hf using fun i => Walk.exists_sum (w:=w) (hr i)
    refine ⟨f,fun i j e => ?_⟩
    have he : root i = root j :=
      congrArg Quotient.out (@Quotient.sound ι s i j (ReflTransGen.single e))
    have hw := (hf i).step e
    rw [he] at hw
    have hu := Walk.unique_sum hc (backwards hs (hr j)) hw (hf j)
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hu)
  · rintro ⟨f,hf⟩ i r h
    exact (h.telescopes hf).trans (sub_self _)

end Distinctions.Capacity
