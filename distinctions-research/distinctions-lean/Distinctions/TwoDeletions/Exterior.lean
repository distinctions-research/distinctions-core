module

public import Distinctions.TwoDeletions.Pairs

@[expose] public section

/-!
# Counting exterior vertices in the transversal graph

Fix e. Any exterior vertex t outside Wₑ and Bₑ lies on some pair
{t,f(t)} with f(t) in Wₑ. For each occupied anchor k, the witness
against {t,k} must pay for one vertex of Bₑ, every other member of
the fiber at k, and one vertex for each other occupied anchor.
If b anchors are occupied and witnesses have size at most d, this
leaves at most d+1−b members per fiber.
-/

namespace Distinctions.TwoDeletions.Pairs
open Finset

variable {I V : Type} [Fintype I] [DecidableEq V] (P : Pairs I V)

def exterior (e : I) := P.U \ (P.W e ∪ P.B e)

theorem exterior_spec {e : I} {x : V} :
    x ∈ P.exterior e ↔ x ∈ P.U ∧ x ∉ P.W e ∧ x ∉ P.B e := by
  simp [exterior]

theorem U_size (e : I) :
    P.U.card = (P.exterior e).card + ((P.W e).card + 2) := by
  have hsub : P.W e ∪ P.B e ⊆ P.U := union_subset (P.W_sub e) (P.B_sub e)
  have hu := card_union_of_disjoint (show Disjoint (P.W e) (P.B e) from
    disjoint_left.mpr (fun _ hx hy => P.avoids e hy hx))
  have h := card_le_card hsub
  unfold exterior
  rw [card_sdiff_of_subset hsub]
  have := P.two e
  omega

/-- A pair exposing an exterior site must be anchored in Wₑ. -/
theorem attached {e : I} {t : V} (ht : t ∈ P.exterior e) :
    ∃ i x, x ∈ P.W e ∧ P.B i = {t,x} := by
  obtain ⟨hu,hw,hb⟩ := P.exterior_spec.mp ht
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
  have hne : e ≠ i := fun he => hb (he.symm ▸ hi)
  obtain ⟨x,hx,hxi⟩ := P.hit e i hne
  exact ⟨i,x,hx,P.B_eq hi hxi (fun he => hw (he.symm ▸ hx))⟩

private theorem fiber_bound {d : ℕ} (hr : ∀ i, (P.W i).card ≤ d)
    {e : I} {f : V → V} (hf : ∀ t ∈ P.exterior e,
      f t ∈ P.W e ∧ ∃ i, P.B i = {t,f t}) {k : V} (hk : k ∈ (P.exterior e).image f) :
    ((P.exterior e).filter (fun t => f t = k)).card + ((P.exterior e).image f).card ≤ d+1 := by
  let T := P.exterior e
  obtain ⟨t,ht,heq⟩ := mem_image.mp hk
  obtain ⟨hk',i,hi⟩ := hf t ht
  rw [heq] at hi hk'
  have htB : t ∈ P.B i := by simp [hi]
  have hkB : k ∈ P.B i := by simp [hi]
  have hie : i ≠ e := fun h => (P.exterior_spec.mp ht).2.2 (h ▸ htB)
  obtain ⟨z,hz,hze⟩ := P.hit i e hie
  let D := (P.W i).erase z
  have hs : ∀ x ∈ T, x ≠ t → x ∈ D ∨ f x ∈ D := by
    intro x hx hxt
    obtain ⟨hw,j,hj⟩ := hf x hx
    have hx' := P.exterior_spec.mp hx
    have hne : i ≠ j := by
      intro h
      have hxi : x ∈ P.B i := by rw [h,hj]; simp
      rw [hi,mem_insert,mem_singleton] at hxi
      exact hx'.2.1 ((hxi.resolve_left hxt).symm ▸ hk')
    obtain ⟨v,hv,hvj⟩ := P.hit i j hne
    rw [hj,mem_insert,mem_singleton] at hvj
    rcases hvj with rfl|rfl
    · exact .inl (mem_erase.mpr ⟨fun h => hx'.2.2 (h.symm ▸ hze),hv⟩)
    · exact .inr (mem_erase.mpr ⟨fun h => P.avoids e hze (h ▸ hw),hv⟩)
  let F := T.filter (fun x => f x = k)
  let K := T.image f
  let g : V → V := fun x => if x ∈ T ∧ f x ≠ k then f x else x
  have hlu : (F.erase t) ∪ (K.erase k) ⊆ D.image g := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨hxt,hx'⟩ := mem_erase.mp hx
      obtain ⟨hT,hf'⟩ := mem_filter.mp hx'
      have hd := (hs x hT hxt).resolve_right (fun h =>
        P.avoids i hkB (hf' ▸ (mem_erase.mp h).2))
      exact mem_image.mpr ⟨x,hd,by simp [g,hf']⟩
    · obtain ⟨hxk,hx'⟩ := mem_erase.mp hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx'
      have hat : a ≠ t := fun h => hxk (h ▸ heq)
      rcases hs a ha hat with h|h
      · exact mem_image.mpr ⟨a,h,by simp [g,ha,hxk]⟩
      · have hout : f a ∉ T := fun h' => (P.exterior_spec.mp h').2.1 (hf a ha).1
        exact mem_image.mpr ⟨f a,h,by simp [g,hout]⟩
  have hd : Disjoint (F.erase t) (K.erase k) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_erase.mp hx').2
    have hT := (mem_filter.mp (mem_erase.mp hx).2).1
    exact (P.exterior_spec.mp hT).2.1 (hf a ha).1
  have hc := (card_le_card hlu).trans card_image_le
  rw [card_union_of_disjoint hd] at hc
  have ht' : t ∈ F := mem_filter.mpr ⟨ht,heq⟩
  have h1 := card_erase_add_one ht'
  have h2 := card_erase_add_one (show k ∈ K from hk)
  have h3 : D.card + 1 = (P.W i).card := card_erase_add_one hz
  change F.card + K.card ≤ d+1
  have := hr i
  omega

theorem exterior_product {d : ℕ} (hr : ∀ i, (P.W i).card ≤ d) (e : I) :
    ∃ b : ℕ, (P.exterior e).card + b*b ≤ b*(d+1) := by
  classical
  have h : ∀ t : V, ∃ x, t ∈ P.exterior e → x ∈ P.W e ∧ ∃ i, P.B i = {t,x} := by
    intro t
    by_cases ht : t ∈ P.exterior e
    · obtain ⟨i,x,hx,hi⟩ := P.attached ht
      exact ⟨x,fun _ => ⟨hx,i,hi⟩⟩
    · exact ⟨t,fun h' => (ht h').elim⟩
  choose f hf using h
  let T := P.exterior e
  let K := T.image f
  refine ⟨K.card,?_⟩
  have hs := sum_le_card_nsmul K (fun k =>
      (T.filter (fun t => f t = k)).card + K.card) (d+1)
    (fun _ hk => P.fiber_bound hr hf hk)
  have hfib := sum_fiberwise_of_maps_to (s := T) (t := K) (g := f)
    (fun _ hx => mem_image_of_mem _ hx) (fun _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul,mul_one] at hfib
  rw [sum_add_distrib,hfib,sum_const] at hs
  simpa only [smul_eq_mul] using hs

theorem exterior_le {d : ℕ} (hr : ∀ i, (P.W i).card ≤ d) (e : I) :
    4 * (P.exterior e).card ≤ (d+1)^2 := by
  obtain ⟨b,hb⟩ := P.exterior_product hr e
  rcases le_total (2*b) (d+1) with h | h <;> nlinarith only [hb, Nat.mul_le_mul_left (2*b) h, Nat.mul_le_mul_left (d+1) h]

end Distinctions.TwoDeletions.Pairs
