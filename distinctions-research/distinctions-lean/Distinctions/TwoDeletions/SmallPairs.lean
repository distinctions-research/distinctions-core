module

public import Distinctions.TwoDeletions.Exterior

@[expose] public section

/-!
# Witnesses of size two

For Wₑ = {x,y}, the small pairs other than e are covered by the two
stars at x and y. Neither star can have more than three members, and
they cannot be disjoint triples. More than two exterior sites force
one star to be empty.
-/

namespace Distinctions.TwoDeletions.Pairs
open Finset

variable {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V] (P : Pairs I V)

omit [Fintype I] [DecidableEq I] in
private theorem fan_id {C : Finset I} {x : V} (h : ∀ i ∈ C, x ∈ P.B i) :
    P.fan C x = C := by
  ext i
  exact ⟨fun hi => (mem_filter.mp hi).1, fun hi => mem_filter.mpr ⟨hi,h i hi⟩⟩

private theorem two_stars (x y : V) :
    (P.fan P.small x ∪ P.fan P.small y).card ≤ 5 := by
  let X := P.fan P.small x
  let Y := P.fan P.small y
  have hx : X.card ≤ 3 := P.fan_small x
  have hy : Y.card ≤ 3 := P.fan_small y
  have hc := card_union_add_card_inter X Y
  change (X ∪ Y).card ≤ 5
  apply Classical.byContradiction
  intro hn
  have hd : ∀ i ∈ X, i ∉ Y := by
    intro i hi hi'
    have hpos : 0 < (X ∩ Y).card := card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,hi'⟩⟩
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨hsi,hxi⟩ := mem_filter.mp hi
  have hwi := P.small_iff.mp hsi
  have hyi : y ∈ P.W i := by
    apply Classical.byContradiction
    intro hno
    have hle := P.fan_cover (C := Y) hno
      (fun j hj => P.hit i j (fun he => hd i hi (he.symm ▸ hj)))
    rw [P.fan_id (C := Y) (x := y) (fun _ hj => (mem_filter.mp hj).2)] at hle
    omega
  have hno : x ∉ (P.W i).erase y := fun h => P.avoids i hxi (mem_erase.mp h).2
  have hhit : ∀ j ∈ X.erase i, ∃ z ∈ (P.W i).erase y, z ∈ P.B j := by
    intro j hj
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    obtain ⟨z,hz,hzj⟩ := P.hit i j hne.symm
    have hzy : z ≠ y := fun he =>
      hd j hj' (mem_filter.mpr ⟨(mem_filter.mp hj').1,he ▸ hzj⟩)
    exact ⟨z,mem_erase.mpr ⟨hzy,hz⟩,hzj⟩
  have hle := P.fan_cover hno hhit
  rw [P.fan_id (C := X.erase i) (x := x) (fun _ hj => (mem_filter.mp (mem_erase.mp hj).2).2),
    card_erase_of_mem hi,card_erase_of_mem hyi] at hle
  omega

theorem small_six {e : I} (he : (P.W e).card = 2) : P.small.card ≤ 6 := by
  obtain ⟨x,y,_,hxy⟩ := card_eq_two.mp he
  exact (card_le_card (P.two_fans hxy)).trans
    ((card_insert_le _ _).trans (Nat.succ_le_succ (P.two_stars _ _)))

omit [DecidableEq I] in
/-- With at least three exterior sites, a small pair through an anchor
must itself contain *every* exterior neighbor of that anchor. -/
private theorem forces_edge {e i : I} {x y : V} (he : P.W e = {x,y})
    (hb : 3 ≤ (P.exterior e).card) (hi : i ∈ P.fan P.small x)
    {t : V} (ht : t ∈ P.exterior e) {j : I} (hj : P.B j = {t,x}) :
    t ∈ (P.B i).erase x := by
  obtain ⟨hsi,hxi⟩ := mem_filter.mp hi
  have hwi := P.small_iff.mp hsi
  have hx : x ∈ P.W e := by simp [he]
  have hy : y ∈ P.W e := by simp [he]
  have hie : i ≠ e := fun h => P.avoids e (h ▸ hxi) hx
  obtain ⟨z,hz,hze⟩ := P.hit i e hie
  have htx : t ≠ x := fun h => (P.exterior_spec.mp ht).2.1 (h.symm ▸ hx)
  by_cases hij : i = j
  · exact mem_erase.mpr ⟨htx,by rw [hij,hj]; simp⟩
  obtain ⟨u,hu,huj⟩ := P.hit i j hij
  rw [hj,mem_insert,mem_singleton] at huj
  have hut : u = t := huj.resolve_right (fun h => P.avoids i hxi (h ▸ hu))
  have htw : t ∈ P.W i := hut ▸ hu
  have htz : t ≠ z := fun h => (P.exterior_spec.mp ht).2.2 (h.symm ▸ hze)
  have hyi : y ∉ P.W i := by
    intro hyw
    have hle := card_erase_of_mem hz
    have heq : y = t := card_le_one.mp (show ((P.W i).erase z).card ≤ 1 by omega)
      y (mem_erase.mpr ⟨fun h => P.avoids e hze (h ▸ hy),hyw⟩)
      t (mem_erase.mpr ⟨htz,htw⟩)
    exact (P.exterior_spec.mp ht).2.1 (heq ▸ hy)
  have hsub : P.exterior e ⊆ (P.B i).erase x ∪ (P.W i).erase z := by
    intro v hv
    obtain ⟨k,a,ha,hk⟩ := P.attached hv
    by_cases hik : i = k
    · exact mem_union_left _ (mem_erase.mpr ⟨fun h =>
        (P.exterior_spec.mp hv).2.1 (h.symm ▸ hx), by rw [hik,hk]; simp⟩)
    obtain ⟨w,hw,hwk⟩ := P.hit i k hik
    rw [hk,mem_insert,mem_singleton] at hwk
    have hwv : w = v := hwk.resolve_right (fun h => by
      rw [he,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact P.avoids i hxi (h ▸ hw)
      · exact hyi (h ▸ hw))
    exact mem_union_right _ (mem_erase.mpr ⟨fun h =>
      (P.exterior_spec.mp hv).2.2 (h.symm ▸ hze),hwv ▸ hw⟩)
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_erase_of_mem hxi,P.two,card_erase_of_mem hz] at hle
  omega

theorem small_four {e : I} (he : (P.W e).card = 2) (hb : 3 ≤ (P.exterior e).card) :
    P.small.card ≤ 4 := by
  obtain ⟨x,y,_,hxy⟩ := card_eq_two.mp he
  have hle := (card_le_card (P.two_fans hxy)).trans (card_insert_le _ _)
  rcases (P.fan P.small x).eq_empty_or_nonempty with h|⟨i,hi⟩
  · rw [h,empty_union] at hle
    exact hle.trans (Nat.succ_le_succ (P.fan_small y))
  rcases (P.fan P.small y).eq_empty_or_nonempty with h|⟨j,hj⟩
  · rw [h,union_empty] at hle
    exact hle.trans (Nat.succ_le_succ (P.fan_small x))
  have hsub : P.exterior e ⊆ (P.B i).erase x ∪ (P.B j).erase y := by
    intro t ht
    obtain ⟨k,a,ha,hk⟩ := P.attached ht
    rw [hxy,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact mem_union_left _ (P.forces_edge hxy hb hi ht hk)
    · exact mem_union_right _ (P.forces_edge (hxy.trans (pair_comm _ _)) hb hj ht hk)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_erase_of_mem (mem_filter.mp hi).2,P.two,
    card_erase_of_mem (mem_filter.mp hj).2,P.two] at hc
  omega

end Distinctions.TwoDeletions.Pairs
