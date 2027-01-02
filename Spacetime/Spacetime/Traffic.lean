module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith

/-!
# Recursion XVIII, comparison certificates from triples

A feasible encounter has exactly two distinct roles. A certificate must
exclude every rival equivalence relation, including rivals with a different
number of roles. The inputs are observed, aligned triples.
-/
@[expose] public section
namespace Traffic
open Finset

variable {M R S : Type*}
abbrev Word (M : Type*) := M × M × M

def valid (f : M → R) (t : Word M) : Prop :=
  (f t.1 = f t.2.1 ∧ f t.1 ≠ f t.2.2) ∨
  (f t.1 = f t.2.2 ∧ f t.1 ≠ f t.2.1) ∨
  (f t.2.1 = f t.2.2 ∧ f t.1 ≠ f t.2.1)

def fits (T : Finset (Word M)) (f : M → R) : Prop :=
  ∀ t ∈ T, valid f t

theorem double (f : M → R) (x y : M) : valid f (x,x,y) ↔ f x ≠ f y := by
  simp [valid]

theorem fork (f : M → R) (x a b c : M)
    (bc : f b ≠ f c) (ab : f a ≠ f b) (ac : f a ≠ f c)
    (h : valid f (x,a,b)) (k : valid f (x,a,c)) : f x = f a := by
  simp only [valid] at h k
  grind

/-- With length three known, the stream a b b | b b a admits its true
phase, while both shifted phases contain a monochromatic triple. -/
theorem phase (f : M → R) (g : M → S) (a b : M) (ne : f a ≠ f b) :
    valid f (a,b,b) ∧ valid f (b,b,a) ∧ ¬ valid g (b,b,b) := by
  simp [valid, ne, Ne.symm ne]

section Lower
variable [DecidableEq R]

def roles (f : M → R) (t : Word M) : Finset R := {f t.1, f t.2.1, f t.2.2}

theorem two (f : M → R) (t : Word M) (h : valid f t) : (roles f t).card = 2 := by
  unfold roles
  rcases h with ⟨e,n⟩|⟨e,n⟩|⟨e,n⟩
  · rw [← e]
    simp [n]
  · rw [← e]
    simp [n, Ne.symm n]
  · rw [← e]
    simp [n]

def merge (r s : R) (x : R) : R := if x = s then r else x

theorem merge_ok (f : M → R) (r s : R) (t : Word M) (h : valid f t)
    (miss : roles f t ≠ {r,s}) : valid (merge r s ∘ f) t := by
  have inj : Set.InjOn (merge r s) (↑(roles f t) : Set R) := by
    intro a ha b hb e
    by_contra ne
    have sub : ({a,b} : Finset R) ⊆ roles f t := by
      intro z hz
      rcases mem_insert.mp hz with e|e
      · exact e.symm ▸ ha
      · exact (mem_singleton.mp e).symm ▸ hb
    have eq : ({a,b} : Finset R) = roles f t :=
      eq_of_subset_of_card_le sub (by rw [two f t h]; simp [ne])
    apply miss
    rw [← eq]
    ext x
    simp only [mem_insert,mem_singleton]
    unfold merge at e
    split at e <;> split at e <;> grind
  have preserve {x y : M} (hx : f x ∈ roles f t) (hy : f y ∈ roles f t) :
      (merge r s (f x) = merge r s (f y)) ↔ f x = f y :=
    ⟨fun e => inj hx hy e, congrArg _⟩
  have h1 : f t.1 ∈ roles f t := by simp [roles]
  have h2 : f t.2.1 ∈ roles f t := by simp [roles]
  have h3 : f t.2.2 ∈ roles f t := by simp [roles]
  simpa only [valid, Function.comp_apply, ne_eq, preserve h1 h2, preserve h1 h3,
    preserve h2 h3] using h

/-- Merging an unobserved pair preserves every triple. Thus each unordered
role pair needs a separate witness, even with unlimited processing power. -/
theorem lower [Fintype R] (T : Finset (Word M)) (f : M → R)
    (onto : Function.Surjective f) (h : fits T f)
    (unique : ∀ g : M → R, fits T g → ∀ x y, g x = g y → f x = f y) :
    (Fintype.card R).choose 2 ≤ T.card := by
  have sub : powersetCard 2 (univ : Finset R) ⊆ T.image (roles f) := by
    intro p hp
    obtain ⟨r,s,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hp).2
    by_contra absent
    have h' : fits T (merge r s ∘ f) :=
      fun t ht => merge_ok f r s t (h t ht) (fun e => absent (mem_image.mpr ⟨t,ht,e⟩))
    obtain ⟨x,hx⟩ := onto r
    obtain ⟨y,hy⟩ := onto s
    exact ne (hx.symm.trans ((unique _ h' x y (by simp [merge,hx,hy])).trans hy))
  simpa using (card_le_card sub).trans card_image_le

end Lower

section Upper
variable [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R]

/-- A short sample with an exact comparison certificate. A representative
of each class is used to construct the sample. Every rival must agree on
the comparison without being told which marks are representatives. -/
theorem upper (f : M → R) (onto : Function.Surjective f) (many : 3 ≤ Fintype.card R) :
    ∃ T : Finset (Word M), fits T f ∧
      T.card ≤ (Fintype.card R).choose 2 + 2 * (Fintype.card M - Fintype.card R) ∧
      ∀ g : M → S, fits T g → ∀ x y, (g x = g y ↔ f x = f y) := by
  choose rep section_eq using onto
  have rep_inj : Function.Injective rep := Function.LeftInverse.injective section_eq
  let pairs := powersetCard 2 (univ : Finset R)
  have hp (z : ↥pairs) : ∃ a b, a ≠ b ∧ z.val = {a,b} :=
    card_eq_two.mp (mem_powersetCard.mp z.property).2
  choose left right ne eq using hp
  let A := pairs.attach.image (fun z => (rep (left z),rep (left z),rep (right z)))
  have neighbors (r : R) : ∃ b c, r ≠ b ∧ r ≠ c ∧ b ≠ c := by
    have many' : 1 < (univ.erase r).card := by
      rw [card_erase_of_mem (mem_univ _),card_univ]
      omega
    obtain ⟨b,c,hb,hc,bc⟩ := one_lt_card_iff.mp many'
    exact ⟨b,c,Ne.symm (mem_erase.mp hb).1,Ne.symm (mem_erase.mp hc).1,bc⟩
  choose b c ab ac bc using neighbors
  let extra := (univ : Finset M) \ univ.image rep
  let samples := fun (k : R → R) => extra.image (fun x => (x,rep (f x),rep (k (f x))))
  let T := A ∪ (samples b ∪ samples c)
  refine ⟨T,?_,?_,?_⟩
  · have ok (k : R → R) (hd : ∀ r, r ≠ k r) : fits (samples k) f := by
      intro t ht
      obtain ⟨x,_,rfl⟩ := mem_image.mp ht
      simp only [valid,section_eq]
      exact Or.inl ⟨trivial,hd _⟩
    intro t ht
    rcases mem_union.mp ht with ha|hk
    · obtain ⟨z,_,rfl⟩ := mem_image.mp ha
      rw [double, section_eq, section_eq]
      exact ne z
    · exact (mem_union.mp hk).elim (ok b ab t) (ok c ac t)
  · have ha : A.card ≤ (Fintype.card R).choose 2 := by
      refine card_image_le.trans ?_
      rw [card_attach]
      simp [pairs]
    have he : extra.card = Fintype.card M - Fintype.card R := by
      rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ rep_inj,
        card_univ,card_univ]
    have cost (k) : (samples k).card ≤ extra.card := card_image_le
    rw [two_mul,← he]
    exact (card_union_le _ _).trans (Nat.add_le_add ha ((card_union_le _ _).trans
      (Nat.add_le_add (cost b) (cost c))))
  · intro g hg
    have sep : Function.Injective (fun r => g (rep r)) := by
      intro i j e
      by_contra h
      let p : ↥pairs := ⟨{i,j},mem_powersetCard.mpr
        ⟨subset_univ _,card_eq_two.mpr ⟨i,j,h,rfl⟩⟩⟩
      have inp : (rep (left p),rep (left p),rep (right p)) ∈ A :=
        mem_image_of_mem _ (mem_attach pairs p)
      have hn := (double g _ _).mp (hg _ (mem_union_left _ inp))
      have hl : left p ∈ ({i,j} : Finset R) := by
        change left p ∈ p.val
        rw [eq p]
        simp
      have hr : right p ∈ ({i,j} : Finset R) := by
        change right p ∈ p.val
        rw [eq p]
        simp
      simp only [mem_insert,mem_singleton] at hl hr
      change g (rep i) = g (rep j) at e
      apply hn
      rcases hl with h|h <;> rcases hr with k|k <;> rw [h,k] <;> first | exact e | exact e.symm
    have decoded (x : M) : g x = g (rep (f x)) := by
      by_cases hx : x ∈ univ.image rep
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        rw [section_eq]
      have hx' : x ∈ extra := mem_sdiff.mpr ⟨mem_univ _,hx⟩
      have ins (k) : (x, rep (f x), rep (k (f x))) ∈ samples k :=
        mem_image_of_mem _ hx'
      exact fork g x (rep (f x)) (rep (b (f x))) (rep (c (f x)))
        (sep.ne (bc _)) (sep.ne (ab _)) (sep.ne (ac _))
        (hg _ (mem_union_right _ (mem_union_left _ (ins b))))
        (hg _ (mem_union_right _ (mem_union_right _ (ins c))))
    intro x y
    rw [decoded x,decoded y]
    exact sep.eq_iff

end Upper
end Traffic
