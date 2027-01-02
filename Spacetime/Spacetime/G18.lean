module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Basic
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Gravity XVIII. A cyclic list of masks with a symmetric transition label.
The time set can incorporate repeated positions. No group structure is
needed until an application identifies a label with a displacement. -/

namespace Distinctions.Availability
open Finset
variable {T S L : Type} [Fintype T] [DecidableEq S]

def visits (p : T → S) (v : S) : Finset T := univ.filter fun t => p t = v

omit [DecidableEq S] in
theorem side_bound (a : T ≃ T) (p : T → S) (b : S → Bool)
    (flip : ∀ t, b (p (a t)) = !(b (p t))) (U : Finset T)
    (c : Bool) (fixed : ∀ t ∈ U, b (p t) = c) :
    2 * U.card ≤ Fintype.card T := by
  classical
  have d : Disjoint U (U.image a) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy'
    have e := fixed (a x) hy
    rw [flip, fixed x hx] at e
    cases c <;> contradiction
  have h := Finset.card_le_univ (U ∪ U.image a)
  rw [Finset.card_union_of_disjoint d, Finset.card_image_of_injective _ a.injective] at h
  omega

theorem same_mask (a : T ≃ T) (p : T → S) (b : S → Bool)
    (flip : ∀ t, b (p (a t)) = !(b (p t)))
    (fair : ∀ t, Fintype.card T < 4 * (visits p (p t)).card)
    (x y : T) (hxy : b (p x) = b (p y)) : p x = p y := by
  classical
  by_contra h
  have d : Disjoint (visits p (p x)) (visits p (p y)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    exact h ((Finset.mem_filter.mp hz).2.symm.trans (Finset.mem_filter.mp hz').2)
  have s := side_bound a p b flip (visits p (p x) ∪ visits p (p y)) (b (p y)) (by
    intro t ht
    rcases Finset.mem_union.mp ht with hx | hy
    · rw [(Finset.mem_filter.mp hx).2, hxy]
    · rw [(Finset.mem_filter.mp hy).2])
  rw [Finset.card_union_of_disjoint d] at s
  have e := fair x
  have f := fair y
  omega

theorem fair_label (a : T ≃ T) (p : T → S) (b : S → Bool)
    (flip : ∀ t, b (p (a t)) = !(b (p t)))
    (label : S → S → L) (sym : ∀ u v, label u v = label v u)
    (fair : ∀ t, Fintype.card T < 4 * (visits p (p t)).card)
    (x y : T) : label (p x) (p (a x)) = label (p y) (p (a y)) := by
  have eq := same_mask a p b flip fair
  by_cases h : b (p x) = b (p y)
  · rw [eq x y h, eq (a x) (a y) (by rw [flip, flip, h])]
  · have e : b (p x) = b (p (a y)) := by
      rw [flip]
      cases hx : b (p x) <;> cases hy : b (p y) <;> simp_all
    have f : b (p (a x)) = b (p y) := by rw [flip, e, flip]; simp
    rw [eq x (a y) e, eq (a x) y f, sym]

theorem worst_port (a : T ≃ T) (p : T → S) (b : S → Bool)
    (flip : ∀ t, b (p (a t)) = !(b (p t)))
    (label : S → S → L) (sym : ∀ u v, label u v = label v u)
    (x y : T) (unequal : label (p x) (p (a x)) ≠ label (p y) (p (a y))) :
    ∃ t, 4 * (visits p (p t)).card ≤ Fintype.card T := by
  by_contra h
  exact unequal (fair_label a p b flip label sym
    (fun t => Nat.lt_of_not_ge (fun he => h ⟨t,he⟩)) x y)

#print axioms side_bound
#print axioms same_mask
#print axioms fair_label
#print axioms worst_port
end Distinctions.Availability

namespace Distinctions.Contact
/-! Times are relative to t. At x the incoming job before t may be
stationary or arrive from x−1. All names describe observed releases.
The four implications are two-contact returns on each of the two banks. -/
theorem missing_pairs {X : Type} (A : X → X) (past now later : X → X)
    (x : X) (a b c d e f g h : Prop)
    (home : b → f → now x = past x)
    (move : a → g → now (A x) = A (past x))
    (newhome : e → h → later (A x) = now (A x))
    (newmove : c → h → later (A x) = A (now x))
    (ex : f → ¬ d) (ey : g → ¬ d)
    (bad : now (A x) ≠ A (now x)) :
    (¬ g ∧ ¬ e) ∨ (¬ g ∧ ¬ h) ∨ (¬ f ∧ ¬ c) ∨ (¬ g ∧ ¬ d) ∨
    (¬ f ∧ ¬ d) ∨ (¬ d ∧ ¬ b) ∨ (¬ d ∧ ¬ a) := by
  by_cases hg : g
  · have nd := ey hg
    by_cases hf : f
    · by_cases hb : b
      · by_cases ha : a
        · exact False.elim (bad (by rw [move ha hg, home hb hf]))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨nd, ha⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nd, hb⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, nd⟩))))
  · by_cases he : e
    · by_cases hh : h
      · by_cases hf : f
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hg, ex hf⟩)))
        · by_cases hc : c
          · exact False.elim (bad ((newhome he hh).symm.trans (newmove hc hh)))
          · exact Or.inr (Or.inr (Or.inl ⟨hf,hc⟩))
      · exact Or.inr (Or.inl ⟨hg,hh⟩)
    · exact Or.inl ⟨hg,he⟩

/-! Two different partner choices cannot both lead to a clean phase.
Using a general mask-update map allows a direct specialization to XOR. -/
theorem two_hits {X M : Type} (unit : M) (toggle : X → M → M)
    (decode : ∀ i j, toggle j (toggle i unit) = unit → j = i)
    (init : M) (clear : init = unit) (i j : X)
    (again : toggle j (toggle i init) = unit) : j = i := by
  exact decode i j (by simpa only [clear] using again)

def mark {X : Type} [DecidableEq X] (i : X) (p : X → Bool) : X → Bool :=
  fun j => if j = i then !(p j) else p j

theorem mark_unique {X : Type} [DecidableEq X] (i j : X)
    (h : mark j (mark i (fun _ => false)) = (fun _ => false)) : j = i := by
  by_contra hji
  have key := congrFun h j
  simp [mark, hji] at key
#print axioms missing_pairs
#print axioms two_hits
#print axioms mark_unique
end Distinctions.Contact

namespace Distinctions.ThreeCuts
open Finset
/- Three local starts use the same outgoing slots on overlapping horizons.
No metric axioms except the three indicated triangle inequalities are needed. -/
theorem shared_ceiling {T : Type} [DecidableEq T]
    (u v w : Finset T) (d₀ d₁ d₂ : T → Nat)
    (cut : Nat)
    (uv : ∀ t, 2*cut ≤ d₀ t + d₁ t)
    (uw : ∀ t, 2*cut ≤ d₀ t + d₂ t)
    (vw : ∀ t, 2*cut ≤ d₁ t + d₂ t)
    (hu : ∀ t ∈ u, d₀ t < cut)
    (hv : ∀ t ∈ v, d₁ t < cut)
    (hw : ∀ t ∈ w, d₂ t < cut) :
    u.card + v.card + w.card = (u ∪ v ∪ w).card := by
  have duv : Disjoint u v := by
    rw [Finset.disjoint_left]
    intro t h g
    have h₁ := hu t h
    have h₂ := hv t g
    have h₃ := uv t
    omega
  have db : Disjoint (u ∪ v) w := by
    rw [Finset.disjoint_left]
    intro t h g
    have h₁ := hw t g
    rcases Finset.mem_union.mp h with a|b
    · have h₂ := hu t a
      have h₃ := uw t
      omega
    · have h₂ := hv t b
      have h₃ := vw t
      omega
  rw [Finset.card_union_of_disjoint db, Finset.card_union_of_disjoint duv]

theorem some_start (a b c horizon : Nat)
    (total : a + b + c ≤ horizon + 2) :
    3*a ≤ horizon + 2 ∨ 3*b ≤ horizon + 2 ∨ 3*c ≤ horizon + 2 := by omega

#print axioms shared_ceiling
#print axioms some_start
end Distinctions.ThreeCuts
