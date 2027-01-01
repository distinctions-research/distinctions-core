module

public import Distinctions.Observer.RenewalCell
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Reading block boundaries from the marks alone

A gap of five starts the candidate. All six subsequent gaps are
shorter. Two candidates cannot overlap except on a fixed endpoint.
-/

namespace Distinctions.Observer.Renewal

abbrev Tape := ℤ → Bool
def Fits (t : Tape) (k : ℤ) (p : Pair) :=
  ∀ i : ℕ, i ≤ 25 → t (k+i) = glyph p i
def Active (t : Tape) (k : ℤ) := ∃ p, Fits t k p
def Covers (t : Tape) (i k : ℤ) := Active t k ∧ k ≤ i ∧ i < k+25

def Window (t : Tape) (k : ℤ) : Prop :=
  (t k = true → t (k+1) = false ∧ t (k+2) = false) ∧
  ∃ j : Fin 5, t (k+j.val) = true
def Legal (t : Tape) := ∀ k, Window t k

theorem endpoints (p : Pair) : glyph p 0 = true ∧ glyph p 25 = true := ⟨rfl,rfl⟩

set_option maxHeartbeats 1400000 in
theorem interiors : ∀ a b : Trit, ∀ i : Fin 24,
    glyph (a,b) (i.val+1) = true →
    ∃ d : Fin 4, glyph (a,b) (i.val+1+(d.val+1)) = true ∧
       i.val+1+(d.val+1) ≤ 25 := by decide

set_option maxHeartbeats 1400000 in
theorem checks : ∀ a b : Trit, ∀ i : Fin 23,
    glyph (a,b) i.val = true →
    glyph (a,b) (i.val+1) = false ∧ glyph (a,b) (i.val+2) = false := by decide

set_option maxHeartbeats 1400000 in
theorem meets : ∀ a b : Trit, ∀ i : Fin 22,
    ∃ d : Fin 5, glyph (a,b) (i.val+d.val) = true := by decide

theorem fringe : ∀ i : Fin 26, i.val ≤ 4 ∨ 23 ≤ i.val →
    ∀ a b : Trit, glyph (a,b) i.val = glyph (0,0) i.val := by decide

theorem count_marks : ∀ a b : Trit,
    (∑ i : Fin 25, (glyph (a,b) i.val).toNat) = 7 := by decide

variable {t : Tape} {k l i : ℤ} {p q : Pair}

theorem Fits.unique (h : Fits t k p) (g : Fits t k q) : p = q :=
  code_unique p q (fun n hn => (h n (by omega)).symm.trans (g n (by omega)))

theorem Fits.start (h : Fits t k p) : t k = true := by
  simpa using (h 0 (by decide)).trans (endpoints p).1

theorem Fits.separated (h : Fits t k p) (g : Fits t l q) (hk : k < l) :
    k + 25 ≤ l := by
  by_contra bad
  let a : Fin 24 := ⟨(l-k-1).toNat,by omega⟩
  have ha : k + ((a.val+1 : ℕ):ℤ) = l := by dsimp [a]; omega
  have ht := h (a.val+1) (by omega)
  rw [ha,g.start] at ht
  obtain ⟨d,hd,hle⟩ := interiors p.1 p.2 a ht.symm
  have blank : glyph q (d.val+1) = false := by
    simp [glyph,show d.val+1 < 5 by omega]
  have hh := (g (d.val+1) (by omega)).trans blank
  have hit := (h _ hle).trans hd
  rw [show k + ((a.val+1+(d.val+1) : ℕ):ℤ) = l + ((d.val+1 : ℕ):ℤ) by omega, hh] at hit
  contradiction

theorem Covers.unique (h : Covers t i k) (g : Covers t i l) : k = l := by
  obtain ⟨⟨_,u⟩,_,_⟩ := h
  obtain ⟨⟨_,v⟩,_,_⟩ := g
  rcases lt_trichotomy k l with h|h|h
  · have := u.separated v h
    omega
  · exact h
  · have := v.separated u h
    omega

end Distinctions.Observer.Renewal
