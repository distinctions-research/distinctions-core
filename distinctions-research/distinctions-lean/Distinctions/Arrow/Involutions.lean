module

public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# Enumerating all involutions without repetition

The first remaining element is either fixed or exchanged with one of
the others. Remove this orbit and recurse, using an explicit fuel counter
so that the concrete checks reduce in the kernel.
-/

namespace Distinctions.Arrow

variable {α : Type*} [DecidableEq α]

def pairOff (a b : α) (f : α → α) (x : α) : α :=
  if x = a then b else if x = b then a else f x

def enumerate : ℕ → List α → List (α → α)
  | 0, _ => [id]
  | _ + 1, [] => [id]
  | n + 1, a :: t =>
    (a :: t).flatMap fun b => (enumerate n (t.erase b)).map (pairOff a b)

@[simp] theorem pairOff_left (a b : α) (f : α → α) : pairOff a b f a = b := by
  simp [pairOff]

@[simp] theorem pairOff_right (a b : α) (f : α → α) : pairOff a b f b = a := by
  by_cases h : b = a <;> simp [pairOff, h]

private theorem pairOff_involutive {a b : α} {f : α → α}
    (hf : Function.Involutive f) (ha : f a = a) (hb : f b = b) :
    Function.Involutive (pairOff a b f) := by
  intro x
  by_cases hxa : x = a
  · subst x; simp
  by_cases hxb : x = b
  · subst x; simp
  have hfa : f x ≠ a := fun he => hxa (hf.injective (he.trans ha.symm))
  have hfb : f x ≠ b := fun he => hxb (hf.injective (he.trans hb.symm))
  simp [pairOff, hxa, hxb, hfa, hfb, hf x]

/-- Every output is an involution that is the identity off the given list. -/
theorem enumerate_sound {n : ℕ} {s : List α} (hs : s.Nodup)
    {f : α → α} (hf : f ∈ enumerate n s) :
    Function.Involutive f ∧ ∀ x ∉ s, f x = x := by
  induction n generalizing s f with
  | zero =>
    simp only [enumerate, List.mem_singleton] at hf
    subst f
    exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | succ n ih =>
    cases s with
    | nil =>
      simp only [enumerate, List.mem_singleton] at hf
      subst f
      exact ⟨fun _ => rfl, fun _ _ => rfl⟩
    | cons a t =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.mp hs
      rw [enumerate, List.mem_flatMap] at hf
      obtain ⟨b, hb, hmap⟩ := hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmap
      obtain ⟨hinv, hfix⟩ := ih (ht.erase b) hg
      constructor
      · exact pairOff_involutive hinv
          (hfix a fun h => ha (List.mem_of_mem_erase h))
          (hfix b (by simp [ht.mem_erase_iff]))
      · intro x hx
        have hxa : x ≠ a := fun he => hx (by simp [he])
        have hxb : x ≠ b := fun he => hx (he.symm ▸ hb)
        have hxt : x ∉ t.erase b :=
          fun h => hx (List.mem_cons_of_mem _ (List.mem_of_mem_erase h))
        simp [pairOff, hxa, hxb, hfix x hxt]

/-- Completeness on a closed subset. For a two-cycle, involutivity keeps
the remaining elements inside the list with that cycle removed. -/
theorem enumerate_complete {n : ℕ} (s : List α) (hs : s.Nodup) (hn : s.length ≤ n)
    (f : α → α) (hf : Function.Involutive f) (hc : ∀ x ∈ s, f x ∈ s) :
    ∃ g ∈ enumerate n s, ∀ x ∈ s, g x = f x := by
  induction n generalizing s with
  | zero =>
    have he : s = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    subst s
    exact ⟨id, by simp [enumerate], by simp⟩
  | succ n ih =>
    cases s with
    | nil => exact ⟨id, by simp [enumerate], by simp⟩
    | cons a t =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.mp hs
      have hlen : (t.erase (f a)).length ≤ n :=
        List.length_erase_le.trans (Nat.le_of_succ_le_succ hn)
      have hclosed : ∀ x ∈ t.erase (f a), f x ∈ t.erase (f a) := by
        intro x hx
        have hxt := List.mem_of_mem_erase hx
        have hfx : f x ∈ a :: t := hc x (List.mem_cons_of_mem _ hxt)
        have hxa : x ≠ a := fun h => ha (h ▸ hxt)
        have hne := hf.injective.ne hxa
        rw [List.mem_erase_of_ne hne]
        rcases List.mem_cons.mp hfx with he | he
        · have hxb : x = f a := (hf x).symm.trans (congrArg f he)
          exact ((ht.mem_erase_iff.mp hx).1 hxb).elim
        · exact he
      obtain ⟨g, hg, he⟩ := ih _ (ht.erase _) hlen hclosed
      refine ⟨pairOff a (f a) g, ?_, ?_⟩
      · rw [enumerate, List.mem_flatMap]
        exact ⟨f a, hc a (by simp), List.mem_map.mpr ⟨g, hg, rfl⟩⟩
      · intro x hx
        by_cases hxa : x = a
        · subst x; simp
        by_cases hxb : x = f a
        · subst x; simp [hf a]
        have hxt := (List.mem_cons.mp hx).resolve_left hxa
        simp [pairOff, hxa, hxb, he x ((List.mem_erase_of_ne hxb).mpr hxt)]

/-- Different partners yield disjoint branches. Within a branch the
remaining involution can still be read off outside the chosen orbit. -/
theorem enumerate_nodup (n : ℕ) {s : List α} (hs : s.Nodup) :
    (enumerate n s).Nodup := by
  induction n generalizing s with
  | zero => simp [enumerate]
  | succ n ih =>
    cases s with
    | nil => simp [enumerate]
    | cons a t =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.mp hs
      rw [enumerate, List.nodup_flatMap]
      constructor
      · intro b _
        apply List.Nodup.map_on _ (ih (ht.erase b))
        intro f hf g hg he
        funext x
        by_cases hx : x ∈ t.erase b
        · obtain ⟨hxb, hxt⟩ := ht.mem_erase_iff.mp hx
          have hxa : x ≠ a := fun h => ha (h ▸ hxt)
          simpa [pairOff, hxa, hxb] using congrFun he x
        · exact ((enumerate_sound (ht.erase b) hf).2 x hx).trans
            ((enumerate_sound (ht.erase b) hg).2 x hx).symm
      · apply List.Pairwise.imp _ hs
        intro b d hne
        apply List.disjoint_left.mpr
        intro h hb hd
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hb
        obtain ⟨g, _, he⟩ := List.mem_map.mp hd
        exact hne (by simpa using congrFun he.symm a)

end Distinctions.Arrow
