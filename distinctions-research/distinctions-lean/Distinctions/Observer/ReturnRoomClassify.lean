module

public import Distinctions.Observer.ReturnRoomMask

@[expose] public section

/-!
# All updates that give a fresh two-bit reading

With independent uniform inputs, conditioning on either input or their
sum leaves four equiprobable possibilities. Each must map bijectively
onto the new reading. A single output class fixes the rotation used
by all the others. This avoids enumerating the four billion tables.
-/

noncomputable section
namespace Distinctions.Observer.ReturnRoom.Mask
local infixl:65 " ⊕₄ " => xor

abbrev Table := Word → Word → Word

structure Fresh (f : Table) : Prop where
  row : ∀ x, Function.Bijective (f x)
  col : ∀ y, Function.Bijective (fun x => f x y)
  diag : ∀ k, Function.Bijective (fun x => f x (x ⊕₄ k))

variable {f : Table}

/-- Follow the unique occurrence in each row of the symbol `f zero b`.
Subtract its first column index. The remaining permutation has no
nonzero fixed point, by freshness given the old reading. -/
theorem stripe (h : Fresh f) (b : Word) :
    ∃ s, ∀ x, f x (rot s x ⊕₄ b) = f zero b := by
  let g x := Classical.choose ((h.row x).2 (f zero b))
  have at_g (x) : f x (g x) = f zero b :=
    Classical.choose_spec ((h.row x).2 (f zero b))
  have at_zero : g zero = b := (h.row zero).1 (at_g zero)
  let d x := g x ⊕₄ b
  have dz : d zero = zero := by simp [d, at_zero]
  have inj : Function.Injective d := by
    intro x y e
    have eq : g x = g y := by
      have t := congrArg (fun w => w ⊕₄ b) e
      simpa [d] using t
    apply (h.col (g y)).1
    change f x (g y) = f y (g y)
    rw [← eq, at_g, eq, at_g]
  have moves (x : Word) (nz : x ≠ zero) (e : d x = x) : False := by
    have eq : x ⊕₄ b = g x := by
      have t := congrArg (fun w => w ⊕₄ b) e.symm
      simpa [d] using t
    apply nz
    apply (h.diag b).1
    change f x (x ⊕₄ b) = f zero (zero ⊕₄ b)
    rw [eq, zero_add, at_g]
  obtain ⟨s, hs⟩ := rotation d dz inj moves
  exact ⟨s, fun x => by rw [← hs]; simp [d, at_g]⟩

/-- Two stripes with opposite orientations would share a cell. -/
theorem normal_form (h : Fresh f) :
    ∃ s, ∀ x y, f x y = f zero (rot s x ⊕₄ y) := by
  obtain ⟨s, hs⟩ := stripe h zero
  have each (b x : Word) : f x (rot s x ⊕₄ b) = f zero b := by
    obtain ⟨t, ht⟩ := stripe h b
    by_cases e : s = t
    · rw [e, ht]
    · have same := congrArg (f (zero ⊕₄ b)) (crossing s t e zero b)
      rw [hs, ht] at same
      rw [← (h.row zero).1 same, hs]
  refine ⟨s, fun x y => ?_⟩
  simpa using each (rot s x ⊕₄ y) x

def table (s : Bool) (p : Equiv.Perm Word) : Table := fun x y => p (rot s x ⊕₄ y)

theorem table_fresh (s : Bool) (p : Equiv.Perm Word) : Fresh (table s p) := by
  constructor
  · intro x
    exact p.bijective.comp (iso (rot s x))
  · intro y
    have e : (fun x => table s p x y) = p ∘ xor y ∘ rot s := by
      funext x
      simp only [table, Function.comp_apply, comm (rot s x) y]
    rw [e]
    exact p.bijective.comp ((iso y).comp (inverse_iso s))
  · intro k
    have e : (fun x => table s p x (x ⊕₄ k)) = p ∘ xor k ∘ rot (!s) := by
      funext x
      simp only [table, Function.comp_apply]
      rw [← assoc, comm (rot s x) x, other, comm]
    rw [e]
    exact p.bijective.comp ((iso k).comp (inverse_iso (!s)))

abbrev Valid := {f : Table // Fresh f}

def build (a : Bool × Equiv.Perm Word) : Valid :=
  ⟨table a.1 a.2, table_fresh ..⟩

theorem classify : Function.Bijective build := by
  constructor
  · rintro ⟨s,p⟩ ⟨t,q⟩ h
    have e (x y : Word) : p (rot s x ⊕₄ y) = q (rot t x ⊕₄ y) :=
      congrArg (fun a : Valid => a.val x y) h
    have same : p = q := by
      apply Equiv.ext
      intro y
      simpa using e zero y
    subst q
    have st := direction s t fun x => p.injective (by simpa using e x zero)
    rw [st]
  · rintro ⟨f,h⟩
    obtain ⟨s, hs⟩ := normal_form h
    refine ⟨(s, Equiv.ofBijective (f zero) (h.row zero)), Subtype.ext ?_⟩
    exact funext fun x => funext fun y => (hs x y).symm

def allTables := Equiv.ofBijective build classify

noncomputable instance : Fintype Valid := Fintype.ofEquiv _ allTables

theorem forty_eight : Fintype.card Valid = 48 := by
  rw [← Fintype.card_congr allTables, Fintype.card_prod, Fintype.card_perm]
  simp [Word, Fintype.card_prod]
  rfl

end Distinctions.Observer.ReturnRoom.Mask

