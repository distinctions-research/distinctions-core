module

public import Distinctions.Observer.ReturnRoomClassify

@[expose] public section

/-!
# Changing the names of the two signs

Of the 48 fresh tables, eight commute with every change of the two
oriented labels. Fixing the zero reading leaves two, related by
interchanging the bit names.
-/

noncomputable section
namespace Distinctions.Observer.ReturnRoom.Mask
local infixl:65 " ⊕₄ " => xor

def Covariant (f : Table) := ∀ a x y, f (a ⊕₄ x) y = a ⊕₄ f x y

def update (s : Bool) (b : Word) : Table := fun x y => x ⊕₄ (rot s y ⊕₄ b)

theorem covariant (s : Bool) (b : Word) : Covariant (update s b) :=
  fun _ _ _ => assoc ..

theorem update_fresh (s : Bool) (b : Word) : Fresh (update s b) := by
  let p := Equiv.ofBijective _ ((iso b).comp (inverse_iso s))
  have e : update s b = table (!s) p := by
    funext x y
    change x ⊕₄ (rot s y ⊕₄ b) = b ⊕₄ rot s (rot (!s) x ⊕₄ y)
    have inv : rot s (rot (!s) x) = x := by simpa using inverse (!s) x
    rw [rot_add, inv, comm b, assoc]
  rw [e]
  exact table_fresh ..

theorem canonical {f : Table} (h : Fresh f) (c : Covariant f) :
    ∃ s, f = update s (f zero zero) := by
  obtain ⟨s, hs⟩ := normal_form h
  have shift (x y) : f x y = x ⊕₄ f zero y := by simpa using c x zero y
  have row (y : Word) : f zero y = rot (!s) y ⊕₄ f zero zero := by
    have inv : rot s (rot (!s) y) = y := by simpa using inverse (!s) y
    rw [← shift, hs (rot (!s) y) zero, add_zero, inv]
  exact ⟨!s, funext fun x => funext fun y => by rw [shift, row]; rfl⟩

theorem unique {s t : Bool} {b c : Word} (e : update s b = update t c) :
    (s,b) = (t,c) := by
  have h (x y) := congrFun (congrFun e x) y
  have bc : b = c := by simpa [update] using h zero zero
  subst c
  have st := direction s t fun y => by
    have q := congrArg (fun w => w ⊕₄ b) (h zero y)
    simpa [update] using q
  rw [st]

abbrev Respectful := {f : Table // Fresh f ∧ Covariant f}
abbrev Fixed := {f : Table // Fresh f ∧ Covariant f ∧ f zero zero = zero}

def allCovariant : Bool × Word ≃ Respectful :=
  Equiv.ofBijective
    (fun p => ⟨update p.1 p.2, update_fresh .., covariant _ _⟩)
    ⟨fun _ _ e => unique (congrArg Subtype.val e), by
      rintro ⟨f,h,c⟩
      obtain ⟨s, e⟩ := canonical h c
      exact ⟨(s, f zero zero), Subtype.ext e.symm⟩⟩

def noOffset : Bool ≃ Fixed :=
  Equiv.ofBijective
    (fun s => ⟨update s zero, update_fresh .., covariant _ _, by simp [update]⟩)
    ⟨fun _ _ e => congrArg Prod.fst (unique (congrArg Subtype.val e)), by
      rintro ⟨f,h,c,z⟩
      obtain ⟨s, e⟩ := canonical h c
      rw [z] at e
      exact ⟨s, Subtype.ext e.symm⟩⟩

instance : Fintype Respectful := Fintype.ofEquiv _ allCovariant
instance : Fintype Fixed := Fintype.ofEquiv _ noOffset

theorem eight : Fintype.card Respectful = 8 := by
  rw [← Fintype.card_congr allCovariant]
  simp [Word, Fintype.card_prod]

theorem two : Fintype.card Fixed = 2 := by
  rw [← Fintype.card_congr noOffset, Fintype.card_bool]

theorem renamed (s : Bool) (x y : Word) :
    (update s zero x y).swap = update (!s) zero x.swap y.swap := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  cases s <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

end Distinctions.Observer.ReturnRoom.Mask

