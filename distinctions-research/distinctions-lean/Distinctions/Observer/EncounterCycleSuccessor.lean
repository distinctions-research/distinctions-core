module

public import Distinctions.Observer.EncounterCyclePriority
public import Distinctions.Observer.EncounterCycleOrbit

@[expose] public section

/-!
# Naming the successor after a complete failure

Ready positions are numbered on the true side. False-side positions
0 through f−1 are complete failures. Only the zero site of a dense
cycle can contain one. After the five intervening flights of a
six-visit encounter that site is sent to a ready position for
either sign. The two signs need not alternate between encounters.
-/

namespace Distinctions.Observer.EncounterCycle.Priority

abbrev Label (a b : ℕ) := (Fin a × Fin 6) ⊕ (Fin b × Fin 6)
variable {r t f a b : ℕ}

def seat (f : ℕ) : Label a b → Bool × ℕ
  | .inl (i,j) => if j = 0 then (true,i.val) else (false,max b f + 5*i.val + (j.val-1))
  | .inr (i,j) => if j = 0 then (false,i.val) else (true,a + 5*i.val + (j.val-1))

def on : Label a b → Bool
  | .inl (_,j) => decide (j = 0)
  | .inr (_,j) => decide (j ≠ 0)

theorem assigned (h : Legal r t f a b) (x : Label a b) :
    (seat f x).1 = on x ∧ (seat f x).2 < if on x then r else t := by
  unfold Legal at h
  rcases x with ⟨i,j⟩|⟨i,j⟩ <;> by_cases e : j=0 <;> simp [on,seat,e] <;> omega

theorem distinct (f : ℕ) : Function.Injective (seat (a := a) (b := b) f) := by
  rintro (⟨i,j⟩|⟨i,j⟩) (⟨k,l⟩|⟨k,l⟩) h <;>
    by_cases u : j = 0 <;> by_cases v : l = 0 <;>
    simp [seat,u,v] at h ⊢ <;> omega

theorem admitted_exactly (h : Legal r t f a b) {i : ℕ} (hi : i < f) :
    (∃ x : Label a b, seat f x = (false,i)) ↔ i < required r f := by
  rw [←admitted h]
  constructor
  · rintro ⟨(⟨j,k⟩|⟨j,k⟩),hx⟩ <;> by_cases e : k = 0 <;> simp [seat,e] at hx <;> omega
  · intro g
    exact ⟨.inr (⟨i,by omega⟩,0),rfl⟩

def move (d : Bool) (i : Fin 6) : Fin 6 := if d then i+1 else i-1

def flying (d : Bool) : Track (Label a b) where
  next := Sum.map (Prod.map id (move d)) (Prod.map id (move d))
  on := on

def sparseLocal (d : Bool) : Track (Fin 6) := ⟨move d,fun j => decide (j = 0)⟩
def denseLocal (d : Bool) : Track (Fin 6) := ⟨move d,fun j => decide (j ≠ 0)⟩

theorem phases (d : Bool) (x : Label a b) :
    (flying d).hits 6 x % 4 = 1 ∧ (flying d).hits 6 x < 6 := by
  rcases x with ⟨i,j⟩|⟨i,j⟩
  · have e := (sparseLocal d).map_hits (flying (a := a) (b := b) d)
      (fun y => .inl (i,y)) (fun _ => rfl) (fun _ => rfl) 6 j
    have g : ∀ s k, (sparseLocal s).hits 6 k = 1 := by decide
    rw [e,g]
    decide
  · have e := (denseLocal d).map_hits (flying (a := a) (b := b) d)
      (fun y => .inr (i,y)) (fun _ => rfl) (fun _ => rfl) 6 j
    have g : ∀ s k, (denseLocal s).hits 6 k = 5 := by decide
    rw [e,g]
    decide

def exitSeat (d : Bool) : Label a b → Label a b := (flying d).next^[5]

theorem reverses (d : Bool) (x : Label a b) :
    exitSeat (!d) (exitSeat d x) = x := by
  have e : ∀ s i, (move (!s))^[5] ((move s)^[5] i) = i := by decide
  rcases x with ⟨i,j⟩|⟨i,j⟩
  · exact congrArg (fun y => Sum.inl (β := Fin b × Fin 6) (i,y)) (e d j)
  · exact congrArg (fun y => Sum.inr (α := Fin a × Fin 6) (i,y)) (e d j)

theorem successor (d : Bool) {x : Label a b}
    (hx : (seat f x).1 = false) (hf : (seat f x).2 < f) :
    on (exitSeat d x) = true := by
  rcases x with ⟨i,j⟩|⟨i,j⟩
  · by_cases e : j = 0 <;> simp [seat,e] at hx hf; omega
  · by_cases e : j = 0
    · subst j
      cases d <;> rfl
    · simp [seat,e] at hx

end Distinctions.Observer.EncounterCycle.Priority
