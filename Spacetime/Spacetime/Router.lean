module

@[expose] public section

/-
Local routing from the symmetric three-slot encounter.
The alphabet is arbitrary. Each slot name denotes a position, not a label.
The only action on an occupied triple is scatter. The order of encounters
and the choice of ports are part of the device.
-/
namespace Formation.Router

universe u
variable {C : Type u} [DecidableEq C]

/-- Exchange both names on a two-name triple. The other triples stay fixed. -/
def scatter : C × C × C → C × C × C
  | (a,b,c) => if a = b then (c,c,a) else if a = c then (b,a,b)
               else if b = c then (b,a,a) else (a,b,c)

/-- Output on the third slot for unequal controls. -/
def tau (a b x : C) : C :=
  if x = a then b else if x = b then a else x

theorem scatter_twice (a b x : C) : scatter (scatter (a,b,x)) = (a,b,x) := by
  simp only [scatter]
  grind

theorem distinct_after (a b x : C) (h : a ≠ b) :
    (scatter (a,b,x)).1 ≠ (scatter (a,b,x)).2.1 := by
  simp only [scatter]
  grind

/-- Chronological calls on Y, X, Y. The first two positions always
belong to the same memory pair, including any change of orientation. -/
def yxy (a b x y : C) : C × C × C × C :=
  let (a,b,y) := scatter (a,b,y)
  let (a,b,x) := scatter (a,b,x)
  let (a,b,y) := scatter (a,b,y)
  (a,b,x,y)

theorem yxy_equal (a x y : C) : yxy a a x y = (a,a,y,x) := by
  simp [yxy, scatter]

/-- With unequal controls the two calls on Y cancel even at the level
of the ordered controls. Only the middle call on X remains. -/
theorem yxy_cancel (a b x y : C) (h : a ≠ b) :
    yxy a b x y =
      let (c,d,z) := scatter (a,b,x)
      (c,d,z,y) := by
  simp only [yxy, scatter]
  grind

theorem yxy_unequal (a b x y : C) (h : a ≠ b) :
    yxy a b x y =
      if x = a ∨ x = b then (b,a,tau a b x,y) else (a,b,tau a b x,y) := by
  rw [yxy_cancel a b x y h]
  simp only [scatter, tau]
  grind

/-- Chronological calls on X, Y, Z, Y, Z, X. The middle three calls
use the same Y-X-Y block with Z as its middle slot. -/
def six (a b x y z : C) : C × C × C × C × C :=
  let (a,b,x) := scatter (a,b,x)
  let (a,b,z,y) := yxy a b z y
  let (a,b,z) := scatter (a,b,z)
  let (a,b,x) := scatter (a,b,x)
  (a,b,x,y,z)

theorem six_equal (a x y z : C) : six a a x y z = (a,a,y,z,x) := by
  simp [six, yxy_equal, scatter]

theorem six_unequal (a b x y z : C) (h : a ≠ b) :
    six a b x y z = (a,b,x,y,z) := by
  have hu := distinct_after a b x h
  have hi := scatter_twice a b x
  unfold six
  generalize scatter (a,b,x) = p at *
  obtain ⟨c,d,w⟩ := p
  change c ≠ d at hu
  dsimp only
  rw [yxy_cancel c d z y hu]
  have hj := scatter_twice c d z
  generalize scatter (c,d,z) = q at *
  obtain ⟨e,f,t⟩ := q
  dsimp only
  rw [hj]
  dsimp only
  rw [hi]

theorem controlled_cycle (a b x y z : C) :
    six a b x y z = if a = b then (a,b,y,z,x) else (a,b,x,y,z) := by
  by_cases h : a = b
  · subst b
    simp [six_equal]
  · simp [h, six_unequal a b x y z h]

/-- A structural vacancy disables only the encounters involving H.
The extra occupancy assumption is explicit in the optional slot. -/
def seat (a b : C) : Option C → C × C × Option C
  | none => (a,b,none)
  | some h =>
    let (c,d,u) := scatter (a,b,h)
    (c,d,some u)

/-- Optional application. The seven slots consulted in order are
X, H, Y, H, Y, H, X. A missing H removes all three H calls. -/
def seven (a b x y : C) (h : Option C) : C × C × C × C × Option C :=
  let (a,b,x) := scatter (a,b,x)
  let (a,b,h) := seat a b h
  let (a,b,y) := scatter (a,b,y)
  let (a,b,h) := seat a b h
  let (a,b,y) := scatter (a,b,y)
  let (a,b,h) := seat a b h
  let (a,b,x) := scatter (a,b,x)
  (a,b,x,y,h)

theorem seven_vacant (a x y : C) :
    seven a a x y none = (a,a,x,y,none) := by
  simp [seven, seat, scatter]

theorem seven_occupied (a x y h : C) :
    seven a a x y (some h) = (a,a,y,x,some h) := by
  simp [seven, seat, scatter]

end Formation.Router
