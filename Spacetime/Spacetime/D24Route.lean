module


@[expose] public section

/- D24. No quantum probabilities here. Wires may carry arbitrary values. -/
namespace Route24
structure Site (α : Type) where
  p : α
  j : α
  k : α
  l : α
deriving Repr

structure Raw (α : Type) where
  p : α
  u : α
  v : α
  w : α

variable {α : Type}
def onB (x : Raw α) : Site α := ⟨x.p,x.v,x.u,x.w⟩
def onA (x : Raw α) : Site α := ⟨x.p,x.u,x.w,x.v⟩
def act (x y : Site α) : Site α × Site α :=
  (⟨y.p,x.k,x.l,y.l⟩,⟨x.p,x.j,y.j,y.k⟩)
def birth (x y : Raw α) : Raw α × Raw α :=
  (⟨y.p,x.w,x.u,y.v⟩,⟨x.p,x.v,y.w,y.u⟩)
def merge (x y : Raw α) : Raw α × Raw α :=
  (⟨y.p,x.w,y.w,x.v⟩,⟨x.p,y.v,x.u,y.u⟩)

theorem birth_normal (x y : Raw α) :
    act (onB x) (onA y) = (onB (birth x y).1,onA (birth x y).2) := by rfl

theorem rewind (x y : Site α) :
    act (act x y).2 (act x y).1 = (y,x) := by rfl

theorem merge_normal (x y : Raw α) :
    act (onA x) (onB y) = (onA (merge x y).1,onB (merge x y).2) := by rfl

theorem raw_inverse (x y : Raw α) :
    merge (birth x y).2 (birth x y).1 = (y,x) := by rfl

def traverse (x : Site α) : List (Site α) → List (Site α)
  | [] => [x]
  | y :: ys => (act x y).1 :: traverse (act x y).2 ys

def inside (p j : α) (y : Site α) : List (Site α) → List (Site α)
  | [] => [⟨p,j,y.j,y.k⟩]
  | z :: zs => ⟨z.p,y.j,y.k,z.l⟩ :: inside p j z zs

theorem propagate (p j : α) (x : Site α) (xs : List (Site α)) :
    traverse ⟨p,j,x.j,x.k⟩ xs = inside p j x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    change Site.mk y.p x.j x.k y.l :: traverse ⟨p,j,y.j,y.k⟩ ys =
      Site.mk y.p x.j x.k y.l :: inside p j y ys
    rw [ih y]

theorem path (x y : Site α) (ys : List (Site α)) :
    traverse x (y :: ys) = ⟨y.p,x.k,x.l,y.l⟩ :: inside x.p x.j y ys := by
  exact congrArg (List.cons (act x y).1) (propagate x.p x.j y ys)

theorem count (x : Site α) (xs : List (Site α)) :
    (traverse x xs).length = xs.length + 1 := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    simp only [traverse, List.length_cons, ih]

theorem p_shift (x : Site α) (ys : List (Site α)) :
    (traverse x ys).map Site.p = ys.map Site.p ++ [x.p] := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih =>
    simp only [traverse, List.map_cons, List.cons_append, ih]
    rfl

theorem delivered (p j : α) (x z : Site α) (ys : List (Site α)) :
    inside p j x (ys ++ [z]) =
    (inside p j x (ys ++ [z])).dropLast ++ [⟨p,j,z.j,z.k⟩] := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih =>
    let w := inside p j y (ys ++ [z])
    have ne : w ≠ [] := by
      cases ys <;> simp [w, inside]
    have he : w = w.dropLast ++ [⟨p,j,z.j,z.k⟩] := ih y
    change (Site.mk y.p x.j x.k y.l :: w) = (Site.mk y.p x.j x.k y.l :: w).dropLast ++ _
    revert ne he
    cases w with
    | nil => intro nn
             exact (nn rfl).elim
    | cons b bs => intro _ he
                   exact congrArg (List.cons (Site.mk y.p x.j x.k y.l)) he

#print axioms birth_normal
#print axioms rewind
#print axioms merge_normal
#print axioms raw_inverse
#print axioms propagate
#print axioms path
#print axioms count
#print axioms p_shift
#print axioms delivered
end Route24
