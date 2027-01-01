module

public import Distinctions.Observer.SustainEcho

@[expose] public section

/-!
# Reading a collision through single background arrivals

Two incoming transverse bits may never arrive together. Single arrivals
are unrestricted, including arrivals that block a collision. The joint
record and active row suffice to reconstruct earlier active rows.
-/

namespace Distinctions.Observer.SustainEcho

/-- Each matched pair on its way toward the row contains at most one bit. -/
def NoDouble (z : State) : Prop :=
  ∀ x y : Int, 0 < y → (z.a x (-y) && z.b x y) = false

def retirement (q : Quad) := q.l && q.r && !q.a && !q.b

def record (z : State) (x y : Int) := z.a x y && z.b x (-y)

theorem NoDouble.next {z : State} (h : NoDouble z) : NoDouble (U z) := by
  intro x y hy
  simp only [U, C, if_neg (show -y ≠ 0 by omega), if_neg (show y ≠ 0 by omega), B,
    show -y-1 = -(y+1) by omega]
  exact h x (y+1) (by omega)

theorem NoDouble.run {z : State} (h : NoDouble z) (t : Nat) :
    NoDouble (SustainEcho.run z t) := by
  induction t with
  | zero => exact h
  | succ _ ih => exact ih.next

private theorem local_certificate (q : Quad) (h : (q.a && q.b) = false) :
    let d := (emit q).a && (emit q).b
    d = retirement q ∧ ((emit q).l || d) = q.l ∧ ((emit q).r || d) = q.r := by
  rcases q with ⟨l,r,a,b⟩
  cases l <;> cases r <;> cases a <;> cases b <;> first | contradiction | decide

theorem certificate {z : State} (h : NoDouble z) (x : Int) :
    record (U z) x 0 = retirement (row (B z) x) ∧
    ((U z).l x || record (U z) x 0) = z.l (x+1) ∧
    ((U z).r x || record (U z) x 0) = z.r (x-1) :=
  local_certificate (row (B z) x) (h x 1 (by decide))

theorem record_shift (z : State) (x y : Int) (hy : 0 ≤ y) :
    record (U z) x (y+1) = record z x y := by
  simp only [record, U, C, if_neg (show y+1 ≠ 0 by omega),
    if_neg (show -(y+1) ≠ 0 by omega), B, Int.add_sub_cancel, show -(y+1)+1 = -y by omega]

theorem event {z : State} (h : NoDouble z) (x : Int) (t k : Nat) :
    record (run z (t+1+k)) x k = retirement (row (B (run z t)) x) := by
  induction k with
  | zero => exact (certificate (h.run t) x).1
  | succ k ih =>
    change record (U (run z (t+1+k))) x (↑(k+1 : Nat)) = _
    rw [show ((k+1 : Nat) : Int) = (k : Int)+1 by omega, record_shift _ _ _ (by omega)]
    exact ih

structure Same (z z' : State) (k : Nat) : Prop where
  signs : z.s = z'.s
  left : z.l = z'.l
  right : z.r = z'.r
  recent : ∀ x y : Int, 0 ≤ y → y < (k : Int) → record z x y = record z' x y

theorem same_prev {z z' : State} (h : NoDouble z) (h' : NoDouble z') (k : Nat)
    (obs : Same (U z) (U z') (k+1)) : Same z z' k := by
  have both (x : Int) : z.l (x+1) = z'.l (x+1) ∧ z.r (x-1) = z'.r (x-1) := by
    obtain ⟨l,r⟩ := (certificate h x).2
    obtain ⟨l',r'⟩ := (certificate h' x).2
    rw [← l, ← r, ← l', ← r', obs.left, obs.right, obs.recent x 0 (by decide) (by omega)]
    exact ⟨rfl,rfl⟩
  have el : z.l = z'.l := by funext x; simpa using (both (x-1)).1
  have er : z.r = z'.r := by funext x; simpa using (both (x+1)).2
  refine ⟨?_, el, er, ?_⟩
  · funext x
    have s := congrFun obs.signs x
    simp only [U, C, B, el, er] at s
    exact (show ∀ a b c d : Bool, (a ^^ c ^^ d) = (b ^^ c ^^ d) → a = b by decide)
      _ _ _ _ s
  · intro x y low high
    rw [← record_shift z x y low, ← record_shift z' x y low]
    exact obs.recent x (y+1) (by omega) (by omega)

theorem recover_noisy {z z' : State} (h : NoDouble z) (h' : NoDouble z') (t k : Nat)
    (obs : Same (run z (t+k)) (run z' (t+k)) k) : Same (run z t) (run z' t) 0 := by
  induction k with
  | zero => exact obs
  | succ k ih => exact ih (same_prev (h.run (t+k)) (h'.run (t+k)) k obs)


/-- On clear arrivals the comparison also goes forward. No later layer
in this block can reveal a distinction absent from its initial active row. -/
theorem advance {z z' : State} (h : Clear z) (h' : Clear z') (k : Nat)
    (eq : Agree z z' k) : Agree (U z) (U z') (k+1) := by
  have same (x) : row (U z) x = row (U z') x := by
    rw [clean_collision h, clean_collision h']
    simp only [eq.left, eq.right]
  refine ⟨?_, funext (fun x => congrArg Quad.l (same x)),
    funext (fun x => congrArg Quad.r (same x)), ?_⟩
  · funext x
    simp only [U, C, B, eq.left, eq.right, eq.signs]
  · intro x y lo hi
    by_cases hy : y = 0
    · subst y
      exact congrArg Quad.a (same x)
    simp only [U, C, if_neg hy, B]
    exact eq.layers x (y-1) (by omega) (by omega)

/-- Exactly the same partition of preparations, at any finite horizon.
This is the deterministic statement underlying a comparison of information. -/
theorem archive_iff {z z' : State} (h : Clear z) (h' : Clear z') (t k : Nat) :
    Agree (run z (t+k)) (run z' (t+k)) k ↔ Agree (run z t) (run z' t) 0 := by
  refine ⟨recover h h' t k, ?_⟩
  intro obs
  induction k with
  | zero => exact obs
  | succ k ih => exact advance (clear_run h (t+k)) (clear_run h' (t+k)) k ih

end Distinctions.Observer.SustainEcho
