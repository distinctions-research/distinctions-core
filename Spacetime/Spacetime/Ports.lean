module

public import Spacetime.Encounter

@[expose] public section

/-! No position is assumed to be the acting pair. -/
namespace Closure.Anonymous
variable {C : Type} [DecidableEq C]
abbrev T (C : Type) := C × C × C
def rot (x : T C) : T C := (x.2.1, x.2.2, x.1)
def rename (p : C → C) (x : T C) : T C := (p x.1,p x.2.1,p x.2.2)
def mem (x : T C) (a : C) := a = x.1 ∨ a = x.2.1 ∨ a = x.2.2
def near (s t : T C) :=
  (s.1 = t.1 ∧ s.2.1 = t.2.1) ∨ (s.2.1 = t.2.1 ∧ s.2.2 = t.2.2) ∨
  (s.2.2 = t.2.2 ∧ s.1 = t.1)

structure Law (f : T C → T C) : Prop where
  undo : ∀ s, f (f s) = s
  keep : ∀ s a, mem (f s) a → mem s a
  small : ∀ s, near s (f s)
  labels : ∀ u v s, f (rename (tau u v) s) = rename (tau u v) (f s)

def turn (f : T C → T C) (s : T C) := rot (f (rot (rot s)))
variable {f : T C → T C}
theorem Law.turning (h : Law f) : Law (turn f) := by
  constructor
  · intro s
    change rot (f (f (rot (rot s)))) = s
    rw [h.undo]; rfl
  · intro s a e
    have r := h.keep (rot (rot s)) a
    simp only [turn,mem,rot] at *
    grind
  · intro s
    have r := h.small (rot (rot s))
    simp only [near,turn,rot] at *
    grind
  · intro u v s
    exact congrArg rot (h.labels u v (rot (rot s)))

theorem edge (h : Law f) {a b c z : C} (e : f (a,b,c) = (a,b,z)) (diff : c ≠ z) :
    a ≠ b ∧ ((c = a ∧ z = b) ∨ (c = b ∧ z = a)) := by
  have back := h.undo (a,b,c)
  rw [e] at back
  have m := h.keep (a,b,c) z
  have n := h.keep (a,b,z) c
  simp only [mem,e,back] at m n
  grind

def Hit (f : T C → T C) := ∃ a b c z, f (a,b,c) = (a,b,z) ∧ c ≠ z

theorem active (h : Law f) (live : Hit f) (a b : C) (ab : a ≠ b) :
    f (a,b,a) = (a,b,b) := by
  obtain ⟨u,v,w,z,e,d⟩ := live
  have ⟨ne,how⟩ := edge h e d
  have face : f (u,v,u) = (u,v,v) := by
    have rev := h.undo (u,v,w)
    rw [e] at rev
    grind
  let t := tau u a v
  have ta : t ≠ a := by
    intro eq
    exact ne (tau_inj u a ((left u a).trans eq.symm))
  have x : f (a,t,a) = (a,t,t) := by
    simpa only [face,rename,left,t] using h.labels u a (u,v,u)
  have fixA : tau t b a = a := by simp [tau,Ne.symm ta,ab]
  simpa only [x,rename,fixA,left] using h.labels t b (a,t,a)

theorem exclusion (h : Law f) (live : Hit f) : ¬Hit (turn f) := by
  intro j
  obtain ⟨a,b,c,z,e,d⟩ := live
  have ab := (edge h e d).1
  have x := active h ⟨a,b,c,z,e,d⟩ a b ab
  have y := active h.turning j b a (Ne.symm ab)
  have q := h.turning.undo (b,a,b)
  rw [y] at q
  change rot (f (a,b,a)) = (b,a,b) at q
  rw [x] at q
  exact ab (congrArg (fun s : T C => s.2.1) q.symm)

theorem port3 (h : Law f) (live : Hit f) :
    ∀ a b c, f (a,b,c) = (a,b,tau a b c) := by
  intro a b c
  have always : ∃ z, f (a,b,c) = (a,b,z) := by
    have t := h.small (a,b,c)
    generalize e : f (a,b,c) = s at t
    obtain ⟨u,v,w⟩ := s
    simp only [near] at t
    rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨w,rfl⟩
    · by_cases d : a = u
      · subst u; exact ⟨c,rfl⟩
      have j : Hit (turn f) := ⟨b,c,a,u,congrArg rot e,d⟩
      exact False.elim (exclusion h live j)
    · by_cases d : b = v
      · subst v; exact ⟨c,rfl⟩
      have j : Hit (turn (turn f)) := ⟨c,a,b,v,congrArg (fun z => rot (rot z)) e,d⟩
      exact False.elim (exclusion h.turning.turning j live)
  obtain ⟨z,e⟩ := always
  by_cases ab : a = b
  · subst b
    by_cases cz : c = z
    · rw [e,idle,cz]
    · exact False.elim ((edge h e cz).1 rfl)
  have ha := active h live a b ab
  by_cases ca : c = a
  · subst c; rw [ha,left]
  by_cases cb : c = b
  · subst c
    have t := h.undo (a,b,a)
    rw [ha] at t
    rw [t,right]
  have cz : c = z := by
    by_cases d : c = z
    · exact d
    · have eq := (edge h e d).2
      grind
  simp [e, tau,ca,cb,cz.symm]

theorem classification (h : Law f) (live : ∃ s, f s ≠ s) :
    (∀ a b c, f (a,b,c) = (a,b,tau a b c)) ∨
    (∀ a b c, turn f (a,b,c) = (a,b,tau a b c)) ∨
    (∀ a b c, turn (turn f) (a,b,c) = (a,b,tau a b c)) := by
  obtain ⟨⟨a,b,c⟩,d⟩ := live
  have t := h.small (a,b,c)
  generalize e : f (a,b,c) = s at t d
  obtain ⟨u,v,w⟩ := s
  simp only [near] at t
  rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl (port3 h ⟨a,b,c,w,e,by grind⟩)
  · right; left
    apply port3 h.turning
    refine ⟨b,c,a,u,?_,by grind⟩
    exact congrArg rot e
  · right; right
    apply port3 h.turning.turning
    exact ⟨c,a,b,v,congrArg (fun z => rot (rot z)) e,by grind⟩

def switch3 (p : T C) : T C := (p.1,p.2.1,tau p.1 p.2.1 p.2.2)
theorem realized : Law (switch3 (C:=C)) := by
  constructor
  · intro s; simp [switch3]
  · rintro ⟨a,b,c⟩ z e
    simp only [mem,switch3,tau] at *
    split at e <;> grind
  · intro s; exact .inl ⟨rfl,rfl⟩
  · rintro u v ⟨a,b,c⟩
    simp [rename,switch3,natural _ (tau_inj u v)]

#print axioms classification
#print axioms realized
end Closure.Anonymous
