module

public import Spacetime.Ports

@[expose] public section

namespace Closure.Anonymous
variable {C : Type} [DecidableEq C]

def flip23 (x : T C) : T C := (x.1,x.2.2,x.2.1)
def scatter : T C → T C
  | (a,b,c) => if a = b then (c,c,a) else if a = c then (b,a,b)
               else if b = c then (b,a,a) else (a,b,c)

/-- Rotation and one transposition generate all permutations of the ports.
No fixed pair or bound on the number of sites changed. -/
structure Sym (f : T C → T C) : Prop where
  undo : ∀ s, f (f s) = s
  keep : ∀ s a, mem (f s) a → mem s a
  rotate : ∀ s, f (rot s) = rot (f s)
  exchange : ∀ s, f (flip23 s) = flip23 (f s)
  cov : ∀ u v s, f (rename (tau u v) s) = rename (tau u v) (f s)

theorem scatter_sym : Sym (scatter (C:=C)) := by
  constructor
  · rintro ⟨a,b,c⟩; simp only [scatter]; grind
  · rintro ⟨a,b,c⟩ z; simp only [scatter,mem]; grind
  · rintro ⟨a,b,c⟩; simp only [scatter,rot]; grind
  · rintro ⟨a,b,c⟩; simp only [scatter,flip23]; grind
  · rintro u v ⟨a,b,c⟩
    simp only [rename,scatter,(tau_inj u v).eq_iff]
    grind

variable {f : T C → T C}
theorem head (h : Sym f) (a b c : C) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (f (a,b,c)).1 = a := by
  have s := h.cov b c (a,b,c)
  have t := h.exchange (a,b,c)
  have k := h.keep (a,b,c) (f (a,b,c)).1 (.inl rfl)
  have fa : tau b c a = a := by simp [tau,ab,ac]
  simp only [rename,fa,left,right] at s
  change f (a,c,b) = _ at t
  rw [t] at s
  have e := congrArg Prod.fst s
  rcases k with m|m|m
  · exact m
  · simp [flip23,m,bc] at e
  · simp [flip23,m,Ne.symm bc] at e

theorem twins (h : Sym f) (a b : C) :
    f (a,b,b) = (a,b,b) ∨ f (a,b,b) = (b,a,a) := by
  have e := h.exchange (a,b,b)
  have k := h.keep (a,b,b)
  have m := h.keep (f (a,b,b))
  rw [h.undo] at m
  change f (a,b,b) = _ at e
  generalize f (a,b,b) = p at *
  obtain ⟨u,v,w⟩ := p
  simp only [mem,flip23] at *
  have x := k u (.inl rfl)
  have y := k v (.inr (.inl rfl))
  have s := m a (.inl rfl)
  have t := m b (.inr (.inl rfl))
  grind

theorem extend (h : Sym f) (g : T C → T C) (hg : Sym g)
    (agree : ∀ a b, f (a,b,b) = g (a,b,b)) : f = g := by
  funext s
  obtain ⟨a,b,c⟩ := s
  by_cases bc : b = c
  · subst c; exact agree a b
  by_cases ac : a = c
  · subst c
    have eq := congrArg rot (agree b a)
    rw [← h.rotate,← hg.rotate] at eq
    -- (b,a,a) rotates twice to (a,b,a)
    exact (h.rotate _).trans ((congrArg rot eq).trans (hg.rotate _).symm)
  by_cases ab : a = b
  · subst b
    exact (h.rotate (c,a,a)).trans ((congrArg rot (agree c a)).trans (hg.rotate _).symm)
  have eq (t : T C → T C) (ht : Sym t) : t (a,b,c) = (a,b,c) := by
    have s := head ht a b c ab ac bc
    have w := head ht b c a bc (Ne.symm ab) (Ne.symm ac)
    have u := head ht c a b (Ne.symm ac) (Ne.symm bc) ab
    change (t (rot (a,b,c))).1 = b at w
    change (t (rot (rot (a,b,c)))).1 = c at u
    rw [ht.rotate] at w
    rw [ht.rotate,ht.rotate] at u
    exact Prod.ext s (Prod.ext w u)
  exact (eq _ h).trans (eq _ hg).symm

theorem anonymous_unique (h : Sym f) (live : ∃ s, f s ≠ s) : f = scatter := by
  have j : ∃ a b, f (a,b,b) ≠ (a,b,b) := by
    apply Classical.byContradiction
    intro bad
    have ident : Sym (id : T C → T C) :=
      ⟨fun _ => rfl,fun _ _ h => h,fun _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩
    have fixed : f = id := extend h _ ident (fun a b =>
      Classical.byContradiction (fun e => bad ⟨a,b,e⟩))
    obtain ⟨s,w⟩ := live
    exact w (congrFun fixed s)
  obtain ⟨u,v,move⟩ := j
  have hit := (twins h u v).resolve_left move
  have ne : u ≠ v := by intro e; subst v; exact move hit
  apply extend h _ scatter_sym
  intro a b
  by_cases ab : a = b
  · subst b
    simpa [scatter] using twins h a a
  let t := tau u a v
  have ta : t ≠ a := by
    intro eq
    exact ne (tau_inj u a ((left u a).trans eq.symm))
  have first : f (a,t,t) = (t,a,a) := by
    simpa only [hit,rename,left,t] using h.cov u a (u,v,v)
  have fixA : tau t b a = a := by simp [tau,Ne.symm ta,ab]
  simpa [scatter,ab,first,rename,fixA] using h.cov t b (a,t,t)

/-- Every unequal pair acts, with the pair surviving as a set. -/
theorem all_ports (a b c : C) (ab : a ≠ b) :
    (scatter (a,b,c)).2.2 = tau a b c ∧
    (∀ z, tau (scatter (a,b,c)).1 (scatter (a,b,c)).2.1 z = tau a b z) := by
  simp only [scatter,tau]
  grind

/-- An equal pair exchanges its common value with the single probe. -/
theorem reset (a c : C) : scatter (a,a,c) = (c,c,a) := by simp [scatter]

def face (p t : Pair C) : Pair C × Pair C :=
  let u := scatter (p.1,p.2,t.1)
  ((u.2.2,t.2),(u.1,u.2.1))

theorem two_ways (a b : C) (ab : a ≠ b) :
    face (a,b) (b,b) = ((a,b),(b,a)) := by simp [face,scatter,ab]

abbrev V := Pair (Fin 4)
abbrev RingTwo := (V × V) × (V × V)
def tick : RingTwo → RingTwo
  | ((p,q),(u,v)) =>
    let m := face p u
    let n := face q v
    ((m.1,n.1),(n.2,m.2))
def seed : RingTwo := (((0,1),(2,0)),((2,0),(0,3)))
def orbit2 : Nat → RingTwo
  | 0 => seed
  | n+1 => tick (orbit2 n)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem loop_two :
    orbit2 1 = (((2,0),(2,3)),((0,2),(0,1))) ∧
    orbit2 2 = (((2,2),(0,1)),((2,3),(0,2))) ∧
    orbit2 3 = (((2,3),(1,2)),((1,0),(2,2))) ∧
    orbit2 4 = (((1,0),(1,2)),((2,1),(2,3))) ∧
    orbit2 5 = (((2,1),(1,3)),((2,1),(1,0))) ∧
    orbit2 12 = seed := by repeat' first | apply And.intro | rfl

theorem period_two : ∀ t : Fin 11, orbit2 (t.val+1) ≠ seed := by decide +kernel
theorem return_two (t : Nat) : orbit2 (12+t) = orbit2 t := by
  induction t with
  | zero => rfl
  | succ n ih => exact congrArg tick ih
#print axioms anonymous_unique
#print axioms scatter_sym
#print axioms all_ports
#print axioms two_ways
#print axioms loop_two
#print axioms period_two
#print axioms return_two
end Closure.Anonymous
