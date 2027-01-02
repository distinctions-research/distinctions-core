module

public import Std

@[expose] public section

/- Distinctions, Idle X.
   Finite steps only. The comparison channels, asymptotic scattering,
   admissible contact model and physical provenance of the hypotheses
   are outside these proofs. The pair encoding has no job names. -/
set_option maxHeartbeats 1200000
open Lean.Grind Std
namespace Continuations
namespace Menus

variable {α : Type}

-- M x y represents the unordered menu {x,y} in either order.
def hit (a b x y : α) := a=x ∨ a=y ∨ b=x ∨ b=y
def edge (a b x y : α) := (x=a ∧ y=b) ∨ (x=b ∧ y=a)
def oneOfThree (a b c x y : α) :=
  edge a b x y ∨ edge b c x y ∨ edge c a x y

structure Intersecting (M : α → α → Prop) : Prop where
  proper : ∀ x y, M x y → x ≠ y
  symm : ∀ x y, M x y → M y x
  overlap : ∀ a b x y, M a b → M x y → hit a b x y

def noHub (M : α → α → Prop) :=
  ∀ a, ∃ x y, M x y ∧ x ≠ a ∧ y ≠ a

-- A two-element menu meeting all three sides has to be a side.
theorem blocksFourth (a b c x y : α)
    (ab : a≠b) (bc : b≠c) (ca : c≠a)
    (h₁ : hit a b x y) (h₂ : hit b c x y) (h₃ : hit c a x y) :
    oneOfThree a b c x y := by
  unfold hit at *
  unfold oneOfThree edge
  grind

-- Use a menu missing one endpoint to force a second opportunity.
theorem extension (M : α → α → Prop) (h : Intersecting M)
    (n : noHub M) {a b : α} (ab : M a b) :
    ∃ c, M b c ∧ c ≠ a ∧ c ≠ b := by
  obtain ⟨x,y,hxy,hx,hy⟩ := n a
  have p := h.overlap _ _ _ _ ab hxy
  have q := h.proper _ _ hxy
  unfold hit at p
  by_cases t : b=x
  · exact ⟨y, by grind, hy, by grind⟩
  · have := h.symm _ _ hxy
    exact ⟨x, by grind, hx, by grind⟩

-- This theorem works over an arbitrary pool, including an infinite one.
theorem triangleAt (M : α → α → Prop) (h : Intersecting M)
    (n : noHub M) {a b : α} (ab : M a b) :
    ∃ c, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ M b c ∧ M c a ∧
      ∀ x y, M x y ↔ oneOfThree a b c x y := by
  have n₁ := h.proper _ _ ab
  obtain ⟨c,bc,n₃,n₂⟩ := extension M h n ab
  obtain ⟨d,ad,nd,na⟩ := extension M h n (h.symm _ _ ab)
  have hd := h.overlap _ _ _ _ bc ad
  unfold hit at hd
  have cd : c=d := by grind
  subst d
  have ca := h.symm _ _ ad
  refine ⟨c,n₁,Ne.symm n₂,n₃,bc,ca,?_⟩
  intro x y
  constructor
  · intro xy
    exact blocksFourth a b c x y n₁ (Ne.symm n₂) n₃
      (h.overlap _ _ _ _ ab xy) (h.overlap _ _ _ _ bc xy) (h.overlap _ _ _ _ ca xy)
  · have ba := h.symm _ _ ab
    have cb := h.symm _ _ bc
    unfold oneOfThree edge
    grind

theorem triangle [Nonempty α] (M : α → α → Prop) (h : Intersecting M)
    (n : noHub M) :
    ∃ a b c, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ M a b ∧ M b c ∧ M c a ∧
      ∀ x y, M x y ↔ oneOfThree a b c x y := by
  obtain ⟨u⟩ := (inferInstance : Nonempty α)
  obtain ⟨a,b,ab,_,_⟩ := n u
  obtain ⟨c,h₁,h₂,h₃,bc,ca,all⟩ := triangleAt M h n ab
  exact ⟨a,b,c,h₁,h₂,h₃,ab,bc,ca,all⟩

theorem triangleNoHub (M : α → α → Prop)
    {a b c : α} (ab : a≠b) (bc : b≠c) (ca : c≠a)
    (u : M a b) (v : M b c) (w : M c a) : noHub M := by
  intro x
  by_cases ax : a=x
  · exact ⟨b,c,v,by grind,by grind⟩
  by_cases bx : b=x
  · exact ⟨c,a,w,by grind,ax⟩
  exact ⟨a,b,u,ax,bx⟩

-- For two slots every permutation is expressible as xor by a bit.
theorem permutationBit (f : Bool → Bool)
    (h : ∀ x y, f x = f y → x = y) :
    ∃ k : Bool, ∀ i, f i = (i ^^ k) := by
  refine ⟨f false, ?_⟩
  have p := h false true
  intro i
  cases i
  · exact (by decide : ∀ x : Bool, x=(false ^^ x)) _
  · exact (by decide : ∀ x y : Bool, x≠y → y=(true ^^ x)) _ _ (by grind)

def pos (u : α × α) : Bool → α
  | false => u.1
  | true => u.2

-- No condition on the retiring slot is imposed.
def keep (u v : α × α) (k : Bool) :=
  ∀ i j, pos u i = pos v j → (i ^^ k) = j

theorem keepTable (a b c d : α) (k : Bool) :
    keep (a,b) (c,d) k ↔
      (a=c → k=false) ∧ (a=d → k=true) ∧
      (b=c → k=true) ∧ (b=d → k=false) := by
  cases k <;> simp [keep, Bool.forall_bool, pos] <;> grind

theorem uniqueTransport (a b c d : α) (ab : a≠b) (cd : c≠d)
    (touch : hit a b c d) :
    ∃ k, keep (a,b) (c,d) k ∧ ∀ v, keep (a,b) (c,d) v → v=k := by
  unfold hit at touch
  simp only [keepTable]
  by_cases eq : a=c ∨ b=d
  · exact ⟨false,by grind⟩
  exact ⟨true,by grind⟩

theorem triangleExchange (a b c : α) (i j k : Bool)
    (e : keep (a,b) (b,c) i)
    (f : keep (b,c) (c,a) j)
    (g : keep (c,a) (a,b) k) :
    ((i ^^ j) ^^ k) = true := by
  simp only [keepTable] at *
  have hi : i=true := by grind
  have hj : j=true := by grind
  have hk : k=true := by grind
  rw [hi,hj,hk]
  rfl

-- Exterior is (a,b), the two other menus have cyclic frames.
def inside (a b c : α) : Bool → α × α
  | false => (b,c)
  | true => (c,a)

theorem outsideChoice (a b c x y : α) (t : oneOfThree a b c x y)
    (o : ¬ edge a b x y) :
    ∃ i, edge (inside a b c i).1 (inside a b c i).2 x y := by
  unfold oneOfThree at t
  by_cases u : edge b c x y
  · exact ⟨false,u⟩
  exact ⟨true,show edge c a x y from by grind⟩

theorem menuSwitch (a b c : α) (i j k : Bool)
    (e : keep (inside a b c i) (inside a b c j) k) :
    k = (i ^^ j) := by
  cases i <;> cases j <;> simp [inside, keepTable] at * <;> grind

theorem viaExterior (a b c : α) (i j u v : Bool)
    (e : keep (inside a b c i) (a,b) u)
    (f : keep (a,b) (inside a b c j) v) :
    (u ^^ v) = false := by
  cases i <;> cases j <;> simp [inside, keepTable] at * <;> grind

theorem comparePaths (a b c : α) (i j k u v : Bool)
    (e : keep (inside a b c i) (inside a b c j) k)
    (f : keep (inside a b c i) (a,b) u)
    (g : keep (a,b) (inside a b c j) v) :
    (k ≠ (u ^^ v)) ↔ i ≠ j := by
  rw [menuSwitch a b c i j k e, viaExterior a b c i j u v f g]
  cases i <;> cases j <;> decide

theorem triangleForced [Nonempty α] (M : α → α → Prop)
    (h : Intersecting M) (n : noHub M) :
    ∃ a b c i j k, M a b ∧ M b c ∧ M c a ∧
      keep (a,b) (b,c) i ∧ keep (b,c) (c,a) j ∧ keep (c,a) (a,b) k ∧
      ((i ^^ j) ^^ k)=true := by
  obtain ⟨a,b,c,x,y,z,ab,bc,ca,_⟩ := triangle M h n
  obtain ⟨i,e,_⟩ := uniqueTransport a b b c x y (h.overlap _ _ _ _ ab bc)
  obtain ⟨j,f,_⟩ := uniqueTransport b c c a y z (h.overlap _ _ _ _ bc ca)
  obtain ⟨k,g,_⟩ := uniqueTransport c a a b z x (h.overlap _ _ _ _ ca ab)
  exact ⟨a,b,c,i,j,k,ab,bc,ca,e,f,g,triangleExchange a b c i j k e f g⟩
end Menus

namespace Contact
-- At 00,01,10,11, count all edges flipping each bit.
structure Routes where
  p : Nat -- 00-01
  q : Nat -- 00-10
  r : Nat -- 00-11
  s : Nat -- 01-10
  t : Nat -- 01-11
  u : Nat -- 10-11
deriving DecidableEq

def count (g : Routes) :=
  g.p+g.r=2 ∧ g.q+g.r=2 ∧
  g.p+g.s=2 ∧ g.t+g.s=2 ∧
  g.q+g.s=2 ∧ g.u+g.s=2 ∧
  g.t+g.r=2 ∧ g.u+g.r=2

def family (m : Nat) : Routes := ⟨2-m,2-m,m,m,2-m,2-m⟩
def joint := family 2

theorem classify (g : Routes) :
    count g ↔ g.r≤2 ∧ g=family g.r := by
  cases g
  simp [count,family]
  omega

theorem oneBlocked (g : Routes) (cn : count g)
    (b : g.p=0 ∨ g.q=0 ∨ g.t=0 ∨ g.u=0) : g=joint := by
  cases g
  simp [count,joint,family] at *
  omega

variable {α : Type}

def safe (g : Routes) (a b c d : α) :=
  (g.p>0 → a=b) ∧ (g.q>0 → a=c) ∧ (g.r>0 → a=d) ∧
  (g.s>0 → b=c) ∧ (g.t>0 → b=d) ∧ (g.u>0 → c=d)

theorem sideMissing (g : Routes) (a b c d : α) (s : safe g a b c d)
    (n : ¬(a=b ∧ a=c ∧ a=d)) :
    g.p=0 ∨ g.q=0 ∨ g.t=0 ∨ g.u=0 := by
  unfold safe at s
  grind

theorem checkerboard (g : Routes) (a b c d : α) (cn : count g)
    (s : safe g a b c d) (n : ¬(a=b ∧ a=c ∧ a=d)) :
    g=joint ∧ a=d ∧ b=c ∧ a≠b := by
  have h := oneBlocked g cn (sideMissing g a b c d s n)
  rw [h] at s ⊢
  simp [safe,joint,family] at s
  grind

theorem converse (a b c d : α) (x : a=d) (y : b=c) :
    count joint ∧ safe joint a b c d := by
  simp [safe,count,joint,family,x,y]

theorem exact (g : Routes) (a b c d : α) (n : ¬(a=b ∧ a=c ∧ a=d)) :
    count g ∧ safe g a b c d ↔ g=joint ∧ a=d ∧ b=c := by
  constructor
  · intro ⟨cn,s⟩
    obtain ⟨u,v,w,_⟩ := checkerboard g a b c d cn s n
    exact ⟨u,v,w⟩
  · intro ⟨u,v,w⟩
    rw [u]
    exact converse a b c d v w

theorem flat (m : Nat) (h : m≤2) (a : α) :
    count (family m) ∧ safe (family m) a a a a := by
  simp [count,safe,family]
  omega
end Contact

namespace Paths

variable {ι : Type}

inductive Walk (E : ι → ι → Bool → Prop) : ι → ι → Bool → Prop
  | nil (x : ι) : Walk E x x false
  | snoc {x y z : ι} {i j : Bool} :
    Walk E x y i → E y z j → Walk E x z (i ^^ j)

variable {E : ι → ι → Bool → Prop} {x y z : ι} {i j : Bool}

theorem step (e : E x y i) : Walk E x y i := by
  have h := Walk.snoc (Walk.nil _) e
  simpa using h

theorem join (p : Walk E x y i) (q : Walk E y z j) :
    Walk E x z (i ^^ j) := by
  induction q with
  | nil => simpa using p
  | snoc h e ih =>
    rw [← Bool.xor_assoc]
    exact Walk.snoc ih e

theorem reverse (sym : ∀ a b k, E a b k → E b a k) (p : Walk E x y i) :
    Walk E y x i := by
  induction p with
  | nil => exact Walk.nil x
  | snoc h e ih =>
    rw [Bool.xor_comm]
    exact join (step (sym _ _ _ e)) ih

-- A separate change of frame is allowed at every configuration.
def reframe (E : ι → ι → Bool → Prop) (g : ι → Bool)
    (x y : ι) (k : Bool) := E x y (g x ^^ k ^^ g y)

theorem frameStep (e : E x y i) (g : ι → Bool) :
    reframe E g x y (g x ^^ i ^^ g y) := by
  unfold reframe
  have rule : ∀ a b c : Bool, (a ^^ (a ^^ b ^^ c) ^^ c)=b := by decide
  rw [rule]
  exact e

theorem frameWalk (p : Walk E x y i) (g : ι → Bool) :
    Walk (reframe E g) x y (g x ^^ i ^^ g y) := by
  induction p with
  | nil => simpa using (Walk.nil (E := reframe E g) x)
  | @snoc b c m n h e ih =>
    have rule : ∀ u v w f l : Bool, (u ^^ (f ^^ l) ^^ w)=
        ((u ^^ f ^^ v) ^^ (v ^^ l ^^ w)) := by decide
    rw [rule (g x) (g b) (g c) m n]
    exact Walk.snoc ih (frameStep e g)

theorem frameLoop (p : Walk E x x i) (g : ι → Bool) :
    Walk (reframe E g) x x i := by
  have rule : ∀ a b : Bool, (a ^^ b ^^ a)=b := by decide
  have q := frameWalk p g
  rw [rule] at q
  exact q

def potential (E : ι → ι → Bool → Prop) (g : ι → Bool) :=
  ∀ a b k, E a b k → (g a ^^ k)=g b

theorem along (g : ι → Bool) (h : potential E g) (p : Walk E x y i) :
    (g x ^^ i)=g y := by
  induction p with
  | nil => simp
  | snoc _ e ih =>
    rw [← Bool.xor_assoc,ih,h _ _ _ e]

theorem pathParity (r : ι) (sym : ∀ a b k, E a b k → E b a k)
    (flat : ¬ Walk E r r true) (p : Walk E r x i) (q : Walk E r x j) :
    i=j := by
  have f := join p (reverse sym q)
  cases i <;> cases j
  · rfl
  · exact False.elim (flat f)
  · exact False.elim (flat f)
  · rfl

-- Every closed route is even iff all link permutations can be removed by
-- relabeling. Connectivity need only hold at the chosen entrance.
theorem flatIff (r : ι) (sym : ∀ a b k, E a b k → E b a k)
    (connected : ∀ v, ∃ i, Walk E r v i) :
    (¬ Walk E r r true) ↔ ∃ g, potential E g := by
  constructor
  · intro h
    let g := fun v => Classical.choose (connected v)
    have p : ∀ v, Walk E r v (g v) := fun v => Classical.choose_spec (connected v)
    exact ⟨g,fun a b k e => pathParity r sym h (Walk.snoc (p a) e) (p b)⟩
  · intro ⟨g,h⟩ q
    have l := along g h q
    cases u : g r <;> rw [u] at l <;> contradiction

theorem moveLoop (sym : ∀ a b k, E a b k → E b a k)
    (p : Walk E x y i) (q : Walk E y y true) : Walk E x x true := by
  have h := join (join p q) (reverse sym p)
  have rule : ∀ a : Bool, (a ^^ true ^^ a)=true := by decide
  rw [rule] at h
  exact h

-- A permanently available opportunity supplies a potential.
theorem permanent {α : Type} (hub : α) (m : ι → α × α)
    (present : ∀ a, ∃ i, Menus.pos (m a) i=hub)
    (retained : ∀ a b k, E a b k → Menus.keep (m a) (m b) k) :
    ∃ g, potential E g := by
  let g := fun a => Classical.choose (present a)
  have p : ∀ a, Menus.pos (m a) (g a)=hub :=
    fun a => Classical.choose_spec (present a)
  refine ⟨g,?_⟩
  intro a b k e
  exact retained a b k e (g a) (g b) ((p a).trans (p b).symm)

-- Repetition of the same menu contributes no turn. An odd count of
-- changes of cyclic menu is exactly an odd permutation along the walk.
def parity : Nat → Bool
  | 0 => false
  | n+1 => !(parity n)

def toggles : List Bool → Bool
  | [] => false
  | x::xs => x ^^ toggles xs

theorem parityCount (xs : List Bool) :
    toggles xs = parity (xs.count true) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [toggles,ih,parity]

theorem triangleIntoRoot (sym : ∀ a b k, E a b k → E b a k)
    (r a b c : ι) {α : Type} (u v w : α)
    (hit : ∃ m, Walk E r a m)
    (p : E a b i) (q : E b c j) {k : Bool} (t : E c a k)
    (f : Menus.keep (u,v) (v,w) i)
    (g : Menus.keep (v,w) (w,u) j)
    (h : Menus.keep (w,u) (u,v) k) :
    ∀ gauge, Walk (reframe E gauge) r r true := by
  intro gauge
  obtain ⟨m,l⟩ := hit
  have circle := Walk.snoc (Walk.snoc (step p) q) t
  rw [Menus.triangleExchange u v w i j k f g h] at circle
  exact frameLoop (moveLoop sym l circle) gauge
end Paths

namespace Reflection
variable {K : Type} [Field K] [IsCharP K 0]
-- r(y)=-(y+i s)/(y-i s) with real and imaginary parts a,b.
def response (y s a b : K) := y*a+s*b= -y ∧ y*b-s*a= -s

theorem parts (y s a b : K) (h : response y s a b) :
    (y^2+s^2)*a=s^2-y^2 ∧ (y^2+s^2)*b= -2*y*s ∧
    (y^2+s^2)*(a^2+b^2)=y^2+s^2 := by
  unfold response at h
  grind

theorem modulus (y s a b : K) (h : response y s a b)
    (d : y^2+s^2≠0) : a^2+b^2=1 := by
  have f := (parts y s a b h).2.2
  grind

theorem plus (y s a b : K) (h : response y s a b) (hs : s≠0) :
    (a=1 ∧ b=0) ↔ y=0 := by
  unfold response at h
  grind

theorem gap (y s a b : K) (h : response y s a b) :
    (y^2+s^2)*((a+1)^2+b^2)=4*s^2 ∧
    (y^2+s^2)*((a-1)^2+b^2)=4*y^2 := by
  have f := parts y s a b h
  grind

theorem summed (u v s a b c d : K) (h : response u s a b)
    (k : response v s c d) :
    (u*v-s^2)*(a+c)+s*(u+v)*(b+d)= -2*(u*v+s^2) ∧
    (u*v-s^2)*(b+d)-s*(u+v)*(a+c)=0 := by
  unfold response at h k
  grind

theorem squareSum (u v s a b c d : K) (h : response u s a b)
    (k : response v s c d) :
    (u^2+s^2)*(v^2+s^2)*((a+c)^2+(b+d)^2)=4*(u*v+s^2)^2 := by
  have f := summed u v s a b c d h k
  have q : ((u*v-s^2)*(a+c)+s*(u+v)*(b+d))^2 +
      ((u*v-s^2)*(b+d)-s*(u+v)*(a+c))^2 =
      (u^2+s^2)*(v^2+s^2)*((a+c)^2+(b+d)^2) := by grind
  rw [← q,f.1,f.2]
  grind

theorem opposite (u v s a b c d : K) (h : response u s a b)
    (k : response v s c d) (hu : u^2+s^2≠0) (hv : v^2+s^2≠0) :
    (a= -c ∧ b= -d) ↔ u*v+s^2=0 := by
  have p := summed u v s a b c d h k
  have f : (u*v-s^2)^2+(s*(u+v))^2=(u^2+s^2)*(v^2+s^2) := by grind
  constructor
  · grind
  · intro z
    have E : (u*v-s^2)*(a+c)+s*(u+v)*(b+d)=0 := by rw [p.1,z];grind
    have F := p.2
    have det : ∀ x y z w : K, x*z+y*w=0 → x*w-y*z=0 →
        (x^2+y^2)*z=0 ∧ (x^2+y^2)*w=0 := by
      intro x y t w m n
      grind
    have hh := det _ _ _ _ E F
    rw [f] at hh
    grind
end Reflection

namespace Compare
/- Coordinates for a single Kraus matrix K[a,b;i,j]. The first output
is the common opportunity. E is untouched. The hypothesis says that
symmetric basis inputs of either test have symmetric outputs. No
amplitude on an antisymmetric input is prescribed. -/
variable {ι R : Type} [DecidableEq ι] [Field R] [IsCharP R 0]

def resident (K : ι → ι → ι → ι → R) :=
  ∀ a b e i j y,
    (if e=j then K a b i y else 0) + (if e=i then K a b j y else 0) =
    (if a=j then K e b i y else 0) + (if a=i then K e b j y else 0)

def live (K : ι → ι → ι → ι → R) :=
  ∀ a b i j, K a b i j + K a b j i = K b a i j + K b a j i

theorem residentOff (K : ι → ι → ι → ι → R) (h : resident K)
    (a b i y : ι) (ne : a≠i) : K a b i y=0 := by
  have p := h a b i i i y
  simp [ne] at p
  grind

theorem residentSame (K : ι → ι → ι → ι → R) (h : resident K)
    (b i j y : ι) : K i b i y=K j b j y := by
  by_cases n : i=j
  · rw [n]
  have p := h i b j i j y
  simp [n,Ne.symm n] at p
  grind

theorem secondOff (K : ι → ι → ι → ι → R) (h : resident K) (k : live K)
    (i b y : ι) (ne : b≠y) : K i b i y=0 := by
  rw [residentSame K h b i y y]
  have p := k y b y y
  rw [residentOff K h b y y y ne] at p
  grind

theorem liveSame (K : ι → ι → ι → ι → R) (h : resident K) (k : live K)
    (i j : ι) : K i j i j=K j i j i := by
  by_cases n : i=j
  · rw [n]
  have p := k i j i j
  rw [residentOff K h i j j i n,residentOff K h j i i j (Ne.symm n)] at p
  grind

theorem scalar [Nonempty ι] (K : ι → ι → ι → ι → R) (h : resident K) (k : live K) :
    ∃ z : R, ∀ a b i y, K a b i y = if a=i ∧ b=y then z else 0 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty ι)
  refine ⟨K x x x x,?_⟩
  intro a b i y
  by_cases p : a=i
  · subst a
    by_cases q : b=y
    · subst b
      simp only [and_self,ite_true]
      rw [residentSame K h y i x y,liveSame K h k x y,residentSame K h x y x x]
    · simp [q,secondOff K h k i b y q]
  · simp [p,residentOff K h a b i y p]

theorem sufficient (K : ι → ι → ι → ι → R) (z : R)
    (h : ∀ a b i y, K a b i y = if a=i ∧ b=y then z else 0) :
    resident K ∧ live K := by
  constructor
  · intro a b e i j y
    simp only [h]
    grind
  · intro a b i j
    simp only [h]
    grind

theorem comparisonIff [Nonempty ι] (K : ι → ι → ι → ι → R) :
    (resident K ∧ live K) ↔
      ∃ z : R, ∀ a b i y, K a b i y = if a=i ∧ b=y then z else 0 := by
  constructor
  · intro ⟨h,k⟩
    exact scalar K h k
  · intro ⟨z,h⟩
    exact sufficient K z h
end Compare

namespace Triangle
open Reflection
variable {K : Type} [Field K] [IsCharP K 0]

-- Equations after eliminating the two inner vertices. E=1,3 are the
-- two possible singularities of this parametrization.
def coefficients (E p m s : K) :=
  2*(E-1)*p=4*E-E*(E-1) ∧
  2*(E-3)*m=4*(E-2)-E*(E-3) ∧ 4*s^2=4*E-E^2

theorem polynomial (E p m s : K) (h : coefficients E p m s) :
    (E-1)*(E-3)*(p*m+s^2)= -E*(E^2-6*E+7) := by
  unfold coefficients at h
  have eq : (2*(E-1)*p)*(2*(E-3)*m)=(4*E-E*(E-1))*(4*(E-2)-E*(E-3)) :=
    by rw [h.1,h.2.1]
  grind

theorem exactCriterion (E p m s a b c d : K) (h : coefficients E p m s)
    (e0 : E≠0) (e1 : E≠1) (e3 : E≠3)
    (l : response p s a b) (r : response m s c d)
    (hl : p^2+s^2≠0) (hr : m^2+s^2≠0) :
    (a= -c ∧ b= -d) ↔ E^2-6*E+7=0 := by
  rw [opposite _ _ _ _ _ _ _ l r hl hr]
  have f := polynomial E p m s h
  have u : (E-1)≠0 := by grind
  have v : (E-3)≠0 := by grind
  have cancel : ∀ a b c u v : K, a*b*u= -c*v → a≠0 → b≠0 → c≠0 → (u=0 ↔ v=0) := by
    intro a b c u v eq h1 h2 h3
    clear f h e0 e1 e3 l r hl hr
    grind
  exact cancel _ _ _ _ _ f u v e0

theorem root (x p m s a b c d : K) (q : x^2=2)
    (h : coefficients (3-x) p m s)
    (l : response p s a b) (r : response m s c d)
    (hl : p^2+s^2≠0) (hr : m^2+s^2≠0) :
    a= -c ∧ b= -d := by
  apply (exactCriterion _ _ _ _ _ _ _ _ h (by grind) (by grind) (by grind)
    l r hl hr).mpr
  grind

theorem rootSpeed (x s : K) (q : x^2=2) (h : 4*s^2=4*(3-x)-(3-x)^2) :
    (2*s)^2=1+2*x ∧ s≠0 := by
  have u : (2*s)^2=1+2*x := by grind
  grind
end Triangle

namespace Kernel
/- A zero-energy vector must agree along every edge. For a binary
transport, projection onto the invariant subspace then becomes a check of
whether a scalar field with a transported minus sign can have a nonzero
boundary value. -/
open Paths
variable {ι K : Type} [Field K] [IsCharP K 0]
variable {E : ι → ι → Bool → Prop} {x y : ι} {i : Bool}

def parallel (E : ι → ι → Bool → Prop) (f : ι → K) :=
  ∀ a b k, E a b k → f b=if k then -f a else f a

omit [IsCharP K 0] in
theorem extend (f : ι → K) (h : parallel E f) (p : Walk E x y i) :
    f y=if i then -f x else f x := by
  induction p with
  | nil => rfl
  | @snoc b c m n _ e ih =>
    rw [h _ _ _ e,ih]
    cases m <;> cases n <;> simp <;> grind

theorem oddZero (f : ι → K) (h : parallel E f) (p : Walk E x x true) :
    f x=0 := by
  have u := extend f h p
  simp at u
  grind

omit [IsCharP K 0] in
theorem potentialField (g : ι → Bool) (h : potential E g) (z : K) :
    parallel E (fun x => if g x then -z else z) := by
  intro a b k e
  dsimp only
  rw [← h a b k e]
  cases g a <;> cases k <;> simp <;> grind

theorem nonzeroIff (r : ι) (sym : ∀ a b k, E a b k → E b a k)
    (connected : ∀ v, ∃ i, Walk E r v i) :
    (∃ f : ι → K, parallel E f ∧ f r≠0) ↔ ¬ Walk E r r true := by
  constructor
  · intro ⟨f,h,p⟩ q
    exact p (oddZero f h q)
  · intro h
    obtain ⟨g,hg⟩ := (flatIff r sym connected).mp h
    refine ⟨_, potentialField g hg (1 : K), ?_⟩
    cases g r <;> simp <;> grind
end Kernel

namespace Contact
open Menus
variable {α : Type}

-- Agreement of the two transports on every positive route.
def passes (a b c : α) (i j : Bool) (n : Nat) :=
  n>0 → ∃ k u v, keep (inside a b c i) (inside a b c j) k ∧
    keep (inside a b c i) (a,b) u ∧ keep (a,b) (inside a b c j) v ∧
    k=(u ^^ v)

theorem sameColor (a b c : α) (i j : Bool) (n : Nat)
    (h : passes a b c i j n) (hn : n>0) : i=j := by
  obtain ⟨k,u,v,e,f,t,z⟩ := h hn
  have p := comparePaths a b c i j k u v e f t
  grind

def tests (g : Routes) (a b c : α) (i j k l : Bool) :=
  passes a b c i j g.p ∧ passes a b c i k g.q ∧ passes a b c i l g.r ∧
  passes a b c j k g.s ∧ passes a b c j l g.t ∧ passes a b c k l g.u

theorem fromPaths (g : Routes) (a b c : α) (i j k l : Bool)
    (cn : count g) (h : tests g a b c i j k l) (n : ¬(i=j ∧ i=k ∧ i=l)) :
    g=joint ∧ i=l ∧ j=k ∧ i≠j := by
  obtain ⟨p,q,r,s,t,u⟩ := h
  exact checkerboard g i j k l cn
    ⟨sameColor _ _ _ _ _ _ p, sameColor _ _ _ _ _ _ q, sameColor _ _ _ _ _ _ r,
     sameColor _ _ _ _ _ _ s, sameColor _ _ _ _ _ _ t, sameColor _ _ _ _ _ _ u⟩ n

-- The old crossing action on each one-bit sign character is four
-- times that character. Here the amplitudes have been divided by
-- the nonzero local input sign, making every flip contribute two.
def signTests (g : Routes) :=
  2*g.p+2*g.r=4 ∧ 2*g.q+2*g.r=4 ∧
  2*g.p+2*g.s=4 ∧ 2*g.t+2*g.s=4 ∧
  2*g.q+2*g.s=4 ∧ 2*g.u+2*g.s=4 ∧
  2*g.t+2*g.r=4 ∧ 2*g.u+2*g.r=4

theorem signCounts (g : Routes) : signTests g ↔ count g := by
  unfold signTests count
  omega

-- If the colors are nonconstant, only the two complementary
-- orientations share their color. Record the two possible phases.
theorem parityPattern (g : Routes) (a b c : α) (i j k l : Bool)
    (cn : signTests g) (h : tests g a b c i j k l)
    (n : ¬(i=j ∧ i=k ∧ i=l)) :
    g=joint ∧ (i,j,k,l)=(i,!i,!i,i) := by
  obtain ⟨z,p,q,m⟩ := fromPaths g a b c i j k l ((signCounts g).mp cn) h n
  have u : ∀ a b : Bool, a≠b → b=(!a) := by decide
  rw [u i j m] at q ⊢
  rw [z,← q,← p]
  exact ⟨rfl,rfl⟩

end Contact

namespace Triangle
open Reflection
variable {K : Type} [Field K] [IsCharP K 0]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

omit [IsCharP K 0] in
theorem regular (s u : K) (h : s≠0) : u^2+s^2≠0 := by
  have a := OrderedRing.sq_nonneg (a:=u)
  have b := OrderedRing.sq_pos h
  grind

theorem finiteSign (x p m s a b c d : K) (q : x^2=2)
    (h : coefficients (3-x) p m s)
    (l : response p s a b) (r : response m s c d) :
    a= -c ∧ b= -d ∧ a^2+b^2=1 ∧ (2*s)^2=1+2*x ∧ s≠0 := by
  obtain ⟨v,hv⟩ := rootSpeed x s q h.2.2
  have hp := regular s p hv
  have hm := regular s m hv
  obtain ⟨u,w⟩ := root x p m s a b c d q h l r hp hm
  exact ⟨u,w,modulus p s a b l hp,v,hv⟩
end Triangle
end Continuations

-- Axiom audit, one entry per theorem.
