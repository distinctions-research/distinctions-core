module

public import Std

@[expose] public section

namespace Distinctions.Observer.RallyGas

inductive Mark where | a | b | t
  deriving DecidableEq, Repr
open Mark

instance decMarkAll (p : Mark → Prop) [d : ∀ i, Decidable (p i)] :
    Decidable (∀ i, p i) :=
  decidable_of_iff (p a ∧ p b ∧ p t)
    ⟨fun ⟨ha,hb,ht⟩ i => by cases i <;> assumption, fun h => ⟨h a,h b,h t⟩⟩

instance decBitAll (p : Bool → Prop) [d : ∀ i, Decidable (p i)] :
    Decidable (∀ i, p i) :=
  decidable_of_iff (p false ∧ p true)
    ⟨fun ⟨hf,ht⟩ i => by cases i <;> assumption, fun h => ⟨h false,h true⟩⟩

abbrev Pair := Mark × Mark
abbrev Gate := Pair → Pair
abbrev Wall := Mark → Mark → Bool
def flip (p : Pair) : Pair := (p.2,p.1)
def bit (x : Bool) : Nat := if x then 1 else 0

def wall (x y z : Bool) : Wall
  | t,a | a,t => x
  | t,b | b,t => y
  | t,t => z
  | _,_ => false

def degree (r : Wall) (i : Mark) := bit (r i a) + bit (r i b) + bit (r i t)
def q4 (r : Wall) (i j u v : Mark) :=
  degree r i * degree r i + degree r j * degree r j + 2*(degree r u * degree r v)
def m4 (r : Wall) (i j u v : Mark) :=
  degree r i + degree r j + degree r u + degree r v

def admissible (r : Wall) (i j u v : Mark) :=
  i≠j ∧ u≠v ∧ r i i=false ∧ r j j=false ∧ r u v=false
def winning (i j u v : Mark) := (i=t ∨ j=t) ∧ u≠t ∧ v≠t

theorem finite_table : ∀ (x y z : Bool) (i j u v : Mark),
    let r := wall x y z
    i≠j → u≠v → r i i=false → r j j=false → r u v=false →
    let q := q4 r i j u v
    let m := m4 r i j u v
    4*q ≤ m*m+3 ∧ (m*m < 4*q →
      q=7 ∧ m=5 ∧ x=true ∧ y=true ∧ z=false ∧ (i=t ∨ j=t) ∧ u≠t ∧ v≠t) := by
  intro x y z
  cases x <;> cases y <;> cases z <;> decide

structure Law (D : Gate) (r : Wall) : Prop where
  reverse : ∀ p, D (D p)=p
  mirror : ∀ p, D (flip p)=flip (D p)
  symm : ∀ i j, r i j=r j i
  keep : ∀ i j, r (D (i,j)).1 (D (i,j)).2 = r i j
  aa : r a a=false
  ab : r a b=false
  bb : r b b=false

def reflection : Wall := wall true true false

theorem oneTwo : ∀ i j, reflection i j=true ↔ (i=t ∧ j≠t ∨ i≠t ∧ j=t) := by decide

def sum3 (f : Mark → Nat) := f a + f b + f t
def eligible (D : Gate) (f : Pair → Nat) :=
  f (D (a,a)) + f (D (b,b)) + f (D (a,b)) + f (D (b,a))

/-- 36 trials, from four central launches and two independent exterior marks. -/
def joint (D : Gate) (r : Wall) := eligible D (fun p =>
  sum3 (fun x => sum3 (fun y => bit (r p.1 x) * bit (r y p.2))))

/-- 12 trials per side. Their independent product has denominator 144. -/
def leftCount (D : Gate) (r : Wall) :=
  eligible D (fun p => sum3 (fun x => bit (r p.1 x)))
def rightCount (D : Gate) (r : Wall) :=
  eligible D (fun p => sum3 (fun y => bit (r y p.2)))

def shape (D : Gate) (i j u v : Mark) :=
  D (a,a)=(i,i) ∧ D (b,b)=(j,j) ∧ D (a,b)=(u,v) ∧ D (b,a)=(v,u)

section
variable {D : Gate} {r : Wall} (h : Law D r)
include h

theorem inject (p q : Pair) (e : D p=D q) : p=q := by
  have k := congrArg D e
  rwa [h.reverse,h.reverse] at k

theorem diagonal (x : Mark) : ∃ y, D (x,x)=(y,y) := by
  have k := congrArg Prod.fst (h.mirror (x,x))
  change (D (x,x)).1=(D (x,x)).2 at k
  exact ⟨_,Prod.ext k rfl⟩

theorem form : ∃ i j u v, shape D i j u v ∧ admissible r i j u v := by
  obtain ⟨i,hi⟩ := diagonal h a
  obtain ⟨j,hj⟩ := diagonal h b
  obtain ⟨u,v,he⟩ : ∃ u v, D (a,b)=(u,v) := ⟨_,_,rfl⟩
  have hv : D (b,a)=(v,u) := (h.mirror (a,b)).trans (congrArg flip he)
  have ij : i≠j := by
    intro e
    subst j
    have bad := inject h _ _ (hi.trans hj.symm)
    contradiction
  have uv : u≠v := by
    intro e
    subst v
    have bad := inject h _ _ (he.trans hv.symm)
    contradiction
  have ci := (h.keep a a).trans h.aa
  have cj := (h.keep b b).trans h.bb
  have cu := (h.keep a b).trans h.ab
  rw [hi] at ci
  rw [hj] at cj
  rw [he] at cu
  exact ⟨i,j,u,v,⟨hi,hj,he,hv⟩,ij,uv,ci,cj,cu⟩

theorem wallForm : r=wall (r a t) (r b t) (r t t) := by
  funext i j
  cases i <;> cases j <;> first
    | rfl
    | exact h.aa
    | exact h.ab
    | exact h.bb
    | exact (h.symm b a).trans h.ab
    | exact h.symm _ _

theorem marginals {i j u v : Mark} (s : shape D i j u v) :
    leftCount D r = m4 r i j u v ∧ rightCount D r = m4 r i j u v := by
  obtain ⟨da,db,du,dv⟩ := s
  have k : ∀ x, sum3 (fun y => bit (r y x)) = degree r x := by
    intro x
    dsimp only [sum3,degree]
    rw [h.symm a x,h.symm b x,h.symm t x]
  unfold leftCount rightCount eligible m4
  rw [da,db,du,dv]
  constructor
  · rfl
  · dsimp only
    rw [k i,k j,k v,k u]
    omega

theorem jointCount {i j u v : Mark} (s : shape D i j u v) :
    joint D r = q4 r i j u v := by
  have k : ∀ p : Pair, sum3 (fun x => sum3 (fun y => bit (r p.1 x) * bit (r y p.2))) =
      degree r p.1 * degree r p.2 := by
    intro p
    dsimp only [sum3,degree]
    rw [h.symm a p.2,h.symm b p.2,h.symm t p.2]
    simp only [Nat.add_mul,Nat.mul_add]
    omega
  obtain ⟨da,db,du,dv⟩ := s
  unfold joint eligible
  rw [da,db,du,dv]
  dsimp only
  rw [k (i,i),k (j,j),k (u,v),k (v,u)]
  dsimp [q4]
  rw [Nat.mul_comm (degree r v) (degree r u)]
  omega

theorem classification :
    let q := joint D r
    let m := leftCount D r * rightCount D r
    4*q ≤ m+3 ∧
      (m < 4*q → q=7 ∧ leftCount D r=5 ∧ rightCount D r=5 ∧ r=reflection ∧
        ∃ i j u v, shape D i j u v ∧ winning i j u v) := by
  obtain ⟨i,j,u,v,s,hij,huv,hi,hj,hu⟩ := form h
  obtain ⟨l,m⟩ := marginals h s
  have q := jointCount h s
  dsimp only
  rw [l,m,q]
  have table := finite_table (r a t) (r b t) (r t t) i j u v
  rw [← wallForm h] at table
  obtain ⟨bound,eq⟩ := table hij huv hi hj hu
  refine ⟨bound,fun lt => ?_⟩
  obtain ⟨eqQ,eqM,x,y,z,w⟩ := eq lt
  have law := wallForm h
  rw [x,y,z] at law
  exact ⟨eqQ,eqM,eqM,law,i,j,u,v,s,w⟩

end


/-- Inward carriers after reflection bear the exterior input's output mark. -/
def inward (D : Gate) (p : Pair) (x y : Mark) : Pair :=
  ((D (p.1,x)).2,(D (y,p.2)).1)

def badAt (D : Gate) (r : Wall) (p : Pair) (x y : Mark) :=
  if r p.1 x && r y p.2 then bit (r (inward D p x y).1 (inward D p x y).2) else 0

def lost (D : Gate) (r : Wall) :=
  eligible D (fun p => sum3 (fun x => sum3 (fun y => badAt D r p x y)))

def best : Gate
  | (a,a) => (t,t) | (t,t) => (a,a) | (b,b) => (b,b)
  | (a,b) => (b,a) | (b,a) => (a,b)
  | (a,t) => (b,t) | (b,t) => (a,t)
  | (t,a) => (t,b) | (t,b) => (t,a)

theorem legalBest : Law best reflection := by
  constructor
  · rintro ⟨x,y⟩
    cases x <;> cases y <;> decide
  · rintro ⟨x,y⟩
    cases x <;> cases y <;> decide
  · decide
  · decide
  · decide
  · decide
  · decide

theorem exactScores :
    joint best reflection=7 ∧ leftCount best reflection=5 ∧
    rightCount best reflection=5 ∧ lost best reflection=0 ∧
    4*joint best reflection = leftCount best reflection*rightCount best reflection + 3 := by
  decide

def mark (b0 : Bool) := if b0 then b else a

theorem passBest : ∀ (i j : Bool) (x y : Mark),
    let p := best (mark i,mark j)
    reflection p.1 x=true → reflection y p.2=true →
    reflection (inward best p x y).1 (inward best p x y).2=false := by
  decide

def high (i : Mark) := decide (i=t)
def side (D : Gate) (x : Mark) := high (D (x,t)).1
def projected (f : Mark → Bool) (p u : Mark) := if p=t then f u else !(f p)
def symbolBad (f : Mark → Bool) (i j x y : Mark) :=
  if reflection i x && reflection y j then bit (xor (projected f i x) (projected f j y)) else 0

theorem reflXor : ∀ x y, reflection x y = xor (high x) (high y) := by decide
theorem opposite : ∀ x y, reflection x y = true → high y = !(high x) := by decide

section
variable {D : Gate} (h : Law D reflection)
include h

theorem out (p u : Mark) (e : reflection p u=true) :
    high (D (u,p)).1 = projected (side D) p u := by
  unfold projected
  by_cases pt : p=t
  · subst p; rw [if_pos rfl]; rfl
  · have ut := (((oneTwo p u).mp e).resolve_left (fun z => pt z.1)).2
    subst u
    have k := congrArg Prod.fst (h.mirror (p,t))
    change (D (t,p)).1=(D (p,t)).2 at k
    rw [if_neg pt,k]
    exact opposite _ _ ((h.keep p t).trans e)

theorem compress (i j x y : Mark) :
    badAt D reflection (i,j) x y = symbolBad (side D) i j x y := by
  dsimp [badAt,symbolBad,inward]
  split
  · rename_i same
    obtain ⟨e,f⟩ := Bool.and_eq_true_iff.mp same
    have k := congrArg Prod.fst (h.mirror (i,x))
    change (D (x,i)).1=(D (i,x)).2 at k
    rw [reflXor,← k,out h i x e,out h j y ((h.symm j y).trans f)]
  · rfl

end


/- The six possible actions on the reflecting pairs of a positive-lift gate. -/
inductive Route where
  | straight | left | right | both | exchange | reversed
  deriving DecidableEq, Repr
open Route
instance decRouteAll (p : Route → Prop) [d : ∀ i, Decidable (p i)] :
    Decidable (∀ i, p i) :=
  decidable_of_iff
    (p straight ∧ p left ∧ p right ∧ p both ∧ p exchange ∧ p reversed)
    ⟨fun ⟨s,l,r,g,e,f⟩ i => by cases i <;> assumption,
     fun h => ⟨h _,h _,h _,h _,h _,h _⟩⟩

def wings : Route → Pair × Pair
  | straight => ((a,t),(b,t))
  | left => ((t,a),(b,t))
  | right => ((a,t),(t,b))
  | both => ((t,a),(t,b))
  | exchange => ((b,t),(a,t))
  | reversed => ((t,b),(t,a))

def wingGate (p q : Pair) : Gate
  | (a,t) => p | (b,t) => q
  | (t,a) => flip p | (t,b) => flip q
  | w => w

def make (i j k : Mark) (uv p q : Pair) : Gate
  | (a,a) => (i,i)
  | (b,b) => (j,j)
  | (t,t) => (k,k)
  | (a,b) => uv
  | (b,a) => flip uv
  | w => wingGate p q w

def diag (s : Bool) : Mark × Mark × Mark :=
  if s then (a,t,b) else (t,b,a)
def inside (s : Bool) : Pair := if s then (b,a) else (a,b)
def code (d v : Bool) (w : Route) : Gate :=
  make (diag d).1 (diag d).2.1 (diag d).2.2 (inside v) (wings w).1 (wings w).2

def dmap (i j k : Mark) : Mark → Mark
  | a => i | b => j | t => k

theorem dtable : ∀ i j k : Mark,
    (i=t ∨ j=t) → dmap i j k i=a → dmap i j k j=b → dmap i j k k=t →
    (i,j,k)=diag false ∨ (i,j,k)=diag true := by decide

theorem insideTable : ∀ u v : Mark, u≠t → v≠t → u≠v →
    (u,v)=inside false ∨ (u,v)=inside true := by decide

theorem wtable : ∀ i j k l : Mark, reflection i j=true → reflection k l=true →
    wingGate (i,j) (k,l) (i,j)=(a,t) → wingGate (i,j) (k,l) (k,l)=(b,t) →
    ((i,j),(k,l))=wings straight ∨ ((i,j),(k,l))=wings left ∨
    ((i,j),(k,l))=wings right ∨ ((i,j),(k,l))=wings both ∨
    ((i,j),(k,l))=wings exchange ∨ ((i,j),(k,l))=wings reversed := by decide

section
variable {D : Gate} (h : Law D reflection)
include h

theorem wingAgree (x y : Mark) (e : reflection x y=true) :
    wingGate (D (a,t)) (D (b,t)) (x,y)=D (x,y) := by
  cases x <;> cases y <;> first
    | rfl
    | exact (h.mirror (a,t)).symm
    | exact (h.mirror (b,t)).symm
    | exact False.elim ((by decide : false≠true) e)

theorem wingOptions : ∃ w : Route, (D (a,t),D (b,t))=wings w := by
  have p : reflection (D (a,t)).1 (D (a,t)).2=true := h.keep a t
  have q : reflection (D (b,t)).1 (D (b,t)).2=true := h.keep b t
  have s := (wingAgree h _ _ p).trans (h.reverse (a,t))
  have v := (wingAgree h _ _ q).trans (h.reverse (b,t))
  rcases wtable _ _ _ _ p q s v with k|k|k|k|k|k
  · exact ⟨straight,k⟩
  · exact ⟨left,k⟩
  · exact ⟨right,k⟩
  · exact ⟨both,k⟩
  · exact ⟨exchange,k⟩
  · exact ⟨reversed,k⟩

theorem normalForm {i j u v : Mark} (s : shape D i j u v) (w : winning i j u v) :
    ∃ d c z, D = code d c z := by
  obtain ⟨da,db,du,dv⟩ := s
  obtain ⟨k,dt⟩ := diagonal h t
  have eig : ∀ x, (D (x,x)).1 = dmap i j k x := by
    intro x
    cases x
    · rw [da]; rfl
    · rw [db]; rfl
    · rw [dt]; rfl
  have ki := congrArg Prod.fst (h.reverse (a,a))
  have kj := congrArg Prod.fst (h.reverse (b,b))
  have kk := congrArg Prod.fst (h.reverse (t,t))
  rw [da,eig] at ki
  rw [db,eig] at kj
  rw [dt,eig] at kk
  have exd : ∃ d, (i,j,k)=diag d := by
    rcases dtable i j k w.1 ki kj kk with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  have uv : u≠v := by
    intro e
    subst v
    have bad := inject h _ _ (du.trans dv.symm)
    contradiction
  have exc : ∃ c, (u,v)=inside c := by
    rcases insideTable u v w.2.1 w.2.2 uv with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  obtain ⟨d,hd⟩ := exd
  obtain ⟨c,hc⟩ := exc
  obtain ⟨z,hz⟩ := wingOptions h
  refine ⟨d,c,z,?_⟩
  unfold code
  rw [← hd,← hc,← hz]
  funext p
  obtain ⟨x,y⟩ := p
  cases x <;> cases y <;> first
    | exact da
    | exact db
    | exact dt
    | exact du
    | exact dv
    | rfl
    | exact h.mirror (a,t)
    | exact h.mirror (b,t)

end



theorem codeLaw (d c : Bool) (w : Route) : Law (code d c w) reflection := by
  have legal : ∀ d c w x y,
      let D := code d c w
      D (D (x,y))=(x,y) ∧ D (y,x)=flip (D (x,y)) ∧
      reflection (D (x,y)).1 (D (x,y)).2 = reflection x y := by decide
  refine ⟨?_,?_,legalBest.symm,fun x y => (legal d c w x y).2.2,rfl,rfl,rfl⟩
  · rintro ⟨x,y⟩
    exact (legal d c w x y).1
  · rintro ⟨x,y⟩
    exact (legal d c w x y).2.1

theorem codeUnique {d c d' c' : Bool} {w w' : Route} (eq : code d c w=code d' c' w') :
    d=d' ∧ c=c' ∧ w=w' := by
  have hd : ∀ x y : Bool, (diag x).1=(diag y).1 → x=y := by decide
  have hc : ∀ x y : Bool, inside x=inside y → x=y := by decide
  have hw : ∀ x y, wings x=wings y → x=y := by decide
  have kd := congrArg (fun f : Gate => (f (a,a)).1) eq
  have kc := congrArg (fun f : Gate => f (a,b)) eq
  have kw := congrArg (fun f : Gate => (f (a,t),f (b,t))) eq
  exact ⟨hd d d' kd, hc c c' kc, hw w w' kw⟩

theorem codeScores : ∀ d c w,
    joint (code d c w) reflection=7 ∧ leftCount (code d c w) reflection=5 ∧
    rightCount (code d c w) reflection=5 := by decide

theorem exactClass (D : Gate) (r : Wall) :
    (Law D r ∧ leftCount D r * rightCount D r < 4*joint D r) ↔
    (r=reflection ∧ ∃ d c w, D=code d c w) := by
  constructor
  · rintro ⟨h,lt⟩
    obtain ⟨_,_,_,e,i,j,u,v,s,win⟩ := (classification h).2 lt
    subst r
    exact ⟨rfl, normalForm h s win⟩
  · rintro ⟨rfl,d,c,w,rfl⟩
    obtain ⟨q,l,r⟩ := codeScores d c w
    exact ⟨codeLaw d c w, by rw [q,l,r]; decide⟩

def safe (w : Route) := match w with
  | left | right => false
  | _ => true

theorem codeLoss : ∀ d c w,
    let D := code d c w
    lost D reflection = (if safe w then 0 else 4) ∧
    (safe w=true ↔ side D a=side D b) := by decide

theorem allPass : ∀ d c w,
    safe w=true → ∀ (i j : Bool) (x y : Mark),
    let D := code d c w
    let p := D (mark i,mark j)
    reflection p.1 x=true → reflection y p.2=true →
    reflection (inward D p x y).1 (inward D p x y).2=false := by decide

theorem survival (D : Gate) (r : Wall) (law : Law D r)
    (gain : leftCount D r * rightCount D r < 4*joint D r) :
    (lost D r=0 ↔ side D a=side D b) ∧ (lost D r=0 ∨ lost D r=4) := by
  obtain ⟨rfl,d,c,w,rfl⟩ := (exactClass D r).mp ⟨law,gain⟩
  obtain ⟨e,k⟩ := codeLoss d c w
  rw [e,← k]
  cases safe w <;> decide

theorem bestCode : best = code false true exchange := by
  funext p
  obtain ⟨x,y⟩ := p
  cases x <;> cases y <;> rfl


def labels : List (Bool × Bool × Route) :=
  [false,true].flatMap (fun d => [false,true].flatMap (fun c =>
    [straight,left,right,both,exchange,reversed].map (fun w => (d,c,w))))

def gateOf (p : Bool × Bool × Route) : Gate := code p.1 p.2.1 p.2.2

theorem labelsCover : ∀ d c w, (d,c,w) ∈ labels := by decide

theorem gateCount :
    (labels.map gateOf).Nodup ∧ (labels.map gateOf).length=24 ∧
    (labels.filter (fun u => safe u.2.2)).length=16 := by
  refine ⟨?_, by rw [List.length_map]; decide, by decide⟩
  have nd : labels.Nodup := by decide
  unfold List.Nodup
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ nd
  rintro ⟨d,c,w⟩ ⟨d',c',w'⟩ ne e
  obtain ⟨ed,ec,ew⟩ := codeUnique (d:=d) (c:=c) (w:=w) (d':=d') (c':=c') (w':=w') e
  apply ne
  rw [ed,ec,ew]

theorem catalog (D : Gate) (r : Wall) :
    (Law D r ∧ leftCount D r * rightCount D r < 4*joint D r) ↔
    (r=reflection ∧ D ∈ labels.map gateOf) := by
  rw [exactClass]
  constructor
  · rintro ⟨e,d,c,w,k⟩
    exact ⟨e,List.mem_map.mpr ⟨(d,c,w), labelsCover d c w,k.symm⟩⟩
  · rintro ⟨e,h⟩
    obtain ⟨⟨d,c,w⟩,_,k⟩ := List.mem_map.mp h
    exact ⟨e,d,c,w,k.symm⟩


/-- In spatial order the two marks exchange output positions on reflection. -/
def spatial (D : Gate) (r : Wall) (p : Pair) :=
  if r p.1 p.2 then flip (D p) else D p

theorem spatialInvolution {D : Gate} {r : Wall} (law : Law D r) (p : Pair) :
    spatial D r (spatial D r p)=p := by
  obtain ⟨i,j⟩ := p
  have h := law.keep i j
  have f : r (flip (D (i,j))).1 (flip (D (i,j))).2 = r i j :=
    (law.symm _ _).trans h
  cases e : r i j with
  | false =>
    have g : spatial D r (i,j)=D (i,j) := by simp [spatial,e]
    rw [g,spatial,h,e,if_neg Bool.false_ne_true,law.reverse]
  | true =>
    have g : spatial D r (i,j)=flip (D (i,j)) := by simp [spatial,e]
    rw [g,spatial,f,if_pos e,law.mirror,law.reverse]
    rfl

def delivered (D : Gate) (r : Wall) := joint D r - lost D r

theorem deliveredBound {D : Gate} {r : Wall} (h : Law D r) :
    4 * delivered D r ≤ leftCount D r * rightCount D r + 3 := by
  have k := (classification h).1
  unfold delivered
  omega

theorem deliveredCatalog (D : Gate) (r : Wall) :
    (Law D r ∧ leftCount D r * rightCount D r < 4*delivered D r) ↔
    (r=reflection ∧ D ∈ (labels.filter (fun p => safe p.2.2)).map gateOf) := by
  constructor
  · rintro ⟨law,net⟩
    have strict : leftCount D r * rightCount D r < 4*joint D r := by
      unfold delivered at net
      omega
    obtain ⟨rfl,d,c,w,rfl⟩ := (exactClass D r).mp ⟨law,strict⟩
    have k := (codeLoss d c w).1
    obtain ⟨j,l,q⟩ := codeScores d c w
    unfold delivered at net
    rw [j,l,q,k] at net
    have ok : safe w=true := by
      cases e : safe w
      · rw [e] at net
        exact False.elim ((by decide : ¬ (5*5 < 4*(7-(if false then 0 else 4)))) net)
      · rfl
    exact ⟨rfl,List.mem_map.mpr ⟨(d,c,w),List.mem_filter.mpr ⟨labelsCover _ _ _, ok⟩,rfl⟩⟩
  · rintro ⟨rfl,h⟩
    obtain ⟨⟨d,c,w⟩,inList,e⟩ := List.mem_map.mp h
    have ok : safe w=true := (List.mem_filter.mp inList).2
    have k := (codeLoss d c w).1
    rw [if_pos ok] at k
    obtain ⟨j,l,q⟩ := codeScores d c w
    change code d c w=D at e
    subst D
    refine ⟨codeLaw d c w,?_⟩
    rw [delivered,j,l,q,k]
    decide

end Distinctions.Observer.RallyGas
