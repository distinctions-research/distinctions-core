module

public import GrowingPath

@[expose] public section

/-!
# Restoring a customer without the tip

Recursion LIX, pp. 4–9 and 17–20. Starting from the LVIII work
permutation, first show precisely what is hidden in a fully continuing
path. Then reuse one port coordinate of each interior customer and
prove the local insertion and ejection rules for every gap.

The representation records customers in physical order, with the v bit
of the second founder separated out. The optional last attempt need
not have passed either test. The other founder and fixed addresses
play no role in the word identities. This is classical basis algebra.
-/
namespace CutRecovery
open GrowingPath

/-- The two independent choices are the protected a and the original v. -/
abbrev Seed := Bool × Bool

def old (x y : Bool) (z : Seed) : Body :=
  ⟨z.1,z.1 ^^ x ^^ z.2,x ^^ y,z.2⟩

def basis (x y : Bool) (a : Bool) : Body := ⟨a,a,x,y⟩

theorem passes (p : Body) (z : Seed) :
    admitted false p (old p.c p.v z) := by
  rw [accepts]
  simp [old,Bool.xor_assoc]

theorem character (p w : Body) :
    admitted false p w ↔ old p.c p.v (w.a,w.v) = w := by
  rw [accepts]
  rcases p with ⟨a,b,x,y⟩
  rcases w with ⟨i,j,c,v⟩
  simp only [old,Body.mk.injEq]
  decide +revert

theorem attached (p : Body) (z : Seed) :
    extend p (old p.c p.v z) = ({p with v := z.2},basis p.c p.v z.1) := by
  rcases p with ⟨a,b,x,y⟩
  rcases z with ⟨i,v⟩
  simp only [extend,old,basis,Body.mk.injEq,Prod.mk.injEq]
  decide +revert

theorem legal (p : Body) (zs : List Seed) :
    good false p (zs.map (old p.c p.v)) := by
  induction zs generalizing p with
  | nil => exact trivial
  | cons z zs ih =>
    rw [List.map_cons,good,attached]
    exact ⟨passes p z,ih (basis p.c p.v z.1)⟩

/-- The delivered controls are determined by each single old letter.
Thus the same word cannot be switched to arbitrary other controls. -/
theorem unique_head (p q w : Body) (a : admitted false p w) (b : admitted false q w) :
    p.c = q.c ∧ p.v = q.v := by
  have h := ((character p w).mp a).trans ((character q w).mp b).symm
  simp only [old,Body.mk.injEq] at h
  have e := h.2.1
  have f := h.2.2.1
  cases hp : p.c <;> cases hq : q.c <;>
    simp [hp,hq] at e f ⊢ <;> simp_all

/-- Ignore only the v coordinate of the last body. Even the other
three bits at that site may be used by the local observer. -/
def mask : List Body → List Body
  | [] => []
  | [w] => [{w with v := false}]
  | p :: w :: ws => p :: mask (w :: ws)

theorem mask_cons_grow (q p : Body) (ws : List Body) :
    mask (q :: grow p ws) = q :: mask (grow p ws) := by
  cases ws <;> rfl

def view (p : Body) (zs : List Seed) (y : Bool) :=
  mask (grow {p with v := y} (zs.map (old p.c y)))

theorem indistinguishable (p : Body) (zs : List Seed) (y y' : Bool) :
    view p zs y = view p zs y' := by
  induction zs generalizing p with
  | nil => rfl
  | cons z zs ih =>
    have step (t : Bool) :
        view p (z::zs) t = {p with v := z.2} :: view (basis p.c false z.1) zs t := by
      unfold view
      rw [List.map_cons,grow,mask_cons_grow]
      have eq := attached {p with v := t} z
      simp only at eq
      rw [eq]
      rfl
    rw [step,step,ih]

/-- A blind operation may branch, with arbitrary nonnegative integral
weights. Every branch claiming an exactly recovered old carrier has
weight zero in either history. The same proof uses only equality and
zero for the branch weight, so we allow an arbitrary pointed codomain. -/
theorem no_release {W : Type} [Zero W] (p : Body) (zs : List Seed)
    (z : Seed) (member : z ∈ zs)
    (weight : List Body → Bool → W)
    (sound : ∀ y w, z ∈ zs → w ≠ (old p.c y z).c → weight (view p zs y) w = 0)
    (y w : Bool) : weight (view p zs y) w = 0 := by
  rw [indistinguishable p zs y (p.c ^^ !w)]
  apply sound _ _ member
  simp [old]

/-- Subnormalized correct and wrong counts are c₀,w₀ in the first
history and c₁,w₁ in the second. Bound the change in output mass on
each answer by d₀,d₁. An error rate at most e / D then limits the total
successful mass. This is the classical two-outcome step after decoding. -/
theorem heralding_bound (c₀ w₀ c₁ w₁ d₀ d₁ e D : Nat)
    (answer₀ : c₀ ≤ w₁+d₀) (answer₁ : c₁ ≤ w₀+d₁)
    (error : D*(w₀+w₁) ≤ e*((c₀+w₀)+(c₁+w₁))) :
    (D-2*e)*((c₀+w₀)+(c₁+w₁)) ≤ D*(d₀+d₁) := by
  have total : (c₀+w₀)+(c₁+w₁) ≤ (w₀+w₁)+(w₀+w₁)+(d₀+d₁) := by omega
  have h := Nat.mul_le_mul_left D total
  rw [Nat.mul_add D (_+_) (d₀+d₁),Nat.mul_add D (w₀+w₁) (w₀+w₁)] at h
  rw [Nat.sub_mul,Nat.mul_assoc 2]
  omega

/-- A fixed reassignment of customers that preserves eligibility for
every independent choice of the hidden controls fixes every path.
The argument permits any number of windows and uses no bijectivity. -/
theorem no_blind_transfer {I : Type} [DecidableEq I] (x : I → Bool) (z : I → Seed)
    (dest : I → I)
    (safe : ∀ y : I → Bool, ∀ i : I,
      admitted false (basis (x (dest i)) (y (dest i)) false) (old (x i) (y i) (z i))) :
    ∀ i, dest i = i := by
  intro i
  let y (j : I) := decide (j = i)
  have h := (unique_head (basis (x (dest i)) (y (dest i)) false)
    (basis (x i) (y i) false) _ (safe y i) (passes _ (z i))).2
  simpa [basis,y] using h

/-- Universal recovery of a member's carrier requires distinguishable
records of y. The common y bit itself suffices for the entire block. -/
theorem record_needed {R : Type} (x : Bool) (z : Seed)
    (record : Bool → R) (read : R → Bool)
    (ok : ∀ y, read (record y) = (old x y z).c) :
    record false ≠ record true := by
  intro h
  have e := congrArg read h
  rw [ok,ok] at e
  simp [old] at e

def privateBits (w : Body) : Seed := (w.a,w.v)

theorem fragment_decode (x y : Bool) (zs : List Seed) :
    ((zs.map (old x y)).map privateBits).map (old x y) = zs.map (old x y) := by
  simp [List.map_map,Function.comp_def,privateBits,old]

theorem fragment_injective (x y y' : Bool) (z z' : Seed) (zs zs' : List Seed)
    (eq : (z::zs).map (old x y) = (z'::zs').map (old x y')) :
    y = y' ∧ z::zs = z'::zs' := by
  constructor
  · have h := (List.cons.inj eq).1
    simp [old] at h
    exact h.2.2.1
  · have h := congrArg (List.map privateBits) eq
    simpa [List.map_map,Function.comp_def,privateBits,old,Prod.ext_iff] using h


/-- The finite domain of independent private data for r customers. -/
def seeds : Nat → List (List Seed)
  | 0 => [[]]
  | r+1 => ([(false,false),(false,true),(true,false),(true,true)] : List Seed).flatMap
      fun z => (seeds r).map (z :: ·)

theorem seeds_count (r : Nat) : (seeds r).length = 4^r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [seeds,ih,Nat.pow_succ]
    omega

theorem seeds_spec (r : Nat) (zs : List Seed) : zs ∈ seeds r ↔ zs.length = r := by
  induction r generalizing zs with
  | zero => simp [seeds]
  | succ r ih =>
    rw [seeds,List.mem_flatMap]
    constructor
    · rintro ⟨a,_,h⟩
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
      simp [(ih l).mp hl]
    · cases zs with
      | nil => simp
      | cons z zs =>
        intro eq
        refine ⟨z,?_,List.mem_map.mpr ⟨zs,(ih _).mpr (by simpa using eq),rfl⟩⟩
        rcases z with ⟨a,b⟩
        cases a <;> cases b <;> decide

theorem seeds_distinct (r : Nat) : (seeds r).Nodup := by
  induction r with
  | zero => simp [seeds]
  | succ r ih =>
    rw [seeds]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      exact List.Pairwise.map _ (fun i j h e => h (List.cons.inj e).2) ih
    · have nd : ([(false,false),(false,true),(true,false),(true,true)] : List Seed).Nodup :=
        by decide
      apply nd.imp
      intro a b ne i hi j hj eq
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hj
      exact ne (List.cons.inj eq).1

/-- Enumerate legal original fragments at fixed x, allowing either y. -/
def fragments (x : Bool) (r : Nat) :=
  (seeds r).map (List.map (old x false)) ++ (seeds r).map (List.map (old x true))

theorem fragments_size (x : Bool) (r : Nat) :
    (fragments x r).length = 2 * 4^r := by
  simp [fragments,seeds_count,Nat.two_mul]

theorem fragments_distinct (x : Bool) (r : Nat) (pos : 0 < r) :
    (fragments x r).Nodup := by
  have clean (y : Bool) : ((seeds r).map (List.map (old x y))).Nodup := by
    apply List.Pairwise.map _ _ (seeds_distinct r)
    intro i j h e
    apply h
    have k := congrArg (List.map privateBits) e
    simpa [List.map_map,Function.comp_def,privateBits,old,Prod.ext_iff] using k
  apply List.pairwise_append.mpr
  refine ⟨clean _,clean _,?_⟩
  intro i hi j hj eq
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
  have a := (seeds_spec _ _).mp hu
  have b := (seeds_spec _ _).mp hv
  cases u with
  | nil => simp at a; omega
  | cons z zs =>
    cases v with
    | nil => simp at b; omega
    | cons w ws => exact Bool.false_ne_true (fragment_injective _ _ _ _ _ _ _ eq).1

/-- Exact local decoding of the old words needs 2·4^r states for
every r > 0. The decoder and code need only work on legal inputs. -/
theorem fragment_capacity {R : Type} [DecidableEq R] (x : Bool) (r : Nat) (pos : 0 < r)
    (states : List R) (code : List Body → R) (read : R → List Body)
    (lands : ∀ w ∈ fragments x r, code w ∈ states)
    (exactRead : ∀ w ∈ fragments x r, read (code w) = w) :
    2 * 4^r ≤ states.length := by
  rw [← fragments_size x r]
  have nd : ((fragments x r).map code).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (fragments_distinct x r pos)
    intro i j hi hj ne eq
    exact ne ((exactRead i hi).symm.trans ((congrArg read eq).trans (exactRead j hj)))
  have h := count_subset _ states nd (by
    intro t ht
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
    exact lands _ hw)
  rwa [List.length_map] at h

/-! ## The modified, four-mode port
There is still one two-coordinate port per extension. A terminal node
reports the two test results. When that node gains a successor, only
the successful label is eligible, so its second coordinate is free.
-/

abbrev Label := Bool × Bool

def rotate (y : Bool) (m : Label) : Label := (m.1,m.2 ^^ y)

theorem rotate_back (y : Bool) (m : Label) : rotate y (rotate y m) = m := by
  simp [rotate,Bool.xor_assoc]

def terminal (x : Bool) (t : Body) : Label := (t.a ^^ t.b,x ^^ t.c)

theorem continuing (p w : Body) :
    admitted false p w ↔ terminal p.c (extend p w).2 = (false,false) := by
  rw [admitted,port_test]
  simp [terminal]
  exact fun _ => eq_comm

structure Node where
  body : Body
  label : Label
  deriving DecidableEq, Repr

structure Frame where
  firstV : Bool
  nodes : List Node
  deriving DecidableEq, Repr

def used (y : Bool) (ns : List Node) :=
  if ns.isEmpty then (false,false) else rotate y (false,false)

def push (x y : Bool) (z : Seed) (f : Frame) : Frame :=
  ⟨z.2,⟨basis x f.firstV z.1,used y f.nodes⟩ :: f.nodes⟩

def lastTry (x y : Bool) : Option Body → Frame
  | none => ⟨y,[]⟩
  | some w =>
    let t := (extend (basis x y false) w).2
    ⟨w.v,[⟨t, terminal x t⟩]⟩

/-- Continuing prefix followed optionally by one unrestricted attempt.
The mode explicitly identifies the two test results at the last site. -/
def load (x y : Bool) (zs : List Seed) (last : Option Body) : Frame :=
  zs.foldr (push x y) (lastTry x y last)

theorem load_cons (x y : Bool) (z : Seed) (zs : List Seed) (last : Option Body) :
    load x y (z :: zs) last = push x y z (load x y zs last) := rfl

theorem sizes (x y : Bool) (zs : List Seed) (last : Option Body) :
    (load x y zs last).nodes.length = zs.length + last.toList.length := by
  induction zs with
  | nil => cases last <;> rfl
  | cons z zs ih => simp [load_cons,push,ih,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

/-- The former tip may recruit only in mode 00. The incoming
customer is unrestricted. A failed response remains a terminal node. -/
def recruit (n : Node) (w : Body) : Option (Node × Node) :=
  if n.label = (false,false) then
    let (p,t) := extend n.body w
    some (⟨p,rotate n.body.v n.label⟩,⟨t,terminal p.c t⟩)
  else none

def withdraw (n t : Node) : Node × Body :=
  let (p,w) := retract n.body t.body
  (⟨p,rotate p.v n.label⟩,w)

theorem withdraw_recruit (n : Node) (w : Body) (a b : Node)
    (h : recruit n w = some (a,b)) : withdraw a b = (n,w) := by
  unfold recruit at h
  split at h
  · cases n with
    | mk q mode =>
      simp only [Option.some.injEq,Prod.mk.injEq] at h
      rw [← h.1,← h.2]
      simp [withdraw,retract_extend,rotate_back]
  · contradiction

theorem stop_failure (n : Node) (w : Body) (bad : n.label ≠ (false,false)) :
    recruit n w = none := ite_eq_right bad

/-- A last-step extension at a successful tip gives precisely the
frame used in interior edits, including all failed terminal outcomes. -/
theorem loaded_attempt (x y : Bool) (z : Seed) (w : Body) :
    let tip : Node := ⟨basis x y z.1,(false,false)⟩
    (recruit tip w).map (fun ab => Frame.mk z.2 [ab.1,ab.2]) =
      some (load x y [z] (some w)) := rfl

def plain (p : Body) (f : Frame) := {p with v := f.firstV} :: f.nodes.map Node.body

/-- Erasing port labels gives exactly the original LVIII data, including
the possible terminal failure. -/
theorem projection (p : Body) (zs : List Seed) (last : Option Body) :
    plain p (load p.c p.v zs last) =
      grow p (zs.map (old p.c p.v) ++ last.toList) := by
  induction zs generalizing p with
  | nil => cases last <;> rfl
  | cons z zs ih =>
    rw [List.map_cons,List.cons_append,grow,attached]
    have eq := ih (basis p.c p.v z.1)
    simp only [basis] at eq ⊢
    rw [← eq]
    rfl

def nextY (f : Frame) : Option Bool :=
  match f.nodes with
  | [] => none
  | [n] => some n.body.v
  | n :: _ :: _ => some n.label.2

theorem push_read (x y : Bool) (z : Seed) (f : Frame)
    (hy : f.nodes = [] → f.firstV = y) :
    nextY (push x y z f) = some y := by
  rcases f with ⟨v,ns⟩
  cases ns with
  | nil => exact congrArg some (hy rfl)
  | cons a as => cases y <;> rfl

theorem empty_v (x y : Bool) (zs : List Seed) (last : Option Body)
    (h : (load x y zs last).nodes = []) : (load x y zs last).firstV = y := by
  cases zs <;> cases last <;> first | rfl | contradiction | simp [load,push,lastTry] at h

theorem gap_read (x y : Bool) (zs : List Seed) (last : Option Body)
    (ne : (load x y zs last).nodes ≠ []) :
    nextY (load x y zs last) = some y := by
  cases zs with
  | nil => cases last with
    | none => exact False.elim (ne rfl)
    | some w => rfl
  | cons z zs => exact push_read x y z _ (empty_v _ _ _ _)

/-- Eject the first customer, with a local successor required. The
departing body carries its incoming four bits and no marker. -/
def eject (x : Bool) (f : Frame) : Option (Body × Frame) :=
  match f.nodes with
  | n :: b :: bs =>
    some (old x n.label.2 (n.body.a,f.firstV),⟨n.body.v,b :: bs⟩)
  | _ => none

/-- Insertion has no y argument. A preexisting successor and the
candidate's local eligibility are both required. -/
def insert (x : Bool) (w : Body) (f : Frame) : Option (Unit × Frame) := do
  let y ← nextY f
  if w = old x y (w.a,w.v) then
    some ((),push x y (w.a,w.v) f)
  else none

theorem eject_here (x y : Bool) (z : Seed) (f : Frame) (ne : f.nodes ≠ []) :
    eject x (push x y z f) = some (old x y z,f) := by
  rcases f with ⟨v,ns⟩
  cases ns with
  | nil => exact False.elim (ne rfl)
  | cons a as => cases y <;> rfl

theorem insert_here (x y : Bool) (z : Seed) (f : Frame) (h : nextY f = some y) :
    insert x (old x y z) f = some ((),push x y z f) := by
  simp [insert,h,old]

theorem reject_wrong (x y : Bool) (w : Body) (f : Frame) (h : nextY f = some y)
    (bad : ¬ admitted false (basis x y false) w) : insert x w f = none := by
  rw [character] at bad
  simp only [basis] at bad
  simp [insert,h,Ne.symm bad]

/-- Lift an edit through an untouched prefix. Only the predecessor's v
may change when the edit returns. This recursion indexes the chosen gap.
It does not transport y from the founder to the selected customers. -/
def under {α : Type} (op : Frame → Option (α × Frame)) : Nat → Frame → Option (α × Frame)
  | 0,f => op f
  | _+1, ⟨_,[]⟩ => none
  | i+1, ⟨v,n::ns⟩ => do
    let (a,g) ← under op i ⟨n.body.v,ns⟩
    let w := {n.body with v := g.firstV}
    some (a,⟨v,{n with body := w} :: g.nodes⟩)


theorem under_push {α : Type} {op : Frame → Option (α × Frame)} {i : Nat}
    {a : α} {f g : Frame} (x y : Bool) (z : Seed) (h : under op i f = some (a,g))
    (nf : f.nodes ≠ []) (ng : g.nodes ≠ []) :
    under op (i+1) (push x y z f) = some (a,push x y z g) := by
  have label : used y f.nodes = used y g.nodes := by simp [used,nf,ng]
  simp only [push,under,basis,h,label]
  rfl

theorem larger (x y : Bool) (zs : List Seed) (last : Option Body)
    (ne : (load x y zs last).nodes ≠ []) (pre : List Seed) :
    (load x y (pre ++ zs) last).nodes ≠ [] := by
  cases pre with
  | nil => exact ne
  | cons z ps => simp [load_cons,push]

theorem under_prefix {α : Type} (op : Frame → Option (α × Frame)) (a : α)
    (x y : Bool) (us vs : List Seed) (last : Option Body)
    (h : op (load x y us last) = some (a,load x y vs last))
    (nu : (load x y us last).nodes ≠ []) (nv : (load x y vs last).nodes ≠ [])
    (pre : List Seed) :
    under op pre.length (load x y (pre ++ us) last) =
      some (a,load x y (pre ++ vs) last) := by
  induction pre with
  | nil => exact h
  | cons z ps ih =>
    exact under_push x y z ih (larger _ _ _ _ nu ps) (larger _ _ _ _ nv ps)

/-- An arbitrary interior deletion returns the original word and the
entire state that would have arisen without that word. The inverse uses
the next node's label or v and checks the candidate at the same gap. -/
theorem gap_equivalence (x y : Bool) (pre : List Seed) (z : Seed)
    (post : List Seed) (last : Option Body) (ne : (load x y post last).nodes ≠ []) :
    let whole := load x y (pre ++ z :: post) last
    let less := load x y (pre ++ post) last
    under (eject x) pre.length whole = some (old x y z,less) ∧
    under (insert x (old x y z)) pre.length less = some ((),whole) := by
  have nz : (load x y (z::post) last).nodes ≠ [] := by simp [load_cons,push]
  exact ⟨under_prefix _ _ _ _ _ _ _ (eject_here x y z _ ne) nz ne pre,
    under_prefix _ _ _ _ _ _ _ (insert_here x y z _ (gap_read _ _ _ _ ne)) ne nz pre⟩

/-- Swap the two customers after p. Rotate their displaced cells
and preserve the label at each position. No label supplies a control. -/
def exchange (f : Frame) : Option (Unit × Frame) :=
  match f.nodes with
  | a :: b :: rest =>
    let j := {b.body with v := f.firstV}
    let i := {a.body with v := b.body.v}
    some ((),⟨a.body.v,⟨j,a.label⟩ :: ⟨i,b.label⟩ :: rest⟩)
  | _ => none

theorem swap_here (x y : Bool) (i j : Seed) (f : Frame) :
    exchange (push x y i (push x y j f)) = some ((),push x y j (push x y i f)) := rfl

theorem swap_anywhere (x y : Bool) (pre : List Seed) (i j : Seed)
    (post : List Seed) (last : Option Body) :
    under exchange pre.length (load x y (pre ++ i :: j :: post) last) =
      some ((),load x y (pre ++ j :: i :: post) last) := by
  apply under_prefix
  · exact swap_here _ _ _ _ _
  · simp [load_cons,push]
  · simp [load_cons,push]

theorem retreat_swap (f g : Frame) (h : exchange f = some ((),g)) :
    exchange g = some ((),f) := by
  rcases f with ⟨v,ns⟩
  match ns with
  | [] | [_] => contradiction
  | a :: b :: bs =>
    simp only [exchange,Option.some.injEq,Prod.mk.injEq] at h
    rw [← h.2]
    rfl

/-- The same motion still works when every port is hidden. -/
def forget (f : Frame) : Frame :=
  ⟨f.firstV,f.nodes.map (fun n => ⟨n.body,(false,false)⟩)⟩

theorem blind_swap (f g : Frame) (h : exchange f = some ((),g)) :
    exchange (forget f) = some ((),forget g) := by
  rcases f with ⟨v,ns⟩
  match ns with
  | [] | [_] => contradiction
  | a :: b :: bs =>
    simp only [exchange,Option.some.injEq,Prod.mk.injEq] at h
    rw [← h.2]
    rfl

/-- Replacement trades an anchor for a free body of matching carrier.
Each keeps its original word. Availability of a partner is separate. -/
def trade (anchor free : Body) :=
  if anchor.c = free.c then (free,anchor) else (anchor,free)

theorem trade_back (a b : Body) : trade (trade a b).1 (trade a b).2 = (a,b) := by
  by_cases h : a.c = b.c
  · simp [trade,h]
  · simp [trade,h]

end CutRecovery
