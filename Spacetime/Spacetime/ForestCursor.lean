module

public import Std

@[expose] public section

/-!
A reversible preorder cursor. Forest α is a list of ordered trees written with
the first-child / next-sibling representation. A payload α may itself include
incident modes, body data and edge annotations. No equality test on α occurs.
The output linked list is stored newest first. Its reverse is the visible word.
-/

namespace ForestCursor
universe u
variable {α : Type u}

inductive Forest (α : Type u) where
  | empty
  | node (a : α) (kids tail : Forest α)

open Forest

/-- Number of pending roots, ignoring their descendants. -/
def roots : Forest α → Nat
  | empty => 0
  | node _ _ r => roots r + 1

/-- Total number of nodes. Used by the proof, never by the local transition. -/
def mass : Forest α → Nat
  | empty => 0
  | node _ k r => mass k + mass r + 1

/-- Splice one root list in front of another. -/
def splice : Forest α → Forest α → Forest α
  | empty, t => t
  | node a k r, t => node a k (splice r t)

@[simp] theorem splice_empty (f : Forest α) : splice f empty = f := by
  induction f with
  | empty => rfl
  | node a k r _ ih => simp [splice, ih]

@[simp] theorem roots_splice (f g : Forest α) :
    roots (splice f g) = roots f + roots g := by
  induction f with
  | empty => simp [splice, roots]
  | node a k r _ ih => simp [splice, roots, ih]; omega

@[simp] theorem mass_splice (f g : Forest α) :
    mass (splice f g) = mass f + mass g := by
  induction f with
  | empty => simp [splice, mass]
  | node a k r _ ih => simp [splice, mass, ih]; omega

/-- Detach exactly the first d roots. The subtrees of those roots are not traversed. -/
def cut : Nat → Forest α → Option (Forest α × Forest α)
  | 0, f => some (empty, f)
  | _ + 1, empty => none
  | d + 1, node a k r => (cut d r).map fun p => (node a k p.1, p.2)

@[simp] theorem cut_splice (k r : Forest α) :
    cut (roots k) (splice k r) = some (k, r) := by
  induction k with
  | empty => rfl
  | node a b c _ ih => simp [roots, splice, cut, ih]

theorem cut_exact (d : Nat) (f k r : Forest α) :
    cut d f = some (k, r) ↔ roots k = d ∧ splice k r = f := by
  constructor
  · induction d generalizing f k r with
    | zero =>
      simp only [cut, Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
    | succ n ih =>
      cases f with
      | empty => simp [cut]
      | node a b c =>
        cases h : cut n c with
        | none => simp [cut,h]
        | some p =>
          rcases p with ⟨x,y⟩
          obtain ⟨hu,hv⟩ := ih c x y h
          simp only [cut,h,Option.map_some,Option.some.injEq,Prod.mk.injEq]
          rintro ⟨rfl,rfl⟩
          simp [roots,splice,hu,hv]
  · rintro ⟨rfl,rfl⟩
    exact cut_splice _ _

abbrev Token (α : Type u) := α × Nat

/-- Specification only. The step never computes the whole word. -/
def code : Forest α → List (Token α)
  | empty => []
  | node a k r => (a, roots k) :: (code k ++ code r)

@[simp] theorem length_code (f : Forest α) : (code f).length = mass f := by
  induction f with
  | empty => rfl
  | node a k r hk hr => simp [code,mass,hk,hr]

@[simp] theorem code_splice (k r : Forest α) :
    code (splice k r) = code k ++ code r := by
  induction k with
  | empty => rfl
  | node a b c _ ih => simp [code, splice, ih]

structure Cursor (α : Type u) where
  waiting : Forest α
  newest : List (Token α)

/-- Pop one root, splice its children, push its payload and arity. -/
def step : Cursor α → Option (Cursor α)
  | ⟨empty, _⟩ => none
  | ⟨node a k r, z⟩ => some ⟨splice k r, (a, roots k) :: z⟩

/-- Pop one token, fold precisely that many pending trees into one root. -/
def undo : Cursor α → Option (Cursor α)
  | ⟨_, []⟩ => none
  | ⟨f, (a,d) :: z⟩ => (cut d f).map fun p => ⟨node a p.1 p.2, z⟩

/-- Exact inverse including both directions and every malformed-state case. -/
theorem step_iff_undo (c c' : Cursor α) :
    step c = some c' ↔ undo c' = some c := by
  constructor
  · rcases c with ⟨f,z⟩
    cases f with
    | empty => simp [step]
    | node a k r =>
      intro h
      cases Option.some.inj h
      simp [undo]
  · rcases c' with ⟨f,z⟩
    cases z with
    | nil => simp [undo]
    | cons t v =>
      obtain ⟨a,d⟩ := t
      cases h : cut d f with
      | none => simp [undo,h]
      | some p =>
        obtain ⟨k,r⟩ := p
        obtain ⟨dEq,fEq⟩ := (cut_exact d f k r).mp h
        simp only [undo,h,Option.map_some,Option.some.injEq]
        intro hc
        subst c
        simp [step,dEq,fEq]

/-- A reversible edge always consumes one actual pending node. -/
theorem step_mass {c c' : Cursor α} (h : step c = some c') :
    mass c.waiting = mass c'.waiting + 1 := by
  rcases c with ⟨f,z⟩
  cases f with
  | empty => simp [step] at h
  | node a k r =>
    cases Option.some.inj h
    simp [mass]

def word (c : Cursor α) : List (Token α) := c.newest.reverse ++ code c.waiting
def offset (c : Cursor α) : Nat := c.newest.length

theorem step_reading {c c' : Cursor α} (h : step c = some c') :
    word c' = word c ∧ offset c' = offset c + 1 := by
  rcases c with ⟨f,z⟩
  cases f with
  | empty => simp [step] at h
  | node a k r =>
    cases Option.some.inj h
    simp [word,offset,code]

/-- Finite iteration for statements about a walk, not an instruction counter. -/
def advance {β : Type u} (move : β → Option β) : Nat → β → Option β
  | 0, c => some c
  | n+1, c => (move c).bind (advance move n)

theorem advance_last {β : Type u} (move : β → Option β) (n : Nat) (c : β) :
    advance move (n+1) c = (advance move n c).bind move := by
  induction n generalizing c with
  | zero => simp [advance]
  | succ n ih =>
    simp only [advance]
    cases h : move c with
    | none => rfl
    | some d => exact ih d

theorem advance_iff (n : Nat) (c d : Cursor α) :
    advance step n c = some d ↔ advance undo n d = some c := by
  induction n generalizing c d with
  | zero => simp [advance,eq_comm]
  | succ n ih =>
    rw [advance, advance_last undo n d]
    cases hf : step c <;> cases hb : advance undo n d <;>
      simp [← step_iff_undo, ih, hf, hb, eq_comm]

theorem traverse (f : Forest α) (z : List (Token α)) :
    advance step (mass f) ⟨f,z⟩ = some ⟨empty, (code f).reverse ++ z⟩ := by
  generalize hn : mass f = n
  induction n generalizing f z with
  | zero =>
    cases f with
    | empty => simp [advance,code]
    | node a k r => simp [mass] at hn
  | succ n ih =>
    cases f with
    | empty => simp [mass] at hn
    | node a k r =>
      simp only [mass, Nat.succ.injEq] at hn
      have hkr : mass (splice k r) = n := by simpa using hn
      simp only [advance,step,Option.bind_some]
      rw [ih (splice k r) _ hkr]
      simp [code]

theorem traverse_return (f : Forest α) (z : List (Token α)) :
    advance undo (mass f) ⟨empty, (code f).reverse ++ z⟩ = some ⟨f,z⟩ :=
  (advance_iff _ _ _).mp (traverse _ _)

theorem no_overshoot (f : Forest α) (z : List (Token α)) :
    advance step (mass f+1) ⟨f,z⟩ = none := by
  rw [advance_last, traverse]
  rfl

theorem reading_after (n : Nat) (c d : Cursor α)
    (h : advance step n c = some d) :
    word d = word c ∧ offset d = offset c + n := by
  induction n generalizing c with
  | zero =>
    cases Option.some.inj h
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases hm : step c with
    | none => simp [advance,hm] at h
    | some b =>
      simp [advance,hm] at h
      obtain ⟨w,j⟩ := step_reading hm
      obtain ⟨v,k⟩ := ih b h
      exact ⟨v.trans w,by omega⟩

/-- A successful full decode is necessary and sufficient for a word to be the
preorder encoding of that exact forest. There is no assumed validity predicate. -/
theorem decode_iff (w : List (Token α)) (f : Forest α) :
    advance undo w.length ⟨empty,w.reverse⟩ = some ⟨f,[]⟩ ↔ code f = w := by
  constructor
  · intro h
    have hw := (reading_after _ _ _ ((advance_iff _ _ _).mpr h)).1
    simpa [word,code] using hw.symm
  · rintro rfl
    simpa using traverse_return f []

theorem code_injective {f g : Forest α} (h : code f = code g) : f = g := by
  have hf := (decode_iff _ f).mpr h
  have hg := (decode_iff _ g).mpr rfl
  have ht := Option.some.inj (hf.symm.trans hg)
  exact congrArg Cursor.waiting ht

theorem reading_injective {c d : Cursor α} (hw : word c = word d)
    (hi : offset c = offset d) : c = d := by
  obtain ⟨f,z⟩ := c
  obtain ⟨g,t⟩ := d
  have hl : z.reverse.length = t.reverse.length := by simpa [offset] using hi
  obtain ⟨hr,hc⟩ := List.append_inj hw hl
  have hz : z = t := by simpa using congrArg List.reverse hr
  have hg : f = g := code_injective hc
  rw [hg,hz]


def start (f : Forest α) : Cursor α := ⟨f,[]⟩

theorem offset_bound (c : Cursor α) : offset c ≤ (word c).length := by
  simp [word,offset]

theorem exists_prefix (n : Nat) (c : Cursor α) (h : n ≤ mass c.waiting) :
    ∃ d, advance step n c = some d := by
  induction n generalizing c with
  | zero => exact ⟨c, rfl⟩
  | succ n ih =>
    obtain ⟨p,z⟩ := c
    cases p with
    | empty => simp [mass] at h
    | node a k r =>
      simp [mass] at h
      exact ih ⟨splice k r,(a,roots k)::z⟩ (by simpa using h)

/-- Every legal prefix of the linked forest actually occurs, and *every*
state carrying the same conserved word is at the indicated visit number. -/
theorem run_iff (f : Forest α) (n : Nat) (c : Cursor α) :
    advance step n (start f) = some c ↔ word c = code f ∧ offset c = n := by
  constructor
  · intro h
    simpa [start,word,offset] using reading_after n (start f) c h
  · rintro ⟨hw,hn⟩
    have hl : n ≤ mass f := by simpa [hw,hn] using offset_bound c
    obtain ⟨d,hd⟩ := exists_prefix n (start f) hl
    obtain ⟨vw,vn⟩ := reading_after n _ _ hd
    have he : d = c := reading_injective
      (vw.trans (by simpa [word,start] using hw.symm))
      (vn.trans (by simpa [offset,start] using hn.symm))
    exact hd.trans (congrArg some he)

/-- The traversable positions are the whole closed interval, one state each. -/
theorem interval (f : Forest α) (n : Nat) :
    (∃ c, (word c = code f ∧ offset c = n) ∧
      ∀ d, (word d = code f ∧ offset d = n) → d = c) ↔ n ≤ mass f := by
  constructor
  · rintro ⟨c,⟨hw,hi⟩,_⟩
    simpa [hw,hi] using offset_bound c
  · intro h
    obtain ⟨c,hc⟩ := exists_prefix n (start f) h
    obtain ⟨hw,hi⟩ := (run_iff f n c).mp hc
    refine ⟨c,⟨hw,hi⟩,?_⟩
    rintro d ⟨hw',hi'⟩
    exact reading_injective (hw'.trans hw.symm) (hi'.trans hi.symm)

/-- A proposed forward edge can be tested from the two abstract readings
alone. It exists exactly for adjacent offsets of one word. -/
theorem edge_iff (c d : Cursor α) :
    step c = some d ↔ word d = word c ∧ offset d = offset c + 1 := by
  constructor
  · exact step_reading
  · rintro ⟨hw,hi⟩
    have ht : 1 ≤ mass c.waiting := by
      have h := offset_bound d
      rw [hw,hi] at h
      simpa [offset,word] using h
    obtain ⟨b,hb⟩ := exists_prefix 1 c ht
    have he : step c = some b := by simpa [advance] using hb
    obtain ⟨bw,bi⟩ := step_reading he
    exact he.trans (congrArg some (reading_injective (bw.trans hw.symm) (bi.trans hi.symm)))

theorem undo_edge_iff (c d : Cursor α) :
    undo c = some d ↔ word d = word c ∧ offset d + 1 = offset c := by
  rw [← step_iff_undo,edge_iff]
  exact ⟨fun h => ⟨h.1.symm,h.2.symm⟩, fun h => ⟨h.1.symm,h.2.symm⟩⟩

/-- A path may backtrack arbitrarily. All route observations still depend
only on net displacement. -/
inductive Walk : Cursor α → Cursor α → Nat → Nat → Prop where
  | stay (c) : Walk c c 0 0
  | out {a b c p q} : Walk a b p q → step b = some c → Walk a c (p+1) q
  | back {a b c p q} : Walk a b p q → undo b = some c → Walk a c p (q+1)

theorem walk_reading {c d : Cursor α} {p q : Nat} (h : Walk c d p q) :
    word d = word c ∧ offset d + q = offset c + p := by
  induction h with
  | stay => exact ⟨rfl,rfl⟩
  | out _ e ih =>
    obtain ⟨hw,hi⟩ := (edge_iff _ _).mp e
    obtain ⟨hw',hi'⟩ := ih
    exact ⟨hw.trans hw',by omega⟩
  | back _ e ih =>
    obtain ⟨hw,hi⟩ := (undo_edge_iff _ _).mp e
    obtain ⟨hw',hi'⟩ := ih
    exact ⟨hw.trans hw',by omega⟩

theorem no_holonomy {c d e : Cursor α} {p q u v : Nat}
    (h : Walk c d p q) (g : Walk c e u v) (bal : p + v = u + q) : d = e := by
  obtain ⟨hw,hi⟩ := walk_reading h
  obtain ⟨hw',hi'⟩ := walk_reading g
  exact reading_injective (hw.trans hw'.symm) (by omega)

theorem exact_return {c d : Cursor α} {p : Nat} (h : Walk c d p p) : d = c := by
  exact no_holonomy h (Walk.stay c) (by omega)


/-! An independent validity check. Scan arities from the right, count the
pending roots and replace the next d by one. This counter is a specification,
not a physical field of the cursor. -/

def check : List (Token α) → Option Nat
  | [] => some 0
  | (_,d)::xs => (check xs).bind fun m =>
      if d ≤ m then some (m-d+1) else none

theorem cut_exists (d : Nat) (f : Forest α) (h : d ≤ roots f) :
    ∃ k r, cut d f = some (k,r) := by
  induction d generalizing f with
  | zero => exact ⟨empty,f,rfl⟩
  | succ d ih =>
    cases f with
    | empty => simp [roots] at h
    | node a b c =>
      simp [roots] at h
      obtain ⟨k,r,hk⟩ := ih c h
      exact ⟨node a b k,r,by simp [cut,hk]⟩

theorem check_code (f : Forest α) : check (code f) = some (roots f) := by
  generalize hn : mass f = n
  induction n generalizing f with
  | zero =>
    cases f with
    | empty => rfl
    | node a k r => simp [mass] at hn
  | succ n ih =>
    cases f with
    | empty => simp [mass] at hn
    | node a k r =>
      simp [mass] at hn
      have hs := ih (splice k r) (by simpa using hn)
      rw [code_splice,roots_splice] at hs
      simp [code,check,hs,roots]

theorem check_iff (w : List (Token α)) (d : Nat) :
    check w = some d ↔ ∃ f, code f = w ∧ roots f = d := by
  constructor
  · induction w generalizing d with
    | nil =>
      simp [check]
      rintro rfl
      exact ⟨empty,rfl,rfl⟩
    | cons t w ih =>
      obtain ⟨a,k⟩ := t
      cases h : check w with
      | none => simp [check,h]
      | some m =>
        by_cases hm : k ≤ m
        · simp only [check,h,Option.bind_some,hm,↓reduceIte,Option.some.injEq]
          rintro rfl
          obtain ⟨f,hf,hr⟩ := ih m h
          obtain ⟨s,r,hcut⟩ := cut_exists k f (hr ▸ hm)
          obtain ⟨hs,he⟩ := (cut_exact _ _ _ _).mp hcut
          rw [← he,code_splice] at hf
          rw [← he,roots_splice] at hr
          refine ⟨node a s r, ?_, ?_⟩
          · simp [code,hs,hf]
          · simp only [roots]
            omega
        · simp [check,h,hm]
  · rintro ⟨f,rfl,rfl⟩
    exact check_code _

theorem check_single (w : List (Token α)) :
    check w = some 1 ↔ ∃ a k, code (node a k empty) = w := by
  rw [check_iff]
  constructor
  · rintro ⟨f,hf,h⟩
    cases f with
    | empty => simp [roots] at h
    | node a k r =>
      cases r with
      | empty => exact ⟨a,k,hf⟩
      | node b c d => simp [roots] at h
  · rintro ⟨a,k,h⟩
    exact ⟨node a k empty,h,rfl⟩

theorem check_agrees_with_decode (w : List (Token α)) (d : Nat) :
    check w = some d ↔ ∃ f, advance undo w.length ⟨empty,w.reverse⟩ = some ⟨f,[]⟩
      ∧ roots f = d := by
  simp only [check_iff,decode_iff]


/-! Bounded locality of the stored arities, with no global legality check. -/

def bounded (b : Nat) : Forest α → Prop
  | empty => True
  | node _ k r => roots k ≤ b ∧ bounded b k ∧ bounded b r

theorem bounded_iff (b : Nat) (f : Forest α) :
    bounded b f ↔ ∀ t ∈ code f, t.2 ≤ b := by
  induction f with
  | empty => simp [bounded,code]
  | node a k r hk hr =>
    simp only [bounded,hk,hr,code,List.forall_mem_cons,List.mem_append]
    constructor
    · rintro ⟨h0,h1,h2⟩
      exact ⟨h0,fun t h => h.elim (h1 t) (h2 t)⟩
    · rintro ⟨h0,h⟩
      exact ⟨h0,fun t ht => h t (.inl ht),fun t ht => h t (.inr ht)⟩

theorem local_bounds {b : Nat} {f : Forest α} {c : Cursor α}
    (h : bounded b f) (hw : word c = code f) :
    bounded b c.waiting ∧ ∀ t ∈ c.newest, t.2 ≤ b := by
  rw [bounded_iff,← hw,word] at h
  constructor
  · rw [bounded_iff]
    exact fun t ht => h t (List.mem_append_right _ ht)
  · exact fun t ht => h t (List.mem_append_left _ (List.mem_reverse.mpr ht))

/-- A visit, including its exact inverse operation, only scans one bounded
root list. Neither subtrees nor the remaining pending tail are scanned. -/
theorem bounded_visit {b : Nat} {f : Forest α} {c d : Cursor α}
    (h : bounded b f) (hw : word c = code f) (he : step c = some d) :
    ∃ a k r, c.waiting = node a k r ∧ roots k ≤ b ∧
      d = ⟨splice k r,(a,roots k)::c.newest⟩ ∧
      cut (roots k) d.waiting = some (k,r) := by
  have hc := (local_bounds h hw).1
  obtain ⟨p,z⟩ := c
  cases p with
  | empty => simp [step] at he
  | node a k r =>
    cases Option.some.inj he
    exact ⟨a,k,r,rfl,hc.1,rfl,cut_splice _ _⟩

/-- End tests use the emptiness of the pending and emitted lists. -/
theorem stops {f : Forest α} {c : Cursor α} (hw : word c = code f) :
    (step c = none ↔ offset c = mass f) ∧
    (undo c = none ↔ offset c = 0) := by
  constructor
  · have hlen := congrArg List.length hw
    obtain ⟨p,z⟩ := c
    cases p with
    | empty => simpa [step,offset,word,mass] using hlen
    | node a k r =>
      simp [step,offset]
      simp [word,mass] at hlen
      omega
  · constructor
    · intro hnone
      apply Classical.byContradiction
      intro hn
      have hle : offset c - 1 ≤ mass f := by
        have hb := offset_bound c
        rw [hw,length_code] at hb
        omega
      obtain ⟨d,⟨hwd,hid⟩,_⟩ := (interval f _).mpr hle
      have hd : undo c = some d := (undo_edge_iff c d).mpr
        ⟨hwd.trans hw.symm,by omega⟩
      simp [hnone] at hd
    · obtain ⟨p,z⟩ := c
      cases z <;> simp [offset,undo]

/-- The stored degrees sum to the exact edge budget, even on forests. -/
theorem arity_total (f : Forest α) :
    ((code f).map Prod.snd).sum + roots f = mass f := by
  induction f with
  | empty => rfl
  | node a k r hk hr =>
    simp [code,roots,mass]
    omega

/-! Arbitrary payload maps. They need not preserve distinctions or have inverses. -/

variable {β : Type u}

def relabel (g : α → β) : Forest α → Forest β
  | empty => empty
  | node a k r => node (g a) (relabel g k) (relabel g r)

def labels (g : α → β) (c : Cursor α) : Cursor β :=
  ⟨relabel g c.waiting, c.newest.map fun t => (g t.1,t.2)⟩

@[simp] theorem roots_relabel (g : α → β) (f : Forest α) :
    roots (relabel g f) = roots f := by
  induction f <;> simp_all [relabel,roots]

theorem splice_relabel (g : α → β) (k r : Forest α) :
    relabel g (splice k r) = splice (relabel g k) (relabel g r) := by
  induction k <;> simp_all [splice,relabel]

theorem step_relabel (g : α → β) (c : Cursor α) :
    step (labels g c) = (step c).map (labels g) := by
  obtain ⟨p,z⟩ := c
  cases p <;> simp [step,labels,relabel,splice_relabel]

theorem cut_relabel (g : α → β) (d : Nat) (f : Forest α) :
    cut d (relabel g f) =
      (cut d f).map fun p => (relabel g p.1,relabel g p.2) := by
  induction d generalizing f with
  | zero => rfl
  | succ n ih =>
    cases f with
    | empty => rfl
    | node a k r =>
      cases h : cut n r <;> simp [relabel,cut,ih,h]

theorem undo_relabel (g : α → β) (c : Cursor α) :
    undo (labels g c) = (undo c).map (labels g) := by
  obtain ⟨p,z⟩ := c
  cases z with
  | nil => rfl
  | cons t z =>
    obtain ⟨a,k⟩ := t
    cases h : cut k p <;> simp [undo,labels,relabel,cut_relabel,h]


/- Concrete shape checks. Repeated payloads are deliberate. -/
private def sampleTree : Forest Nat :=
  node 7 (node 7 empty (node 7 (node 7 empty empty) empty)) empty

example : code sampleTree = [(7,2),(7,0),(7,1),(7,0)] := rfl
example : check (code sampleTree) = some 1 := rfl
example : check [(7,0),(7,0)] = some 2 := rfl
example : check [(7,2),(7,0)] = none := rfl
example : advance step 4 (start sampleTree) =
    some ⟨empty, [(7,0),(7,1),(7,0),(7,2)]⟩ := rfl
example : advance undo 4 ⟨empty, [(7,0),(7,1),(7,0),(7,2)]⟩ =
    some (start sampleTree) := rfl

#print axioms cut_exact
#print axioms step_iff_undo
#print axioms step_mass
#print axioms advance_iff
#print axioms traverse
#print axioms traverse_return
#print axioms no_overshoot
#print axioms decode_iff
#print axioms code_injective
#print axioms run_iff
#print axioms interval
#print axioms edge_iff
#print axioms undo_edge_iff
#print axioms no_holonomy
#print axioms exact_return
#print axioms check_single
#print axioms check_agrees_with_decode
#print axioms bounded_visit
#print axioms stops
#print axioms arity_total
#print axioms step_relabel
#print axioms undo_relabel

end ForestCursor
