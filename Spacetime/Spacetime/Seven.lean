module

public import Std

@[expose] public section

/-!
# ReturnHome VII. Evidence for retirement in arbitrary order

A live position tracks one continuing place, not a body identifier used by
any reaction. Its ordinary signed symbol changes under service, its holder
changes under handoff. Status none means original, some i means new carrying
i units, including i = 0. Retired marks are a list with repetitions. Free
stock is an integer count. Neither is a queue.
-/
namespace ReturnHome.Seven
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

abbrev Status := Option Nat
abbrev Jobs := List Status
def unit (s : Status) : Nat := s.getD 0
def mass (s : Jobs) := (s.map unit).sum
def points (s : Jobs) := (s.filter fun x => 0 < unit x).length

@[simp] theorem mass_cons (x : Status) (s : Jobs) :
    mass (x::s) = unit x + mass s := by simp [mass]
@[simp] theorem mass_append (s t : Jobs) :
    mass (s++t) = mass s + mass t := by simp [mass]
@[simp] theorem points_cons (x : Status) (s : Jobs) :
    points (x::s) = (if 0 < unit x then 1 else 0) + points s := by
  by_cases h : 0 < unit x <;> simp [points, h, Nat.add_comm]
@[simp] theorem points_append (s t : Jobs) :
    points (s++t) = points s + points t := by simp [points]
@[simp] theorem unit_some (n : Nat) : unit (some n) = n := rfl
@[simp] theorem unit_none : unit none = 0 := rfl

/-- Both orders of the two holders are allowed, without permuting jobs. -/
inductive Merge (k : Nat) : Jobs → Jobs → Prop
  | pair (p q r : Jobs) (i j : Nat) (hi : 0 < i) (hj : 0 < j)
      (bound : i+j ≤ k) (right : Bool) :
      Merge k (p ++ some i :: (q ++ some j :: r))
        (p ++ some (if right then 0 else i+j) ::
         (q ++ some (if right then i+j else 0) :: r))

theorem merge_law {k : Nat} {s t : Jobs} (h : Merge k s t) :
    s.length = t.length ∧ s.count none = t.count none ∧
    mass s = mass t ∧ points s = points t + 1 := by
  cases h with
  | pair p q r i j hi hj bound right =>
    have pos := Nat.add_pos_left hi j
    cases right <;> simp [List.count_append,hi,hj,pos] <;> omega

inductive Gather (k : Nat) : Jobs → Jobs → Prop
  | refl (s : Jobs) : Gather k s s
  | next {s t u : Jobs} : Merge k s t → Gather k t u → Gather k s u

theorem gathered {k : Nat} {s t : Jobs} (h : Gather k s t) :
    mass s = mass t ∧ s.count none = t.count none := by
  induction h with
  | refl => exact ⟨rfl,rfl⟩
  | next m _ ih => exact ⟨(merge_law m).2.2.1.trans ih.1,(merge_law m).2.1.trans ih.2⟩

theorem first_positive (s : Jobs) (h : 0 < mass s) :
    ∃ (p : Jobs) (i : Nat) (r : Jobs), s = p ++ some i :: r ∧ 0 < i ∧ mass p = 0 := by
  induction s with
  | nil => simp [mass] at h
  | cons a s ih =>
    by_cases ha : 0 < unit a
    · cases a with
      | none => simp at ha
      | some i => exact ⟨[],i,s,rfl,ha,rfl⟩
    · have hz : unit a = 0 := by omega
      simp only [mass_cons, hz, Nat.zero_add] at h
      obtain ⟨p,i,r,hp,hi,hz'⟩ := ih h
      exact ⟨a::p,i,r,by simp [hp],hi,by simp [hz,hz']⟩

/-- A finite sequence of forward pooling steps collects every positive
unit. Even intervening old jobs and zero-weight new jobs stay put. -/
theorem collect (k : Nat) (s : Jobs) (pos : 0 < mass s) (cap : mass s ≤ k) :
    ∃ t, Gather k s t ∧ some (mass s) ∈ t := by
  obtain ⟨p,i,r,hs,hi,hp⟩ := first_positive s pos
  by_cases z : mass r = 0
  · refine ⟨s,.refl _,?_⟩
    rw [hs]
    simp [hp,z]
  obtain ⟨q,j,u,hr,hj,hq⟩ := first_positive r (by omega)
  have hsum : mass s = i + (j + mass u) := by simp [hs,hr,hp,hq]
  let v := p ++ some (i+j) :: (q ++ some 0 :: u)
  have step : Merge k s v := by
    rw [hs,hr]
    exact Merge.pair p q u i j hi hj (by omega) false
  obtain ⟨_,_,hv,hn⟩ := merge_law step
  have dec : points v < points s := by omega
  obtain ⟨t,ht,hm⟩ := collect k v (by omega) (by omega)
  exact ⟨t,.next step ht,hv.symm ▸ hm⟩
termination_by points s
decreasing_by exact dec

/-- No occupancy assumption is needed for the following certificate except
the equality of total weight and the number of non-original holders. -/
theorem sound {k : Nat} {s : Jobs} (h : mass s + s.count none = k)
    (flag : some k ∈ s) : s.count none = 0 ∧ mass s = k := by
  obtain ⟨p,t,rfl⟩ := List.mem_iff_append.mp flag
  simp only [mass_append,mass_cons,unit_some] at h
  simp only [mass_append,mass_cons,unit_some]
  omega

theorem unique_flag {k : Nat} {s : Jobs} (pos : 0 < k)
    (h : mass s + s.count none = k) (flag : some k ∈ s) :
    s.count (some k) = 1 := by
  obtain ⟨p,t,rfl⟩ := List.mem_iff_append.mp flag
  simp only [mass_append,mass_cons,unit_some] at h
  have absent (u : Jobs) (hu : mass u = 0) : some k ∉ u := by
    intro hm
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hm
    simp only [mass_append,mass_cons,unit_some] at hu
    omega
  have hp := absent p (by omega)
  have ht := absent t (by omega)
  simp [List.count_append,List.count_eq_zero_of_not_mem hp,
        List.count_eq_zero_of_not_mem ht]

theorem exact_evidence {k : Nat} {s : Jobs} (pos : 0 < k)
    (h : mass s + s.count none = k) :
    none ∉ s ↔ ∃ t, Gather k s t ∧ some k ∈ t := by
  rw [← List.count_eq_zero]
  constructor
  · intro z
    obtain ⟨t,ht,hm⟩ := collect k s (by omega) (by omega)
    rw [show mass s = k by omega] at hm
    exact ⟨t,ht,hm⟩
  · rintro ⟨t,ht,hm⟩
    obtain ⟨hmass,hcnt⟩ := gathered ht
    rw [hcnt]
    exact (sound (by omega) hm).1

/-! ## The signed contacts. The frame carries no status information. -/
abbrev Word := List Int
abbrev Rule := Word × Word
def neg (w : Word) := w.map (fun x => -x)
def rows : List Word := [
  [1,-1,2,3,-5], [1,4,2,-2,6], [4,-1,5,6,-6], [4,1,5,-4,3]]
def witnesses : List Word := [
  [2,-5,3,2,2], [2,2,4,4,2], [-6,6,6,-1,4], [3,5,3,5,4]]
def both (ws : List Word) := ws ++ ws.map neg
def guards : List (Int × Int × Nat) :=
  (((both rows).zip (both witnesses)).flatMap fun z =>
    (z.1.zip z.2).zipIdx.map fun u => (u.1.1,u.1.2,u.2)).eraseDups
def rot (w : Word) (i : Nat) := w.drop i ++ w.take i
def frames := (both rows).flatMap fun w => (List.range 5).map (rot w)
def hits (w : Word) : List (Int × Nat) :=
  (guards.filter fun g => w.contains g.1 && w.contains g.2.1).map fun g =>
    (g.1,g.2.2)
def ready (w : Word) (i c : Nat) := (w[i]!,c) ∈ hits w

theorem channels : guards.length = 36 ∧
    guards.all (fun g => g.1 != g.2.1) = true ∧
    (both rows).all (fun w => decide ((hits w).Perm w.zipIdx)) = true := by
  decide +kernel

theorem coverage : frames.all (fun w => w.length == 5 && decide w.Nodup &&
    (List.range 5).all (fun i => (hits w).any (fun p => p.1 == w[i]!))) = true := by
  decide +kernel

theorem always_ready {w : Word} (h : w ∈ frames) {i : Nat} (hi : i < 5) :
    ∃ c, ready w i c := by
  have t := List.all_eq_true.mp coverage w h
  simp only [Bool.and_eq_true] at t
  have z := List.all_eq_true.mp t.2 i (List.mem_range.mpr hi)
  obtain ⟨⟨x,c⟩,hm,he⟩ := List.any_eq_true.mp z
  have eq : x = w[i]! := eq_of_beq he
  subst x
  exact ⟨c,hm⟩

def core : List Rule := [
  ([3,-1,-5],[-2,4,6]), ([-2,1,2],[5,-6,-1]),
  ([6,-1,-6],[-4,1,3]), ([-4,4,5],[2,-5,-1])]
def service := core ++ core.map (fun r => (neg r.1,neg r.2))
def rev (r : Rule) : Rule := (r.2,r.1)
def enabled (w : Word) (rules : List Rule) :=
  rules.filter fun r => r.1.all w.contains
def rewriteAt (w : Word) (r : Rule) :=
  w.map fun x => ((r.1.zip r.2).lookup x).getD x

def serviceCorrect (w : Word) :=
  let f := enabled w service
  let b := enabled w (service.map rev)
  f.length == 1 && b.length == 1 &&
    (f ++ b).all fun r =>
      let v := rewriteAt w r
      frames.contains v && rewriteAt v (rev r) == w

theorem service_complete : frames.all serviceCorrect = true := by decide +kernel

/-- Select the sole ordinary reaction in either direction. This operation
does not inspect the old/new status, weight, marks, or supply. -/
def work (w : Word) (back : Bool) :=
  let rs := if back then service.map rev else service
  rewriteAt w (enabled w rs).head!

theorem work_check : frames.all (fun w =>
    frames.contains (work w false) && frames.contains (work w true) &&
    work (work w false) true == w && work (work w true) false == w) = true := by
  decide +kernel

theorem work_closed {w : Word} (h : w ∈ frames) (d : Bool) : work w d ∈ frames := by
  have t := List.all_eq_true.mp work_check w h
  simp only [Bool.and_eq_true,List.contains_iff_mem] at t
  cases d
  · exact t.1.1.1
  · exact t.1.1.2

/-! ## Coupling and reversibility -/
abbrev Frame := { w : Word // w ∈ frames }
def run (w : Frame) (d : Bool) : Frame := ⟨work w.val d,work_closed w.property d⟩

structure World where
  frame : Frame
  jobs : Jobs
  marks : List Nat
  blanks : Nat

/-- The arbitrary prefix/suffix permit consuming any retired mark of the
right kind under reversal. No distinction is made among equal marks. -/
inductive Advance : World → World → Prop
  | ordinary (w : Frame) (s : Jobs) (r : List Nat) (b : Nat) (d : Bool) :
      Advance ⟨w,s,r,b⟩ ⟨run w d,s,r,b⟩
  | hand (w : Frame) (s : Jobs) (p q : List Nat) (b i c : Nat)
      (old : s[i]? = some none) (g : ready w.val i c) :
      Advance ⟨w,s,p++q,b+1⟩ ⟨w,s.set i (some 1),p++c::q,b⟩
  | pool (w : Frame) (s t : Jobs) (r : List Nat) (b : Nat)
      (h : Merge 5 s t) : Advance ⟨w,s,r,b⟩ ⟨w,t,r,b⟩

def Step (u v : World) := Advance u v ∨ Advance v u
theorem reversible (u v : World) : Step u v ↔ Step v u := or_comm

inductive Path : World → World → Prop
  | refl (u : World) : Path u u
  | next {u v z : World} : Step u v → Path v z → Path u z

def valid (m : Nat) (u : World) : Prop :=
  u.jobs.length = 5 ∧ mass u.jobs + u.jobs.count none = 5 ∧
  u.marks.length + u.jobs.count none = 5 ∧ u.blanks + u.marks.length = m

theorem install (s : Jobs) (i : Nat) (h : s[i]? = some none) :
    mass (s.set i (some 1)) = mass s + 1 ∧
    (s.set i (some 1)).count none + 1 = s.count none := by
  induction s generalizing i with
  | nil => simp at h
  | cons a s ih =>
    cases i with
    | zero =>
      simp at h
      subst a
      simp [Nat.add_comm]
    | succ j =>
      simp at h
      obtain ⟨hm,hc⟩ := ih j h
      cases a <;> simp [hm,hc,Nat.add_assoc]

theorem advance_iff {u v : World} (m : Nat) (h : Advance u v) :
    valid m u ↔ valid m v := by
  cases h with
  | ordinary => rfl
  | hand w s p q b i c ho _ =>
    obtain ⟨hm,hc⟩ := install s i ho
    simp only [valid,List.length_append,List.length_set,List.length_cons]
    omega
  | pool w s t r b h =>
    obtain ⟨hl,hc,hm,_⟩ := merge_law h
    simp only [valid,hl,hc,hm]

theorem preserve {u v : World} {m : Nat} (hu : valid m u) (p : Path u v) :
    valid m v := by
  induction p with
  | refl => exact hu
  | next h _ ih =>
    rcases h with h|h
    · exact ih ((advance_iff m h).mp hu)
    · exact ih ((advance_iff m h).mpr hu)

def start (w : Frame) (m : Nat) : World := ⟨w,List.replicate 5 none,[],m⟩
theorem initial (w : Frame) (m : Nat) : valid m (start w m) := by
  simp [valid,start,mass]

theorem evidence {w : Frame} {m : Nat} {u : World} (p : Path (start w m) u) :
    mass u.jobs = u.marks.length ∧
    (some 5 ∈ u.jobs → u.marks.length = 5 ∧ u.jobs.count (some 5) = 1) ∧
    (none ∉ u.jobs ↔ ∃ t, Gather 5 u.jobs t ∧ some 5 ∈ t) := by
  obtain ⟨_,h,k,_⟩ := preserve (initial w m) p
  refine ⟨by omega, ?_, exact_evidence (by decide) h⟩
  intro f
  have z := (sound h f).1
  exact ⟨by omega,unique_flag (by decide) h f⟩

theorem realized {s t : Jobs} (w : Frame) (r : List Nat) (b : Nat) (h : Gather 5 s t) :
    Path ⟨w,s,r,b⟩ ⟨w,t,r,b⟩ := by
  induction h with
  | refl => exact .refl _
  | next h _ ih => exact .next (.inl (.pool _ _ _ _ _ h)) ih

/-! ## All orders, including arbitrary ordinary work between handoffs -/

theorem append_path {u v z : World} (p : Path u v) (q : Path v z) : Path u z := by
  induction p with
  | refl => exact q
  | next h _ ih => exact .next h (ih q)

theorem work_path (w : Frame) (s : Jobs) (r : List Nat) (b : Nat) (dirs : List Bool) :
    Path ⟨w,s,r,b⟩ ⟨dirs.foldl run w,s,r,b⟩ := by
  induction dirs generalizing w with
  | nil => exact .refl _
  | cons d ds ih => exact .next (.inl (.ordinary w s r b d)) (ih _)

/-- D assigns an arbitrary finite word of forward/backward ordinary
contacts immediately before the handoff at each requested position.
Distinct requests need not read distinct chart-relative marks. -/
inductive Follows (D : Nat → List Bool) : List Nat → World → World → Prop
  | nil (u : World) : Follows D [] u u
  | go {w : Frame} {s : Jobs} {r : List Nat} {b i c : Nat}
      {todo : List Nat} {z : World} (old : s[i]? = some none)
      (g : ready ((D i).foldl run w).val i c)
      (rest : Follows D todo
        ⟨(D i).foldl run w,s.set i (some 1),c::r,b⟩ z) :
      Follows D (i::todo) ⟨w,s,r,b+1⟩ z

theorem follows_path {D : Nat → List Bool} {todo : List Nat} {u v : World}
    (h : Follows D todo u v) : Path u v ∧ v.marks.length = u.marks.length + todo.length := by
  induction h with
  | nil => exact ⟨.refl _,rfl⟩
  | @go w s r b i c todo z old g rest ih =>
    refine ⟨append_path (work_path w s r (b+1) (D i)) ?_, ?_⟩
    · exact .next (.inl (.hand _ s [] r b i c old g)) ih.1
    · have t := ih.2
      simp only [List.length_cons] at t ⊢
      omega

theorem any_requests (D : Nat → List Bool) (todo : List Nat) (w : Frame)
    (s : Jobs) (r : List Nat) (b : Nat)
    (uniq : todo.Nodup) (bound : todo.length ≤ b) (len : s.length = 5)
    (old : ∀ i ∈ todo, s[i]? = some none) :
    ∃ z, Follows D todo ⟨w,s,r,b⟩ z := by
  induction todo generalizing w s r b with
  | nil => exact ⟨_,.nil _⟩
  | cons i todo ih =>
    cases b with
    | zero => simp at bound
    | succ b =>
      have hi := old i (by simp)
      have inrange : i < 5 := by
        obtain ⟨k,_⟩ := List.getElem?_eq_some_iff.mp hi
        omega
      obtain ⟨c,g⟩ := always_ready ((D i).foldl run w).property inrange
      have nd := List.nodup_cons.mp uniq
      have later : ∀ j ∈ todo, (s.set i (some 1))[j]? = some none := by
        intro j hj
        have ne : i ≠ j := fun eq => nd.1 (eq.symm ▸ hj)
        rw [List.getElem?_set_ne ne]
        exact old j (by simp [hj])
      obtain ⟨z,hz⟩ := ih ((D i).foldl run w) (s.set i (some 1)) (c::r) b
        nd.2 (by simpa using bound) (by simpa using len) later
      exact ⟨z,.go hi g hz⟩

/-- Every permutation of all five positions succeeds for m ≥ 5,
regardless of the number or directions of the interleaved service contacts.
A subsequent forward pooling sequence can produce the local flag. -/
theorem every_order (D : Nat → List Bool) (order : List Nat)
    (perm : order.Perm (List.range 5)) (w : Frame) (m : Nat) (stock : 5 ≤ m) :
    ∃ v t, Follows D order (start w m) v ∧ v.marks.length = 5 ∧
      Gather 5 v.jobs t ∧ some 5 ∈ t ∧
      Path (start w m) ⟨v.frame,t,v.marks,v.blanks⟩ := by
  have len : order.length = 5 := by simpa using perm.length_eq
  have old : ∀ i ∈ order, (List.replicate 5 (none : Status))[i]? = some none := by
    intro i hi
    have k := List.mem_range.mp (perm.mem_iff.mp hi)
    rw [List.getElem?_replicate, ite_eq_left k]
  obtain ⟨v,hv⟩ := any_requests D order w (List.replicate 5 none) [] m
    (perm.symm.nodup List.nodup_range) (by omega) (by simp) old
  obtain ⟨p,hm⟩ := follows_path hv
  have hm' : v.marks.length = 5 := by simpa [len] using hm
  have wt : mass v.jobs = 5 := (evidence (w := w) (m := m) p).1.trans hm'
  obtain ⟨t,ht,hf⟩ := collect 5 v.jobs (by omega) (by omega)
  rw [wt] at hf
  exact ⟨v,t,hv,hm',ht,hf,append_path p (realized _ _ _ ht)⟩

/-- Straight handoffs make no flag. Thus the flag is not an immediate
equivalence in this version, even when all five requests have succeeded. -/
theorem before_pool {D : Nat → List Bool} {order : List Nat} {u v : World}
    (h : Follows D order u v) (fresh : some 5 ∉ u.jobs) : some 5 ∉ v.jobs := by
  induction h with
  | nil => exact fresh
  | @go w s r b i c todo z old g rest ih =>
    apply ih
    change some 5 ∉ s.set i (some 1)
    intro f
    exact (List.mem_or_eq_of_mem_set f).elim fresh (by simp)

theorem bounded_weights {w : Frame} {m : Nat} {u : World}
    (p : Path (start w m) u) {i : Nat} (h : some i ∈ u.jobs) : i ≤ 5 := by
  have hm := (preserve (initial w m) p).2.1
  obtain ⟨q,r,he⟩ := List.mem_iff_append.mp h
  rw [he,mass_append,mass_cons,unit_some] at hm
  omega

#print axioms before_pool
#print axioms bounded_weights
#print axioms channels
#print axioms coverage
#print axioms service_complete
#print axioms work_check
#print axioms reversible
#print axioms preserve
#print axioms unique_flag
#print axioms exact_evidence
#print axioms evidence
#print axioms every_order
end ReturnHome.Seven
