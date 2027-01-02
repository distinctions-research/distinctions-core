module

public import Std

@[expose] public section

/-!
# ReturnHome VII, mass transfer at retirement

A live position continues through handoff. The retired body receives the
single inactive state R, the free body takes the position. Index i below
specifies the participant in a proof, never a guard in a local rule.
O n represents an original active body of strictly positive load n+1.
N is a new holder of load zero. F is a new holder of load k.
-/
namespace ReturnHome.Mass

inductive Holder where
  | O (n : Nat)
  | N
  | F
  deriving DecidableEq, Repr
open Holder
abbrev Jobs := List Holder

def load (k : Nat) : Holder → Nat
  | O n => n+1
  | N => 0
  | F => k
def old : Holder → Nat
  | O _ => 1
  | _ => 0
def total (f : Holder → Nat) (s : Jobs) := (s.map f).sum
@[simp] theorem total_cons (f : Holder → Nat) (a : Holder) (s : Jobs) :
    total f (a::s) = f a + total f s := by simp [total]

theorem change_at (f : Holder → Nat) (s : Jobs) (i : Nat) (a b : Holder)
    (ha : s[i]? = some a) :
    total f (s.set i b) + f a = total f s + f b := by
  induction s generalizing i with
  | nil => simp at ha
  | cons x s ih =>
    cases i with
    | zero => simp at ha; subst x; simp; omega
    | succ i =>
      simp at ha
      have h := ih i ha
      simp
      omega

structure State where
  jobs : Jobs
  retired : Nat
  free : Nat

/-- Forward hands are local. No global absence test for the last hand.
Mass k is the entire guard on the last original. -/
inductive Hand (k : Nat) (i : Nat) : State → State → Prop
  | give (s : Jobs) (r b j a d : Nat) (ne : i ≠ j)
      (donor : s[i]? = some (O a)) (receiver : s[j]? = some (O d))
      (bound : a+1+(d+1) ≤ k) :
      Hand k i ⟨s,r,b+1⟩ ⟨(s.set i N).set j (O (a+d+1)),r+1,b⟩
  | last (s : Jobs) (r b a : Nat) (donor : s[i]? = some (O a)) (full : a+1 = k) :
      Hand k i ⟨s,r,b+1⟩ ⟨s.set i F,r+1,b⟩

def valid (k m : Nat) (u : State) :=
  u.jobs.length = k ∧ total (load k) u.jobs = k ∧
  total old u.jobs + u.retired = k ∧ u.retired + u.free = m

theorem hand_iff {k i : Nat} {u v : State} (m : Nat) (h : Hand k i u v) :
    valid k m u ↔ valid k m v := by
  cases h with
  | give s r b j a d ne donor receiver bound =>
    have after : (s.set i N)[j]? = some (O d) := by rw [List.getElem?_set_ne ne, receiver]
    have h₁ := change_at (load k) s i _ N donor
    have h₂ := change_at (load k) _ j _ (O (a+d+1)) after
    have h₃ := change_at old s i _ N donor
    have h₄ := change_at old _ j _ (O (a+d+1)) after
    simp only [load,old] at h₁ h₂ h₃ h₄
    simp only [valid,List.length_set]
    omega
  | last s r b a donor full =>
    have h₁ := change_at (load k) s i _ F donor
    have h₂ := change_at old s i _ F donor
    simp only [load,old] at h₁ h₂
    simp only [valid,List.length_set]
    omega

def active (s : Jobs) (i : Nat) := ∃ a, s[i]? = some (O a)

theorem no_old_iff (s : Jobs) : total old s = 0 ↔ ∀ a, O a ∉ s := by
  induction s with
  | nil => simp [total]
  | cons h t ih =>
    cases h with
    | O n =>
      constructor
      · simp [old]
      · intro he; exact False.elim (he n (by simp))
    | N => simp [old,ih]
    | F => simp [old,ih]

theorem flag_iff {k : Nat} (pos : 0 < k) (s : Jobs) (h : total (load k) s = k) :
    F ∈ s ↔ total old s = 0 := by
  have zero (t : Jobs) (hz : total (load k) t = 0) : total old t = 0 := by
    induction t with
    | nil => rfl
    | cons x xs ih =>
      have z := (Nat.add_eq_zero_iff.mp ((total_cons _ _ _).symm.trans hz))
      have o : old x = 0 := by cases x <;> simp [load,old] at z ⊢
      simp [ih z.2,o]
  constructor
  · intro hf
    obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp hf
    have app (f : Holder → Nat) : total f (p ++ F::q) = total f p + (f F + total f q) := by
      simp [total]
    rw [app] at h ⊢
    simp only [load] at h
    rw [zero p (by omega),zero q (by omega)]
    rfl
  · intro ho
    apply Classical.byContradiction
    intro hf
    have z (t : Jobs) (no : total old t = 0) (nf : F ∉ t) : total (load k) t = 0 := by
      induction t with
      | nil => rfl
      | cons a t ih =>
        cases a <;> simp [old] at no nf
        simp [load,ih no nf]
    have := z s ho hf
    omega

theorem old_of_positive {k : Nat} (s : Jobs) (pos : 0 < total (load k) s)
    (nf : F ∉ s) : ∃ i, active s i := by
  induction s with
  | nil => simp [total] at pos
  | cons a t ih =>
    cases a with
    | O n => exact ⟨0,n,rfl⟩
    | F => simp at nf
    | N =>
      simp [load] at pos
      obtain ⟨i,n,hi⟩ := ih pos (by simpa using nf)
      exact ⟨i+1,n,by simpa using hi⟩

/-- ANY other original is a valid receiver, independent of the order. -/
theorem any_receiver {k m : Nat} {u : State} (h : valid k m u)
    {i j a d : Nat} (ne : i ≠ j)
    (p : u.jobs[i]? = some (O a)) (q : u.jobs[j]? = some (O d)) :
    a+1+(d+1) ≤ k := by
  have h₁ := change_at (load k) _ i _ N p
  have q' : (u.jobs.set i N)[j]? = some (O d) := by rw [List.getElem?_set_ne ne,q]
  have h₂ := change_at (load k) _ j _ N q'
  simp only [load] at h₁ h₂
  have := h.2.1
  omega

/-- Choosing an original for retirement never needs a prior designation
of another participant or knowledge of their total number. -/
theorem available {k m i : Nat} {u : State} (h : valid k m u)
    (stock : 0 < u.free) (p : active u.jobs i) : ∃ v, Hand k i u v := by
  obtain ⟨s,r,b⟩ := u
  cases b with
  | zero => simp at stock
  | succ b =>
    obtain ⟨a,ha⟩ := p
    change s[i]? = some (O a) at ha
    have full : total (load k) s = k := h.2.1
    have diff := change_at (load k) s i _ N ha
    simp only [load] at diff
    by_cases last : a+1 = k
    · exact ⟨_,.last s r b a ha last⟩
    have nf : F ∉ s := by
      intro f
      have z := (flag_iff (by omega) s full).mp f
      exact (no_old_iff s).mp z a (List.mem_iff_getElem?.mpr ⟨i,ha⟩)
    have nf' : F ∉ s.set i N := by
      intro f
      exact (List.mem_or_eq_of_mem_set f).elim nf (by simp)
    obtain ⟨j,d,hj⟩ := old_of_positive (k := k) (s.set i N) (by omega) nf'
    have ne : i ≠ j := by
      intro eq
      subst j
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp ha).choose] at hj
      cases hj
    rw [List.getElem?_set_ne ne] at hj
    exact ⟨_,.give s r b j a d ne ha hj (any_receiver h ne ha hj)⟩

theorem keeps_others {k i : Nat} {u v : State} (h : Hand k i u v) :
    v.free + 1 = u.free ∧ v.retired = u.retired + 1 ∧
    ∀ j, i ≠ j → active u.jobs j → active v.jobs j := by
  cases h with
  | last s r b a donor full =>
    refine ⟨rfl,rfl,?_⟩
    rintro j ne ⟨d,hd⟩
    exact ⟨d,by rw [List.getElem?_set_ne ne]; exact hd⟩
  | give s r b j a d ne donor receiver bound =>
    refine ⟨rfl,rfl,?_⟩
    rintro t nt ⟨l,hl⟩
    by_cases jt : j = t
    · subst t
      refine ⟨a+d+1,List.getElem?_set_self ?_⟩
      simpa using (List.getElem?_eq_some_iff.mp receiver).choose
    · exact ⟨l,by rw [List.getElem?_set_ne jt,List.getElem?_set_ne nt]; exact hl⟩

def initial (k m : Nat) : State := ⟨List.replicate k (O 0),0,m⟩
theorem start (k m : Nat) : valid k m (initial k m) := by
  have z (f : Holder → Nat) (hz : f (O 0) = 1) :
      total f (List.replicate k (O 0)) = k := by
    induction k with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,hz,ih,Nat.add_comm]
  simp [initial,valid,z (load k) rfl,z old rfl]

/-- Projection to the control variables. Ordinary work is a stutter.
Every reverse contact is the physical inverse of a local hand. -/
def Contact (k : Nat) (u v : State) :=
  u = v ∨ ∃ i, Hand k i u v ∨ Hand k i v u
inductive History (k : Nat) : State → State → Prop
  | refl (u : State) : History k u u
  | step {u v z : State} : History k u v → Contact k v z → History k u z

theorem reversible (k : Nat) (u v : State) : Contact k u v → Contact k v u := by
  rintro (e|⟨i,h⟩)
  · exact .inl e.symm
  · exact .inr ⟨i,h.symm⟩

theorem invariant {k m : Nat} {u : State} (p : History k (initial k m) u) :
    valid k m u := by
  induction p with
  | refl => exact start k m
  | step _ c ih =>
    rcases c with e|⟨i,h|h⟩
    · exact e ▸ ih
    · exact (hand_iff m h).mp ih
    · exact (hand_iff m h).mpr ih

theorem flag_unique {k : Nat} (pos : 0 < k) (s : Jobs) (h : total (load k) s = k) :
    s.count F ≤ 1 := by
  have cost (t : Jobs) : t.count F * k ≤ total (load k) t := by
    induction t with
    | nil => simp [total]
    | cons a s ih =>
      cases a <;> simp [load,Nat.add_mul] <;> omega
  have c := cost s
  by_cases le : s.count F ≤ 1
  · exact le
  have q := Nat.mul_le_mul_right k (show 2 ≤ s.count F by omega)
  omega

theorem exactly {k m : Nat} {u : State} (pos : 0 < k)
    (p : History k (initial k m) u) :
    total (load k) u.jobs = k ∧ u.jobs.count F ≤ 1 ∧
    (F ∈ u.jobs ↔ ∀ a, O a ∉ u.jobs) ∧ (F ∈ u.jobs ↔ u.retired = k) := by
  obtain ⟨_,wt,orig,_⟩ := invariant p
  have e := flag_iff pos u.jobs wt
  exact ⟨wt,flag_unique pos _ wt,e.trans (no_old_iff _),e.trans (by omega)⟩

/-- D assigns an arbitrary finite list of ordinary directions before each
requested retirement. The service component W is independent and can be
instantiated by the signed frame in Seven.lean. -/
inductive Run {W : Type} (k : Nat) (work : W → Bool → W) (D : Nat → List Bool) :
    List Nat → W → State → W → State → Prop
  | nil (w : W) (u : State) : Run k work D [] w u w u
  | go {i : Nat} {todo : List Nat} {w y : W} {u v z : State} (h : Hand k i u v)
      (tail : Run k work D todo ((D i).foldl work w) v y z) :
      Run k work D (i::todo) w u y z

variable {W : Type} {k m : Nat} {work : W → Bool → W} {D : Nat → List Bool}

theorem request (work : W → Bool → W) (D : Nat → List Bool)
    (order : List Nat) (w : W) (u : State)
    (h : valid k m u) (nd : order.Nodup) (enough : order.length ≤ u.free)
    (live : ∀ i ∈ order, active u.jobs i) : ∃ y z, Run k work D order w u y z := by
  induction order generalizing w u with
  | nil => exact ⟨_,_,.nil _ _⟩
  | cons i t ih =>
    simp only [List.length_cons] at enough
    obtain ⟨v,hv⟩ := available h (by omega) (live i (by simp))
    obtain ⟨fuel,_,later⟩ := keeps_others hv
    obtain ⟨notin,nt⟩ := List.nodup_cons.mp nd
    have remain (j) (hj : j ∈ t) : active v.jobs j :=
      later j (fun e => notin (e.symm ▸ hj)) (live j (by simp [hj]))
    obtain ⟨y,z,rest⟩ := ih ((D i).foldl work w) v ((hand_iff m hv).mp h) nt
      (by omega) remain
    exact ⟨y,z,.go hv rest⟩

theorem run_result {order : List Nat} {w y : W} {u v : State}
    (h : Run k work D order w u y v) : v.retired = u.retired + order.length ∧
    (History k (initial k m) u → History k (initial k m) v) := by
  induction h with
  | nil => exact ⟨rfl,id⟩
  | go hand _ ih =>
    have hr := (keeps_others hand).2.1
    refine ⟨?_,fun p => ih.2 (.step p (.inr ⟨_,.inl hand⟩))⟩
    simp only [List.length_cons]
    omega

theorem all_orders (work : W → Bool → W) (D : Nat → List Bool)
    (w : W) (order : List Nat) (perm : order.Perm (List.range k))
    (pos : 0 < k) (fuel : k ≤ m) :
    ∃ y z, Run k work D order w (initial k m) y z ∧
      History k (initial k m) z ∧ z.retired = k ∧ F ∈ z.jobs := by
  have len : order.length = k := by simpa using perm.length_eq
  have live (i) (hi : i ∈ order) : active (initial k m).jobs i := by
    refine ⟨0,?_⟩
    change (List.replicate k (O 0))[i]? = some (O 0)
    rw [List.getElem?_replicate,ite_eq_left (List.mem_range.mp (perm.mem_iff.mp hi))]
  obtain ⟨y,z,run⟩ := request work D order w _ (start k m)
    (perm.symm.nodup List.nodup_range) (by simpa [initial,len] using fuel) live
  obtain ⟨hr,hp⟩ := run_result (m := m) run
  have hz := hp (.refl _)
  have cnt : z.retired = k := by simpa [initial,len] using hr
  exact ⟨y,z,run,hz,cnt,(exactly pos hz).2.2.2.mpr cnt⟩


/-! ## No predecessor or hidden retired color in an inverse -/

theorem eligible_iff {i : Nat} {u : State} (h : valid k m u) :
    (∃ v, Hand k i u v) ↔ 0 < u.free ∧ active u.jobs i := by
  constructor
  · rintro ⟨v,hv⟩
    cases hv with
    | give s r b j a d ne donor receiver bound => exact ⟨Nat.succ_pos _,a,donor⟩
    | last s r b a donor full => exact ⟨Nat.succ_pos _,a,donor⟩
  · rintro ⟨stock,p⟩
    exact available h stock p

theorem set_back (s : Jobs) (i : Nat) (x : Holder) (h : s[i]? = some x) :
    s.set i x = s := by
  induction s generalizing i with
  | nil => simp at h
  | cons a s ih =>
    cases i with
    | zero =>
      simp at h
      subst a
      rfl
    | succ i =>
      simp at h
      simp [ih i h]

/-- Given any R, any N and any live original carrying a+b+2,
all local positive splits (a+1,b+1) are admitted. -/
theorem split_any (s : Jobs) (r b i j a d : Nat) (ne : i ≠ j)
    (vac : s[i]? = some N) (src : s[j]? = some (O (a+d+1)))
    (bound : a+1+(d+1) ≤ k) :
    Contact k ⟨s,r+1,b⟩ ⟨(s.set i (O a)).set j (O d),r,b+1⟩ := by
  have hi := (List.getElem?_eq_some_iff.mp vac).choose
  have hj := (List.getElem?_eq_some_iff.mp src).choose
  let t := (s.set i (O a)).set j (O d)
  have ti : t[i]? = some (O a) := by
    unfold t
    rw [List.getElem?_set_ne (Ne.symm ne),List.getElem?_set_self hi]
  have tj : t[j]? = some (O d) := List.getElem?_set_self (by simpa using hj)
  have h := Hand.give t r b j a d ne ti tj bound
  unfold t at h
  rw [List.set_comm (O d) N (Ne.symm ne), List.set_set, List.set_set, set_back _ _ _ vac,
      set_back _ _ _ src] at h
  exact .inr ⟨i,.inr h⟩

/-- The last exchange can likewise be undone using any R. -/
theorem unflag_any (s : Jobs) (r b i a : Nat) (flag : s[i]? = some F)
    (full : a+1 = k) : Contact k ⟨s,r+1,b⟩ ⟨s.set i (O a),r,b+1⟩ := by
  have hi := (List.getElem?_eq_some_iff.mp flag).choose
  have h := Hand.last (s.set i (O a)) r b a (List.getElem?_set_self hi) full
  rw [List.set_set,set_back _ _ _ flag] at h
  exact .inr ⟨i,.inr h⟩

#print axioms hand_iff
#print axioms any_receiver
#print axioms available
#print axioms eligible_iff
#print axioms invariant
#print axioms exactly
#print axioms all_orders
#print axioms split_any
#print axioms unflag_any
end ReturnHome.Mass
