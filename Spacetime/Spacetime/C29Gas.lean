module

public import Std

@[expose] public section

/-!
Finite core for The next free address (Recursion C29).
The tags below are proof variables, never physical names or eligibility tests.
-/
namespace Distinctions.C29.Gas

namespace Matching
variable {T : Type} [DecidableEq T]

inductive Mark (T : Type) where
  | right (tag : T)
  | left (tag : T)

open Mark

def scan : List (Mark T) → List T → Option (List T)
  | [], s => some s
  | right a :: w, s => scan w (a :: s)
  | left _ :: _, [] => none
  | left a :: w, b :: s => if a=b then scan w s else none

-- A successful scan is allowed to begin partway around a matched ring.
def closed (w : List (Mark T)) : Prop := ∃ s, scan w s = some s

theorem scan_append (u v : List (Mark T)) (s : List T) :
    scan (u ++ v) s = (scan u s).bind (scan v) := by
  induction u generalizing s with
  | nil => rfl
  | cons m u ih =>
    cases m with
    | right a => exact ih (a :: s)
    | left a =>
      cases s with
      | nil => rfl
      | cons b s => by_cases h : a=b <;> simp [scan,h,ih]

theorem cut (u v : List (Mark T)) (h : closed (u ++ v)) : closed (v ++ u) := by
  obtain ⟨s,hs⟩ := h
  rw [scan_append] at hs
  cases he : scan u s with
  | none => simp [he] at hs
  | some t =>
    have hv : scan v t = some s := by simpa [he] using hs
    exact ⟨t, by rw [scan_append,hv]; exact he⟩

theorem rotate (u v : List (Mark T)) : closed (u ++ v) ↔ closed (v ++ u) :=
  ⟨cut u v,cut v u⟩

-- Adjacent inward marks on a valid ring must come from the same contact.
theorem match_pair (u v : List (Mark T)) (a b : T) :
    closed (u ++ right a :: left b :: v) ↔ a=b ∧ closed (u ++ v) := by
  rw [rotate u,rotate u v]
  by_cases h : b=a
  · subst b
    simp [closed,scan]
  · have hh := Ne.symm h
    simp [closed,scan,h,hh]

-- Eligibility deliberately ignores tags. A move can erase any facing pair.
inductive Move : List (Mark T) → List (Mark T) → Prop where
  | start (u v : List (Mark T)) (a : T) :
      Move (u ++ v) (u ++ right a :: left a :: v)
  | finish (u v : List (Mark T)) (a b : T) :
      Move (u ++ right a :: left b :: v) (u ++ v)
  | shift (u v : List (Mark T)) : Move (u ++ v) (v ++ u)
  | hold (u : List (Mark T)) : Move u u

theorem preserves {u v : List (Mark T)} (m : Move u v) (h : closed u) : closed v := by
  cases m with
  | start x y a => exact (match_pair x y a a).mpr ⟨rfl,h⟩
  | finish x y a b => exact ((match_pair x y a b).mp h).2
  | shift x y => exact cut x y h
  | hold _ => exact h

inductive Reach : List (Mark T) → Prop where
  | empty : Reach []
  | step {u v : List (Mark T)} : Reach u → Move u v → Reach v

theorem invariant {u : List (Mark T)} (h : Reach u) : closed u := by
  induction h with
  | empty => exact ⟨[],rfl⟩
  | step _ m ih => exact preserves m ih

theorem safe {u v : List (Mark T)} {a b : T}
    (h : Reach (u ++ right a :: left b :: v)) : a=b :=
  ((match_pair u v a b).mp (invariant h)).1

end Matching

namespace Operations
variable {E X : Type}
-- E is the type of jobs and X is the state in the moving frame.
def run (op : E → X → X) (w : List E) (x : X) : X := w.foldl (fun y j => op j y) x

theorem run_append (op : E → X → X) (u v : List E) (x : X) :
    run op (u ++ v) x = run op v (run op u x) := List.foldl_append

theorem slide (op : E → X → X) (e : E) (v : List E) (x : X)
    (h : ∀ j ∈ v, ∀ y, op j (op e y) = op e (op j y)) :
    run op v (op e x) = op e (run op v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons j v ih =>
    change run op v (op j (op e x)) = op e (run op v (op j x))
    rw [h j (by simp)]
    exact ih _ (fun k hk => h k (by simp [hk]))

theorem settle (op : E → X → X) (undo : E → X → X) (e : E) (u v : List E) (x : X)
    (inv : ∀ y, undo e (op e y) = y)
    (h : ∀ j ∈ v, ∀ y, op j (op e y) = op e (op j y)) :
    undo e (run op (u ++ e :: v) x) = run op (u ++ v) x := by
  rw [run_append,run_append]
  change undo e (run op v (op e (run op u x))) = _
  rw [slide op e v _ h,inv]

end Operations


namespace Path
-- Schedules list the newest job first. True means bond j opened before j+1.
def earlier (w : List Nat) (j : Nat) : Prop :=
  j ∈ w ∧ w.idxOf (j+1) < w.idxOf j

theorem earlier_cons (w : List Nat) (j r : Nat) (h : r ∉ w) :
    earlier (r :: w) j ↔ earlier w j ∨ r=j+1 ∧ j ∈ w := by
  by_cases a : r=j
  · subst r; simp [earlier,h]
  by_cases b : r=j+1
  · subst r; simp [earlier,List.idxOf_cons]; grind
  · simp [earlier,List.idxOf_cons,a,b,Ne.symm a]

def schedule : List Bool → List Nat
  | [] => [0]
  | true::bs => (schedule bs).map Nat.succ ++ [0]
  | false::bs => 0 :: (schedule bs).map Nat.succ

theorem schedule_perm (bs : List Bool) :
    (schedule bs).Perm (List.range (bs.length+1)) := by
  induction bs with
  | nil => simp [schedule]
  | cons b bs ih =>
    rw [List.length_cons,List.range_succ_eq_map]
    have k := (ih.map Nat.succ).cons 0
    cases b with
    | false => exact k
    | true =>
      have h : ((schedule bs).map Nat.succ ++ [0]).Perm
          ([0] ++ (schedule bs).map Nat.succ) := List.perm_append_comm
      exact h.trans k

theorem idx_next (w : List Nat) (j : Nat) :
    (w.map Nat.succ).idxOf (j+1) = w.idxOf j := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [List.idxOf_cons,ih]

theorem schedule_test (bs : List Bool) (j : Nat) :
    earlier (schedule bs) j ↔ bs[j]? = some true := by
  induction bs generalizing j with
  | nil => simp [schedule,earlier]; grind
  | cons b bs ih =>
    have m : 0 ∈ schedule bs := (schedule_perm bs).mem_iff.mpr (by simp)
    cases j with
    | zero =>
      cases b with
      | false => simp [schedule,earlier]
      | true =>
        have m1 : 1 ∈ (schedule bs).map Nat.succ := List.mem_map.mpr ⟨0,m,rfl⟩
        have h := List.idxOf_lt_length_iff.mpr m1
        simp [schedule,earlier,List.idxOf_append,m1]
        simpa using h
    | succ j =>
      rw [List.getElem?_cons_succ,← ih]
      cases b with
      | false => simp [schedule,earlier,List.idxOf_cons,idx_next]
      | true =>
        simp [schedule,earlier,List.idxOf_append,idx_next]
        have le := List.idxOf_le_length (l:=schedule bs) (a:=j)
        have lt := List.idxOf_lt_length_iff (l:=schedule bs) (a:=j+1)
        have le' := List.idxOf_le_length (l:=schedule bs) (a:=j+1)
        split <;> split <;> grind


-- Amplitudes can be over any type with a distinguished zero. The only
-- physical input is the support law when at least one input to a gate is
-- zero. No rule excluding destructive interference for two inputs is assumed.
variable {K : Type} [Zero K]

def splitter (gate : Nat → (Nat → K) → (Nat → K)) : Prop :=
  ∀ r v, v r = 0 ∨ v (r+1) = 0 → ∀ x,
      gate r v x ≠ 0 ↔ v x ≠ 0 ∨ (x=r+1 ∧ v r ≠ 0) ∨ (x=r ∧ v (r+1) ≠ 0)

def evolve (gate : Nat → (Nat → K) → (Nat → K)) (v : Nat → K) :
    List Nat → (Nat → K)
  | [] => v
  | r::w => gate r (evolve gate v w)

-- No unused edge separates two nonzero amplitudes.
def uncut (w : List Nat) (v : Nat → K) : Prop :=
  ∀ i, i ∉ w → (∀ j, j ≤ i → v j = 0) ∨ (∀ j, i < j → v j = 0)

theorem advance {gate : Nat → (Nat → K) → (Nat → K)}
    (splitterLaw : splitter gate) (v : Nat → K) (w : List Nat) (r : Nat)
    (hv : uncut w v) (hr : r ∉ w) :
    uncut (r::w) (gate r v) := by
  have single : v r = 0 ∨ v (r+1) = 0 := by
    rcases hv r hr with a | a
    · exact .inl (a r (by omega))
    · exact .inr (a (r+1) (by omega))
  have law := splitterLaw r v single
  intro i hi
  simp only [List.mem_cons, not_or] at hi
  rcases hv i hi.2 with a | a
  · left
    intro j hj
    have b := law j
    grind
  · right
    intro j hj
    have b := law j
    grind

theorem journey {gate : Nat → (Nat → K) → (Nat → K)}
    (splitterLaw : splitter gate) (v : Nat → K) (w : List Nat) (j : Nat)
    (one : ∀ x, v x ≠ 0 ↔ x=j) (fresh : w.Nodup) :
    let z := evolve gate v w
    uncut w z ∧ z j ≠ 0 ∧ (z (j+1) ≠ 0 ↔ j ∈ w) ∧
      (z (j+2) ≠ 0 ↔ earlier w j) := by
  induction w with
  | nil =>
    simp only [evolve,one,earlier,List.not_mem_nil]
    have h : uncut [] v := by
      intro i _
      by_cases hi : j ≤ i
      · right; intro a ha; have := one a; grind
      · left; intro a ha; have := one a; grind
    grind
  | cons r w ih =>
    obtain ⟨hr,hw⟩ := List.nodup_cons.mp fresh
    obtain ⟨hu,hj,h1,h2⟩ := ih hw
    let z := evolve gate v w
    have single : z r = 0 ∨ z (r+1) = 0 := by
      rcases hu r hr with a | a
      · exact .inl (a r (by omega))
      · exact .inr (a (r+1) (by omega))
    have law := splitterLaw r z single
    have stop : j ≤ r → z (r+1) = 0 := by
      intro h
      rcases hu r hr with a | a
      · exact False.elim (hj (a j h))
      · exact a _ (by omega)
    refine ⟨advance splitterLaw z w r hu hr, (law j).mpr (.inl hj), ?_, ?_⟩
    · rw [evolve,law,List.mem_cons]
      change (z (j+1) ≠ 0 ↔ j ∈ w) at h1
      change z j ≠ 0 at hj
      grind
    · rw [evolve,law,earlier_cons w j r hr]
      change (z (j+1) ≠ 0 ↔ j ∈ w) at h1
      change (z (j+2) ≠ 0 ↔ earlier w j) at h2
      grind


-- Every detector asks for the output at the second site beyond its source.
variable {gate : Nat → (Nat → K) → (Nat → K)} {input : Nat → Nat → K}
def amp (op : Nat → (Nat → K) → (Nat → K)) (seed : Nat → Nat → K)
    (bits : List Bool) (j x : Nat) : K := evolve op (seed j) (schedule bits) x

theorem detector (hg : splitter gate) (hv : ∀ j x, input j x ≠ 0 ↔ x=j)
    (bits : List Bool) (j : Nat) :
    amp gate input bits j j ≠ 0 ∧
    (amp gate input bits j (j+2) ≠ 0 ↔ bits[j]? = some true) := by
  have nd := (schedule_perm bits).nodup_iff.mpr List.nodup_range
  have q := journey hg (input j) (schedule bits) j (hv j) nd
  exact ⟨q.2.1,q.2.2.2.trans (schedule_test bits j)⟩

-- The support rule is nonvacuous. This small test uses two abstract
-- equal nonzero coefficients on the one-input sector.
def simpleGate (r : Nat) (v : Nat → Rat) (i : Nat) : Rat :=
  if i=r then v r - v (r+1)
  else if i=r+1 then v r + v (r+1)
  else v i

theorem simple_split : splitter simpleGate := by
  intro r v h x
  unfold simpleGate
  split <;> grind

-- Exact decoding gives c V_l = d V_r after multiplying the matrix
-- equation c V_r† V_l = d I by V_r. Only two rows per column are needed.
variable {S : Type} [Zero S] [HMul S K S]
def compatible (op : Nat → (Nat → K) → (Nat → K)) (seed : Nat → Nat → K)
    (l r : List Bool) (c : S) : Prop :=
  ∃ d : S, ∀ j x, j < l.length → x=j ∨ x=j+2 →
    c * amp op seed l j x = d * amp op seed r j x

theorem orthogonal (hg : splitter gate) (hv : ∀ j x, input j x ≠ 0 ↔ x=j)
    (nz : ∀ (a : S) (b : K), a*b = 0 ↔ a=0 ∨ b=0)
    {l r : List Bool} (eq : l.length = r.length) (ne : l ≠ r)
    {c : S} (h : compatible gate input l r c) : c=0 := by
  obtain ⟨d,hd⟩ := h
  by_cases hc : c=0
  · exact hc
  exfalso
  have hd0 : d ≠ 0 := by
    intro hz
    have nonempty : 0 < l.length := by
      by_cases t : l.length = 0
      · have t' : r.length = 0 := by omega
        simp only [List.length_eq_zero_iff] at t t'
        exact False.elim (ne (t.trans t'.symm))
      · omega
    have hm := hd 0 0 nonempty (Or.inl rfl)
    have bad := (nz c (amp gate input l 0 0)).mp (hm.trans
      ((nz d _).mpr (Or.inl hz)))
    exact (detector hg hv l 0).1 (bad.resolve_left hc)
  apply ne
  apply List.ext_getElem?
  intro j
  by_cases hj : j < l.length
  · have hl := (detector hg hv l j).2
    have hr := (detector hg hv r j).2
    have hm := hd j (j+2) hj (Or.inr rfl)
    have same : amp gate input l j (j+2) = 0 ↔ amp gate input r j (j+2) = 0 := by
      have h1 := nz c (amp gate input l j (j+2))
      have h2 := nz d (amp gate input r j (j+2))
      grind
    have hj' : j < r.length := by omega
    rw [List.getElem?_eq_getElem hj] at hl ⊢
    rw [List.getElem?_eq_getElem hj'] at hr ⊢
    cases a : l[j] <;> cases b : r[j] <;> grind
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

def words : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (words k).map (true :: ·) ++ (words k).map (false :: ·)

theorem word_length (k : Nat) : (words k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [words,ih,Nat.pow_succ]; omega

theorem word_size (k : Nat) (b : List Bool) (h : b ∈ words k) : b.length=k := by
  induction k generalizing b with
  | zero => simp [words] at h; simp [h]
  | succ k ih =>
    simp only [words,List.mem_append,List.mem_map] at h
    rcases h with ⟨w,hw,rfl⟩ | ⟨w,hw,rfl⟩ <;> simp [ih w hw]

theorem distinct (k : Nat) : (words k).Nodup := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words,List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · unfold List.Nodup at *
      rw [List.pairwise_map]
      exact ih.imp (fun d e => d (List.cons.inj e).2)
    · unfold List.Nodup at *
      rw [List.pairwise_map]
      exact ih.imp (fun d e => d (List.cons.inj e).2)
    · intro a ha b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      simp

theorem program_count {P : Type} (k : Nat) (states : List P)
    (assign : List Nat → P) (overlap : P → P → S)
    (hg : splitter gate) (hv : ∀ j x, input j x ≠ 0 ↔ x=j)
    (nz : ∀ (a : S) (b : K), a*b = 0 ↔ a=0 ∨ b=0)
    (norm : ∀ p, overlap p p ≠ 0)
    (cover : ∀ w : List Nat, w.Perm (List.range (k+1)) → assign w ∈ states)
    (decode : ∀ l r : List Bool, l.length=k → r.length=k →
      compatible gate input l r (overlap (assign (schedule l)) (assign (schedule r)))) :
    2^k ≤ states.length := by
  let f := fun b => assign (schedule b)
  have main : ∀ (bs : List (List Bool)), bs.Nodup → bs ⊆ words k → (bs.map f).Nodup := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      intro nd inc
      obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
      have sub : bs ⊆ words k := fun _ h => inc (List.mem_cons_of_mem _ h)
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih tail sub⟩
      intro h
      obtain ⟨a,ha,e⟩ := List.mem_map.mp h
      have la := word_size k a (sub ha)
      have lb := word_size k b (inc (by simp))
      have ne : a ≠ b := by intro q; subst a; exact absent ha
      have hx := orthogonal hg hv nz (la.trans lb.symm) ne (decode a b la lb)
      change overlap (f a) (f b) = 0 at hx
      rw [e] at hx
      exact norm _ hx
  have hn := main (words k) (distinct k) (fun _ h => h)
  have sub : (words k).map f ⊆ states := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    exact cover _ (by rw [← word_size k b hb]; exact schedule_perm b)
  simpa [word_length] using hn.length_le_of_subset sub
end Path


namespace Amplitudes

-- The physical one-excitation gate I - i Swap. Omit the common factor
-- 1/sqrt(2) at every gate; each schedule has the same number of factors.
structure G where
  re : Rat
  im : Rat
  deriving DecidableEq

instance : Zero G := ⟨⟨0,0⟩⟩
instance : Mul G := ⟨fun z w => ⟨z.re*w.re-z.im*w.im,z.re*w.im+z.im*w.re⟩⟩

theorem sq_pos (x : Rat) (hx : x ≠ 0) : 0 < x*x := by
  by_cases hp : 0 < x
  · exact Rat.mul_pos hp hp
  · have h : 0 < -x := by grind
    have e : (-x)*(-x)=x*x := by grind
    rw [← e]
    exact Rat.mul_pos h h

theorem sq_nonneg (x : Rat) : 0 ≤ x*x := by
  by_cases hx : x=0
  · exact Rat.mul_nonneg (by grind) (by grind)
  · have h := sq_pos x hx
    grind

theorem nz (z w : G) : z*w=0 ↔ z=0 ∨ w=0 := by
  rcases z with ⟨a,b⟩
  rcases w with ⟨c,d⟩
  change G.mk (a*c-b*d) (a*d+b*c) = G.mk 0 0 ↔
    G.mk a b = G.mk 0 0 ∨ G.mk c d = G.mk 0 0
  simp only [G.mk.injEq]
  constructor
  · rintro ⟨h1,h2⟩
    by_cases h : a=0 ∧ b=0
    · exact .inl h
    · have e : a*a+b*b ≠ 0 := by
        have xa := sq_nonneg a
        have xb := sq_nonneg b
        by_cases u : a=0
        · have p := sq_pos b (by grind)
          grind
        · have p := sq_pos a u
          grind
      have xc : (a*a+b*b)*c=0 := by
        calc
          _ = a*(a*c-b*d)+b*(a*d+b*c) := by grind
          _ = _ := by rw [h1,h2]; grind
      have xd : (a*a+b*b)*d=0 := by
        calc
          _ = a*(a*d+b*c)-b*(a*c-b*d) := by grind
          _ = _ := by rw [h1,h2]; grind
      grind
  · grind

def mix (x y : G) : G := ⟨x.re+y.im,x.im-y.re⟩

theorem one_input (a b : G) (h : a=0 ∨ b=0) :
    mix a b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
  rcases a with ⟨x,y⟩
  rcases b with ⟨u,v⟩
  change G.mk x y=G.mk 0 0 ∨ G.mk u v=G.mk 0 0 at h
  change G.mk (x+v) (y-u) ≠ G.mk 0 0 ↔ G.mk x y ≠ G.mk 0 0 ∨ G.mk u v ≠ G.mk 0 0
  simp only [ne_eq,G.mk.injEq] at *
  grind

theorem spectator (a : G) : mix a a ≠ 0 ↔ a ≠ 0 := by
  rcases a with ⟨x,y⟩
  change G.mk (x+y) (y-x) ≠ G.mk 0 0 ↔ G.mk x y ≠ G.mk 0 0
  simp only [ne_eq,G.mk.injEq]
  grind

def gate (r : Nat) (v : Nat → G) (i : Nat) : G :=
  if i=r then mix (v r) (v (r+1))
  else if i=r+1 then mix (v (r+1)) (v r)
  else mix (v i) (v i)

theorem split : Path.splitter gate := by
  intro r v h i
  unfold gate
  split
  · rw [one_input _ _ h]; grind
  · split
    · rw [one_input _ _ h.symm]; grind
    · rw [spectator]; grind

def seed (j x : Nat) : G := if x=j then ⟨1,0⟩ else 0

theorem initial (j x : Nat) : seed j x ≠ 0 ↔ x=j := by
  by_cases h : x=j
  · subst x
    have h1 : G.mk 1 0 ≠ (0:G) := by decide
    simp [seed,h1]
  · simp [seed,h]

theorem physical (bs : List Bool) (j : Nat) :
    Path.amp gate seed bs j j ≠ 0 ∧
      (Path.amp gate seed bs j (j+2) ≠ 0 ↔ bs[j]? = some true) :=
  Path.detector split initial bs j

theorem capacity {P : Type} (k : Nat) (states : List P)
    (assign : List Nat → P) (overlap : P → P → G)
    (norm : ∀ p, overlap p p ≠ 0)
    (cover : ∀ w : List Nat, w.Perm (List.range (k+1)) → assign w ∈ states)
    (decode : ∀ l r : List Bool, l.length=k → r.length=k →
      Path.compatible gate seed l r (overlap (assign (Path.schedule l)) (assign (Path.schedule r)))) :
    2^k ≤ states.length :=
  Path.program_count k states assign overlap split initial nz norm cover decode

end Amplitudes


namespace Sites
inductive Role where
  | free
  | left
  | right
  | bothLeft
  | bothRight
  deriving DecidableEq
open Role
def mirror : Role → Role
  | free => free
  | left => right
  | right => left
  | bothLeft => bothRight
  | bothRight => bothLeft
def takeRight : Role → Option Role
  | free => some right
  | left => some bothRight
  | _ => none
def payRight : Role → Option Role
  | right => some free
  | bothRight => some left
  | _ => none
def takeLeft (x : Role) := (takeRight (mirror x)).map mirror
def payLeft (x : Role) := (payRight (mirror x)).map mirror

theorem reverse_right (x y : Role) : takeRight x = some y ↔ payRight y = some x := by
  cases x <;> cases y <;> decide

theorem reverse_left (x y : Role) : takeLeft x = some y ↔ payLeft y = some x := by
  cases x <;> cases y <;> decide

theorem contact (x y u v : Role) :
    (takeRight x = some u ∧ takeLeft y = some v) ↔
      (payRight u = some x ∧ payLeft v = some y) := by
  rw [reverse_right,reverse_left]

end Sites

end Distinctions.C29.Gas


#print axioms Distinctions.C29.Gas.Matching.scan_append
#print axioms Distinctions.C29.Gas.Matching.cut
#print axioms Distinctions.C29.Gas.Matching.rotate
#print axioms Distinctions.C29.Gas.Matching.match_pair
#print axioms Distinctions.C29.Gas.Matching.preserves
#print axioms Distinctions.C29.Gas.Matching.invariant
#print axioms Distinctions.C29.Gas.Matching.safe
#print axioms Distinctions.C29.Gas.Operations.run_append
#print axioms Distinctions.C29.Gas.Operations.slide
#print axioms Distinctions.C29.Gas.Operations.settle
#print axioms Distinctions.C29.Gas.Path.earlier_cons
#print axioms Distinctions.C29.Gas.Path.schedule_perm
#print axioms Distinctions.C29.Gas.Path.idx_next
#print axioms Distinctions.C29.Gas.Path.schedule_test
#print axioms Distinctions.C29.Gas.Path.advance
#print axioms Distinctions.C29.Gas.Path.journey
#print axioms Distinctions.C29.Gas.Path.detector
#print axioms Distinctions.C29.Gas.Path.simple_split
#print axioms Distinctions.C29.Gas.Path.orthogonal
#print axioms Distinctions.C29.Gas.Path.word_length
#print axioms Distinctions.C29.Gas.Path.word_size
#print axioms Distinctions.C29.Gas.Path.distinct
#print axioms Distinctions.C29.Gas.Path.program_count
#print axioms Distinctions.C29.Gas.Amplitudes.sq_pos
#print axioms Distinctions.C29.Gas.Amplitudes.sq_nonneg
#print axioms Distinctions.C29.Gas.Amplitudes.nz
#print axioms Distinctions.C29.Gas.Amplitudes.one_input
#print axioms Distinctions.C29.Gas.Amplitudes.spectator
#print axioms Distinctions.C29.Gas.Amplitudes.split
#print axioms Distinctions.C29.Gas.Amplitudes.initial
#print axioms Distinctions.C29.Gas.Amplitudes.physical
#print axioms Distinctions.C29.Gas.Amplitudes.capacity
#print axioms Distinctions.C29.Gas.Sites.reverse_right
#print axioms Distinctions.C29.Gas.Sites.reverse_left
#print axioms Distinctions.C29.Gas.Sites.contact
