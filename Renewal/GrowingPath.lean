module

public import Std

@[expose] public section

/-!
# A path that repairs and remembers

Finite computational basis results for Recursion LVII and LVIII. The LVII
socket permutation and the LVIII extension rule are different constructions.
For LVIII, the squared norm in the continuing port is evaluated through
its signed integer numerator. We prove a two-sided inverse on arbitrary
paths, preservation of the initial answer at each continuing position,
and recovery of the old correction pattern from adjacent current data.

The list gives the orientation and the ordering. No assertion about the
Hamiltonian's distribution over lists or the occupation limit is used.
-/

namespace GrowingPath

namespace Socket

abbrev Pair := (Bool × Bool) × (Bool × Bool)

inductive Stage where
  | ready
  | compare
  | deliver
  deriving DecidableEq

/-- The opposite customer supplies the control on both comparisons. -/
def frame : Stage → Pair → Pair
  | .ready, z => z
  | .compare, ((a,d),(b,e)) => ((a,d ^^ b),(b,e ^^ a))
  | .deliver, (u,v) => (v,u)

theorem involution (s : Stage) (z : Pair) : frame s (frame s z) = z := by
  rcases z with ⟨⟨a,d⟩,⟨b,e⟩⟩
  cases s <;> simp [frame, Bool.xor_assoc]

def transfer (s t : Stage) (z : Pair) := frame t (frame s z)

theorem compose (s t u : Stage) (z : Pair) :
    transfer t u (transfer s t z) = transfer s u z := by
  simp [transfer, involution]

theorem inverse (s t : Stage) (z : Pair) :
    transfer t s (transfer s t z) = z := by rw [compose, transfer, involution]

theorem reads_both (a d b e : Bool) :
    let z := frame .compare ((a,d),(b,e))
    (z.1.2 ^^ d) = b ∧ (z.2.2 ^^ e) = a := by
  decide +revert

/-! ### LVII mode selection from a leakage budget
Take squared singular values scaled to integers z in [0,D]. The
analytic estimate on the Hilbert-Schmidt norm is separate. Given any
finite list, this counts how many modes survive thresholding and what
error budget survives with them. -/

namespace Modes

def trace (zs : List Nat) := zs.sum
def leakage (D : Nat) (zs : List Nat) := (zs.map fun z => z*(D-z)).sum
def retained (D δ : Nat) (zs : List Nat) :=
  zs.filter fun z => decide (D-z ≤ δ)
def deficit (D : Nat) (zs : List Nat) := (zs.map fun z => D-z).sum

theorem count_lower (D δ : Nat) (zs : List Nat) (h : ∀ z ∈ zs, z ≤ D) :
    δ * trace zs ≤ leakage D zs + δ * D * (retained D δ zs).length := by
  induction zs with
  | nil => simp [trace,leakage,retained]
  | cons z zs ih =>
    have t := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    have m := h z List.mem_cons_self
    unfold trace leakage retained at *
    simp only [List.sum_cons,List.map_cons,List.filter_cons,Nat.mul_add]
    by_cases k : D-z ≤ δ
    · have l := Nat.mul_le_mul_left δ m
      simp only [decide_eq_true k,ite_true,List.length_cons,Nat.mul_succ]
      omega
    · have l := Nat.mul_le_mul_left z (show δ ≤ D-z by omega)
      rw [Nat.mul_comm z δ] at l
      simp only [decide_eq_false k,Bool.false_eq_true,ite_false]
      omega

theorem error_upper (D δ : Nat) (zs : List Nat) :
    deficit D (retained D δ zs) ≤ δ * (retained D δ zs).length := by
  induction zs with
  | nil => simp [retained,deficit]
  | cons z zs ih =>
    unfold deficit retained at *
    by_cases k : D-z ≤ δ
    · simp only [List.filter_cons,decide_eq_true k,ite_true,List.map_cons,List.sum_cons,
        List.length_cons,Nat.mul_succ]
      omega
    · simpa only [List.filter_cons,decide_eq_false k,Bool.false_eq_true,ite_false] using ih

theorem count_upper (D δ : Nat) (zs : List Nat) :
    (D-δ) * (retained D δ zs).length ≤ trace zs := by
  induction zs with
  | nil => simp [trace,retained]
  | cons z zs ih =>
    unfold trace retained at *
    simp only [List.filter_cons,List.sum_cons]
    by_cases k : D-z ≤ δ
    · simp only [decide_eq_true k,ite_true,List.length_cons,Nat.mul_succ]
      omega
    · simp only [decide_eq_false k,Bool.false_eq_true,ite_false]
      omega

end Modes

end Socket

structure Body where
  a : Bool
  b : Bool
  c : Bool
  v : Bool
  deriving DecidableEq, Repr

/-- predecessor and new tip, in that order. The displaced bit stays upstream. -/
def extend (p w : Body) : Body × Body :=
  ({p with v := w.v}, ⟨w.a, w.b ^^ p.c ^^ w.v, w.c ^^ p.v, p.v⟩)

def retract (p t : Body) : Body × Body :=
  ({p with v := t.v}, ⟨t.a, t.b ^^ p.v ^^ p.c, t.c ^^ t.v, p.v⟩)

theorem retract_extend (p w : Body) :
    retract (extend p w).1 (extend p w).2 = (p,w) := by
  simp [retract, extend, Bool.xor_assoc]

theorem extend_retract (p t : Body) :
    extend (retract p t).1 (retract p t).2 = (p,t) := by
  simp [retract, extend, Bool.xor_assoc]

/-- Original second body and incoming words become the current list.
The first body of the initiating pair is untouched and omitted. -/
def grow (p : Body) : List Body → List Body
  | [] => [p]
  | w :: ws => (extend p w).1 :: grow (extend p w).2 ws

def undo : List Body → List Body
  | [] => []
  | p :: ps =>
    match undo ps with
    | [] => [p]
    | t :: ws => (retract p t).1 :: (retract p t).2 :: ws

def replay : List Body → List Body
  | [] => []
  | p :: ws => grow p ws

theorem grow_length (p : Body) (ws : List Body) :
    (grow p ws).length = ws.length + 1 := by
  induction ws generalizing p <;> simp_all [grow]

theorem undo_grow (p : Body) (ws : List Body) :
    undo (grow p ws) = p :: ws := by
  induction ws generalizing p with
  | nil => rfl
  | cons w ws ih =>
    simp only [grow, undo, ih, retract_extend]

theorem replay_undo (xs : List Body) : replay (undo xs) = xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rw [undo]
    cases h : undo ps with
    | nil =>
      rw [h] at ih
      change [] = ps at ih
      rw [← ih]
      rfl
    | cons t ws =>
      rw [h] at ih
      change grow t ws = ps at ih
      simp only [replay, grow, extend_retract]
      rw [ih]

theorem undo_replay (xs : List Body) : undo (replay xs) = xs := by
  cases xs with
  | nil => rfl
  | cons p ws => exact undo_grow p ws

/-- A uniform-channel amplitude invariant under independent response swaps
has only one value on the four alternatives. -/
theorem uniform_channel {α : Type} (f : Bool → Bool → α)
    (h : ∀ a b, f (!a) b = f a b) (g : ∀ a b, f a (!b) = f a b)
    (a b : Bool) : f a b = f false false := by
  have k (i : Bool) : f i b = f i false := by
    cases b with
    | false => rfl
    | true => exact g i false
  rw [k]
  cases a with
  | false => rfl
  | true => exact h false false

def sign (a : Bool) : Int := if a then -1 else 1

/-- Four times the continuing amplitude. flipReport changes the sign
of the response supplied by the updated report. -/
def port (flipReport : Bool) (x : Bool) (t : Body) : Int :=
  (sign t.a + sign (t.b ^^ flipReport)) * (sign x + sign t.c)

def admitted (m : Bool) (p w : Body) : Prop := port m p.c (extend p w).2 ≠ 0

theorem port_test (m x : Bool) (t : Body) :
    port m x t ≠ 0 ↔ (t.a ^^ t.b) = m ∧ t.c = x := by
  rcases t with ⟨a,b,c,v⟩
  decide +revert

theorem all_or_none (m x : Bool) (t : Body) :
    port m x t ^ 2 = if (t.a ^^ t.b) = m ∧ t.c = x then 16 else 0 := by
  rcases t with ⟨a,b,c,v⟩
  decide +revert

theorem accepts (m : Bool) (p w : Body) :
    admitted m p w ↔ (w.a ^^ w.b) = (m ^^ p.c ^^ w.v) ∧ w.c = (p.c ^^ p.v) := by
  rw [admitted, port_test]
  rcases p with ⟨a,b,x,y⟩
  rcases w with ⟨i,j,c,v⟩
  simp only [extend]
  decide +revert

theorem unique_choice (m : Bool) (p w : Body) (h : admitted m p w) :
    ¬ admitted (!m) p w ∧ ¬ admitted m {p with c := !p.c} w := by
  obtain ⟨i,j⟩ := (accepts m p w).mp h
  rw [accepts, accepts]
  simp only [i,j]
  cases m <;> cases p.c <;> cases p.v <;> cases w.v <;> decide

/-- Every member of a continuing prefix can recruit the next body. -/
def good (m : Bool) (p : Body) : List Body → Prop
  | [] => True
  | w :: ws => admitted m p w ∧ good m (extend p w).2 ws

theorem inherited (m : Bool) (p w : Body) (h : admitted m p w) :
    ((extend p w).2.a ^^ (extend p w).2.b) = m ∧
      (extend p w).2.c = p.c ∧ (extend p w).2.v = p.v := by
  obtain ⟨a,b⟩ := (port_test m p.c _).mp h
  exact ⟨a,b,rfl⟩

/-- Every continuing body gives the original answer. The final body of
the prefix still has this property when a terminal recruitment displaces
its v bit. No condition is placed on that final recruitment. -/
def serviced (x m : Bool) (t : Body) : Prop := t.c = x ∧ (t.a ^^ t.b) = m

theorem downstream (m : Bool) (p : Body) (ws : List Body) (h : good m p ws)
    (tail : List Body) :
    ∀ t ∈ ((grow p (ws ++ tail)).drop 1).take ws.length, serviced p.c m t := by
  induction ws generalizing p with
  | nil => simp
  | cons w ws ih =>
    obtain ⟨a,b⟩ := h
    obtain ⟨e,c,_⟩ := inherited m p w a
    have sub := ih _ b
    rw [c] at sub
    rw [List.cons_append, grow, List.drop_succ_cons,List.drop_zero,List.length_cons]
    cases eq : ws ++ tail with
    | nil =>
      rw [grow, List.take_succ_cons]
      intro t ht
      simp only [List.take_nil,List.mem_singleton] at ht
      exact ht ▸ (show serviced p.c m (extend p w).2 from ⟨c,e⟩)
    | cons v vs =>
      rw [eq, grow,List.drop_succ_cons] at sub
      rw [grow, List.take_succ_cons]
      intro t ht
      rcases List.mem_cons.mp ht with h₁|h₁
      · subst t
        exact ⟨c,e⟩
      · exact sub t h₁

def oldError (w : Body) := w.a ^^ w.b

/-- Even when the last contact fails, error bits in the continuing
prefix are recoverable from its displaced v bits and the incoming x. -/
theorem old_errors (m : Bool) (p : Body) (ws : List Body) (h : good m p ws)
    (tail : List Body) :
    ((grow p (ws ++ tail)).take ws.length).map (fun t => m ^^ p.c ^^ t.v) =
      ws.map oldError := by
  induction ws generalizing p with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨a,b⟩ := h
    obtain ⟨_,c,_⟩ := inherited m p w a
    have sub := ih _ b
    rw [c] at sub
    rw [List.cons_append,grow,List.length_cons,List.take_succ_cons,List.map_cons,
      List.map_cons,sub]
    exact congrArg (· :: ws.map oldError) ((accepts m p w).mp a).1.symm

abbrev Choice := Bool × Bool

/-- Two free bits per accepted word. The second is the old report error. -/
def letter (m x y : Bool) (z : Choice) : Body :=
  ⟨z.1,z.1 ^^ z.2,x ^^ y,m ^^ x ^^ z.2⟩

def choice (w : Body) : Choice := (w.a,oldError w)

theorem left_inverse (m x y : Bool) (z : Choice) : choice (letter m x y z) = z := by
  rcases z with ⟨a,b⟩
  simp [choice,letter,oldError]

theorem right_inverse (m : Bool) (p w : Body) :
    admitted m p w ↔ letter m p.c p.v (choice w) = w := by
  rw [accepts]
  rcases p with ⟨a,b,x,y⟩
  rcases w with ⟨i,j,c,v⟩
  simp only [choice,letter,oldError,Body.mk.injEq]
  decide +revert

theorem prefix_iff (m : Bool) (p : Body) (ws : List Body) :
    good m p ws ↔ (ws.map choice).map (letter m p.c p.v) = ws := by
  induction ws generalizing p with
  | nil => exact iff_of_true trivial rfl
  | cons w ws ih =>
    rw [good,List.map_cons,List.map_cons,List.cons.injEq,← right_inverse]
    by_cases ok : admitted m p w
    · obtain ⟨_,c,v⟩ := inherited m p w ok
      have t := ih (extend p w).2
      rw [c,v] at t
      exact and_congr_right' t
    · simp [ok]

/-- Any sequence of old errors is compatible with a single initial
answer. Supplying the other independent bit at each location fixes
the full list of old words uniquely. -/
theorem prescribe (m : Bool) (p : Body) (zs : List Choice) :
    ∃ ws, (good m p ws ∧ ws.map choice = zs) ∧
      ∀ us, good m p us → us.map choice = zs → us = ws := by
  have h : (zs.map (letter m p.c p.v)).map choice = zs := by
    simp [List.map_map,Function.comp_def,left_inverse]
  refine ⟨zs.map (letter m p.c p.v),⟨(prefix_iff _ _ _).mpr (by rw [h]),h⟩,?_⟩
  intro us a b
  simpa only [b] using ((prefix_iff _ _ _).mp a).symm

/-- A conjugacy of input labels reverses the meaning of service. -/
def invert (w : Body) := {w with b := !w.b}

theorem invert_invert (w : Body) : invert (invert w) = w := by simp [invert]

theorem extend_invert (p w : Body) :
    extend (invert p) (invert w) = (invert (extend p w).1,invert (extend p w).2) := by
  simp [extend,invert]

theorem same_port (m : Bool) (p w : Body) :
    port (!m) (invert p).c (extend (invert p) (invert w)).2 =
      port m p.c (extend p w).2 := by
  rw [extend_invert]
  simp [invert,port]

theorem same_route (m : Bool) (p : Body) (ws : List Body) :
    good (!m) (invert p) (ws.map invert) ↔ good m p ws := by
  induction ws generalizing p with
  | nil => exact Iff.rfl
  | cons w ws ih =>
    simp only [List.map_cons,good,admitted,same_port]
    rw [extend_invert]
    exact and_congr_right' (ih _)


/-- All possible old letters, each exactly once. -/
def stock : List Body := [false,true].flatMap fun a =>
  [false,true].flatMap fun b => [false,true].flatMap fun c =>
    [false,true].map fun v => ⟨a,b,c,v⟩

theorem stock_size : stock.Nodup ∧ stock.length = 16 := by decide

theorem stock_exhaustive (w : Body) : w ∈ stock := by
  rcases w with ⟨a,b,c,v⟩
  decide +revert

/-- A class is indexed by the new mismatch m and the original error d.
A letter with a failed carrier is excluded from every class. -/
def sector (x y m d : Bool) : List Body :=
  stock.filter fun w => (w.c == (x ^^ y)) &&
      ((w.a ^^ w.b ^^ x ^^ w.v) == m) && (oldError w == d)

theorem sector_size (x y m d : Bool) : (sector x y m d).length = 2 := by
  decide +revert

theorem sector_spec (p w : Body) (m d : Bool) :
    w ∈ sector p.c p.v m d ↔ admitted m p w ∧ oldError w = d := by
  rw [sector,List.mem_filter,admitted,port_test]
  simp only [stock_exhaustive, true_and,Bool.and_eq_true,beq_iff_eq,extend,oldError]
  rcases p with ⟨a,b,x,y⟩
  rcases w with ⟨i,j,c,v⟩
  simp only
  decide +revert

/-- With overlap R/D between two records, the contact weight for an
eligible report class, multiplied by 2D, is D+R or D−R. There are
two old letters for each assignment of new and old error bits. -/
def mass (x y : Bool) (D R : Int) (m d : Bool) : Int :=
  (sector x y m d).length * (D + R * sign m)

theorem sector_balance (x y : Bool) (D R : Int) :
    let s := mass x y D R
    s false false + s false true + s true false + s true true = 8*D ∧
    s false false + s false true = 4*(D+R) ∧
    s false true = 2*(D+R) ∧ s true false = 2*(D-R) := by
  simp [mass,sector_size,sign, Int.mul_sub]
  omega

/-- One incoming word sees the same total weight when the head is varied. -/
def marked (D R : Int) (w : Body) (x y : Bool) : Int :=
  if w.c = (x ^^ y) then D + R * sign (w.a ^^ w.b ^^ x ^^ w.v) else 0

theorem head_balance (w : Body) (D R : Int) :
    let z := marked D R w
    z false false + z false true + z true false + z true true = 2*D := by
  rcases w with ⟨a,b,c,v⟩
  cases a <;> cases b <;> cases c <;> cases v <;> simp [marked,sign] <;> omega



/-! ## Local capacity
A permutation cannot fit disjointly readable successful sectors for
both inputs into more places than the common success set contains.
Only injectivity and decoding on admitted words are required.
-/

theorem count_subset {α : Type} [DecidableEq α] (xs ys : List α)
    (nd : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hx := sub x (by simp)
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    have h := ih (ys.erase x) b (by
      intro y hy
      have ne : y ≠ x := by intro e; exact a (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub _ (List.mem_cons_of_mem _ hy)))
    have j := List.length_pos_of_mem hx
    rw [List.length_erase_of_mem hx] at h
    simp only [List.length_cons]
    omega

theorem readable_capacity {α β : Type} [DecidableEq β]
    (words : Bool → List α) (success : List β)
    (output : Bool → α → β) (reader : β → Bool)
    (nd : ∀ x, (words x).Nodup)
    (inj : ∀ x i j, output x i = output x j → i = j)
    (lands : ∀ x i, i ∈ words x → output x i ∈ success)
    (reads : ∀ x i, i ∈ words x → reader (output x i) = x) :
    (words false).length + (words true).length ≤ success.length := by
  let out (x : Bool) := (words x).map (output x)
  have clean (x) : (out x).Nodup :=
    List.Pairwise.map _ (fun i j h e => h (inj x i j e)) (nd x)
  have ok (x) (z) (hz : z ∈ out x) : z ∈ success ∧ reader z = x := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact ⟨lands _ _ hw,reads _ _ hw⟩
  have all : (out false ++ out true).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨clean _,clean _,?_⟩
    rintro z h _ h' rfl
    exact Bool.false_ne_true ((ok _ z h).2.symm.trans (ok _ z h').2)
  have h := count_subset _ success all (by
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact (ok _ _ h).1
    · exact (ok _ _ h).1)
  simpa [out] using h

theorem quarter {α β : Type} [DecidableEq β]
    (words : Bool → List α) (success : List β)
    (output : Bool → α → β) (reader : β → Bool)
    (nd : ∀ x, (words x).Nodup)
    (inj : ∀ x i j, output x i = output x j → i = j)
    (lands : ∀ x i, i ∈ words x → output x i ∈ success)
    (reads : ∀ x i, i ∈ words x → reader (output x i) = x)
    (D : Nat) (half : 2 * success.length ≤ D) :
    4 * min (words false).length (words true).length ≤ D := by
  have := readable_capacity words success output reader nd inj lands reads
  omega

/-- Count the displaced v exactly once as part of the accessible word. -/
def outputWord (x y : Bool) (w : Body) : Body :=
  let r := extend ⟨false,false,x,y⟩ w
  {r.2 with v := r.1.v}

theorem output_involution (x y : Bool) (w : Body) :
    outputWord x y (outputWord x y w) = w := by
  rcases w with ⟨a,b,c,v⟩
  simp only [outputWord,extend,Body.mk.injEq]
  decide +revert

def repaired (w : Body) := w.a == w.b

def chosen (y x : Bool) := stock.filter fun w =>
  let t := outputWord x y w
  repaired t && (t.c == x)

theorem full_capacity (y x : Bool) :
    stock.length = 16 ∧ (stock.filter repaired).length = 8 ∧
    (chosen y x).length = 4 ∧
    ∀ w, w ∈ chosen y x ↔ admitted false ⟨false,false,x,y⟩ w := by
  refine ⟨rfl,rfl,by decide +revert,?_⟩
  intro w
  rw [chosen,List.mem_filter,admitted,port_test]
  simp only [stock_exhaustive,true_and,Bool.and_eq_true,beq_iff_eq,outputWord,extend,repaired]
  rcases w with ⟨a,b,c,v⟩
  simp only
  decide +revert

end GrowingPath
