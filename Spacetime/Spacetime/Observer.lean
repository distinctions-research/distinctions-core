module

public import Std

@[expose] public section

/-!
# ReturnHome IX. When ordinary service exposes an earlier difference

A common input word drives two alternative histories. Reversibility means
every letter has an available inverse. A response is the ordinary output of
the device. No external test, new transition or comparison register is
added. Equality below compares counterfactual runs in the proof.
-/
namespace ReturnHome.Observer

structure Device (S A O : Type) where
  step : S → A → S
  read : S → O
  undo : A → A
  reverse : ∀ s a, step (step s a) (undo a) = s

namespace Device
variable {S A O : Type} (M : Device S A O)

def run (s : S) (w : List A) := w.foldl M.step s
def back (w : List A) := w.reverse.map M.undo
def response (s : S) (w : List A) := M.read (M.run s w)
def same (s t : S) := ∀ w, M.response s w = M.response t w

def trace (s : S) : List A → List O
  | [] => [M.read s]
  | a::w => M.read s :: trace (M.step s a) w

@[simp] theorem run_nil (s : S) : M.run s [] = s := rfl
@[simp] theorem run_cons (s : S) (a : A) (w : List A) :
    M.run s (a::w) = M.run (M.step s a) w := rfl
theorem run_append (s : S) (u v : List A) :
    M.run s (u++v) = M.run (M.run s u) v := List.foldl_append
theorem response_append (s : S) (u v : List A) :
    M.response s (u++v) = M.response (M.run s u) v := by
  simp only [response,run_append]

@[simp] theorem restore (w : List A) (s : S) : M.run (M.run s w) (M.back w) = s := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    have e : M.back (a::w) = M.back w ++ [M.undo a] := by simp [back]
    rw [e,run_cons,run_append,ih,run_cons,run_nil,M.reverse]

theorem move_same {s t : S} (h : M.same s t) (w : List A) :
    M.same (M.run s w) (M.run t w) := by
  intro v
  simpa only [response_append] using h (w++v)

/-- The entire observational quotient, including currently silent
differences, is transported injectively by every common history. -/
theorem cancel (s t : S) (w : List A) :
    M.same (M.run s w) (M.run t w) ↔ M.same s t := by
  constructor
  · intro h
    simpa using M.move_same h (M.back w)
  · intro h
    exact M.move_same h w

theorem initial_read {s t : S} {w : List A}
    (h : M.trace s w = M.trace t w) : M.read s = M.read t := by
  cases w <;> simp [trace] at h <;> simp_all

theorem last_read {s t : S} {w : List A}
    (h : M.trace s w = M.trace t w) : M.response s w = M.response t w := by
  induction w generalizing s t with
  | nil => simpa [trace,response] using h
  | cons a w ih =>
    exact ih (List.cons.inj h).2

theorem trace_append (s t : S) (p q : List A) :
    M.trace s (p++q) = M.trace t (p++q) ↔
      M.trace s p = M.trace t p ∧ M.trace (M.run s p) q = M.trace (M.run t p) q := by
  induction p generalizing s t with
  | nil =>
    simp only [List.nil_append,run_nil,trace,List.cons.injEq,and_true]
    exact ⟨fun h => ⟨M.initial_read h,h⟩,And.right⟩
  | cons a p ih =>
    simp only [List.cons_append,trace,List.cons.injEq,run_cons,ih,and_assoc]

theorem same_trace {s t : S} (h : M.same s t) (w : List A) :
    M.trace s w = M.trace t w := by
  induction w generalizing s t with
  | nil => simpa [response,trace] using h []
  | cons a w ih =>
    have hi : M.read s = M.read t := h []
    rw [trace,trace,hi]
    exact congrArg (List.cons (M.read t)) (ih (M.move_same h [a]))

def restores (w : List A) := ∀ s, M.run s w = s
def covers (w : List A) (x y : S) := M.trace x w = M.trace y w → M.same x y

theorem one_probe (s t : S) : ∃ w, M.restores w ∧ M.covers w s t := by
  by_cases h : M.same s t
  · exact ⟨[],fun _ => rfl,fun _ => h⟩
  obtain ⟨w,hw⟩ := Classical.not_forall.mp h
  refine ⟨w ++ M.back w,fun x => by rw [run_append,restore],?_⟩
  intro he
  have prefixEq := ((M.trace_append s t w _).mp he).1
  exact False.elim (hw (M.last_read prefixEq))

theorem collect (pairs : List (S × S)) :
    ∃ w, M.restores w ∧ ∀ p ∈ pairs, M.covers w p.1 p.2 := by
  induction pairs with
  | nil => exact ⟨[],fun _ => rfl,by simp⟩
  | cons p ps ih =>
    obtain ⟨u,hu,hit⟩ := M.one_probe p.1 p.2
    obtain ⟨v,hv,rest⟩ := ih
    refine ⟨u++v,fun x => by rw [run_append,hu,hv],?_⟩
    intro q hq he
    obtain ⟨l,r⟩ := (M.trace_append _ _ u v).mp he
    rcases List.mem_cons.mp hq with eq|mem
    · subst q
      exact hit l
    · rw [hu,hu] at r
      exact rest q mem r

def universal (w : List A) :=
  ∀ s t p, M.trace (M.run s p) w = M.trace (M.run t p) w ↔ M.same s t

/-- The finite list is a proof of finiteness, not a new input port.
A single word works simultaneously for every pair and after every prefix. -/
theorem common_word (states : List S) (full : ∀ s, s ∈ states) :
    ∃ w, M.restores w ∧ M.universal w := by
  obtain ⟨w,hr,hc⟩ := M.collect (states.flatMap fun s => states.map fun t => (s,t))
  have all (s t : S) : M.covers w s t :=
    hc (s,t) (List.mem_flatMap.mpr ⟨s,full s,List.mem_map.mpr ⟨t,full t,rfl⟩⟩)
  refine ⟨w,hr,?_⟩
  intro s t p
  rw [← M.cancel s t p]
  exact ⟨all _ _,fun h => M.same_trace h w⟩

/-- There is a first ordinary contact whose next read differs, even
though all reads through its input state agreed. -/
theorem first_difference {s t : S} {w : List A}
    (h : M.read s = M.read t) (different : M.trace s w ≠ M.trace t w) :
    ∃ p a q, w = p ++ a::q ∧ M.trace s p = M.trace t p ∧
      M.read (M.step (M.run s p) a) ≠ M.read (M.step (M.run t p) a) := by
  induction w generalizing s t with
  | nil => simp [trace,h] at different
  | cons a w ih =>
    by_cases n : M.read (M.step s a) = M.read (M.step t a)
    · have bad : M.trace (M.step s a) w ≠ M.trace (M.step t a) w := by
        simpa [trace,h] using different
      obtain ⟨p,b,q,hw,eq,d⟩ := ih n bad
      exact ⟨a::p,b,q,by simp [hw],by simp [trace,h,eq],d⟩
    · exact ⟨[],a,w,rfl,by simp [trace,h],n⟩

/-- If the next answer factors through a proposed local input, the
first separating contact must receive different values at that input.
It suffices that ordinary service contains the universal word. -/
theorem forced_access {P : Type} (port : S → A → P) (respond : O → A → P → O)
    (uses : ∀ s a, M.read (M.step s a) = respond (M.read s) a (port s a))
    {s t : S} (h : M.read s = M.read t) (diff : ¬M.same s t)
    {w : List A} (univ : M.universal w) (past : List A) :
    ∃ p a q, past ++ w = p ++ a::q ∧ M.trace s p = M.trace t p ∧
      port (M.run s p) a ≠ port (M.run t p) a ∧
      M.read (M.step (M.run s p) a) ≠ M.read (M.step (M.run t p) a) := by
  have bad : M.trace s (past++w) ≠ M.trace t (past++w) :=
    fun e => diff ((univ s t past).mp (((M.trace_append s t past w).mp e).2))
  obtain ⟨p,a,q,eq,e,d⟩ := M.first_difference h bad
  refine ⟨p,a,q,eq,e,?_,d⟩
  intro samePort
  have sameNow : M.read (M.run s p) = M.read (M.run t p) := M.last_read e
  exact d (by rw [uses,uses,sameNow,samePort])

def segment (X : Nat → A) (n : Nat) := (List.range n).map X

/-- The specified word occurs as a contiguous block arbitrarily late. -/
def recurrent (X : Nat → A) (w : List A) :=
  ∀ N, ∃ p : List A, N ≤ p.length ∧ segment X (p.length+w.length) = p++w

theorem prefix_segment (X : Nat → A) (n : Nat) {p q : List A}
    (h : segment X n = p++q) : segment X p.length = p := by
  have len : n = p.length + q.length := by
    simpa [segment] using congrArg List.length h
  have cut := congrArg (List.take p.length) h
  simpa only [segment, ← List.map_take, List.take_range,Nat.min_eq_left
    (show p.length ≤ n by omega),List.take_left] using cut

theorem trace_from_prefix (s t : S) (w : List A)
    (h : ∀ p q, w = p++q → M.response s p = M.response t p) :
    M.trace s w = M.trace t w := by
  induction w generalizing s t with
  | nil => simpa [trace,response] using h [] [] rfl
  | cons a w ih =>
    have current : M.read s = M.read t := h [] _ rfl
    rw [trace,trace,current]
    exact congrArg (List.cons (M.read t)) (ih _ _ (fun p q e =>
      h (a::p) q (by simp [e])))

/-- On any stream with recurrent diagnostic word, eventual agreement is
equivalent to equality of all possible future response functions. -/
theorem recurrent_test {w : List A} (univ : M.universal w) (X : Nat → A)
    (recurs : recurrent X w) (s t : S) :
    M.same s t ↔ ∃ N, ∀ n, N ≤ n →
      M.response s (segment X n) = M.response t (segment X n) := by
  constructor
  · exact fun h => ⟨0,fun _ _ => h _⟩
  · rintro ⟨N,he⟩
    obtain ⟨p,hp,e⟩ := recurs N
    apply (univ s t p).mp
    apply M.trace_from_prefix
    intro u v hv
    rw [hv,← List.append_assoc] at e
    have part := prefix_segment X _ e
    have hit := he (p++u).length (by simp; omega)
    rw [part,response_append] at hit
    simpa only [response_append] using hit

/-- A minimal realization has no distinct states with the same
future behavior. Its universal trace identifies every physical state. -/
def minimal := ∀ s t, M.same s t → s = t
theorem identifies {w : List A} (univ : M.universal w) (small : M.minimal)
    (past : List A) : Function.Injective (fun s => M.trace (M.run s past) w) :=
  fun {s t} h => small s t ((univ s t past).mp h)

theorem same_refl (s : S) : M.same s s := fun _ => rfl
theorem same_symm {s t : S} (h : M.same s t) : M.same t s := fun w => (h w).symm
theorem same_trans {s t u : S} (h : M.same s t) (k : M.same t u) :
    M.same s u := fun w => (h w).trans (k w)

theorem run_inj (w : List A) : Function.Injective (fun s => M.run s w) := by
  intro s t h
  have r := congrArg (fun x => M.run x (M.back w)) h
  simpa using r

@[simp] theorem forward (s : S) (w : List A) : M.run (M.run s (M.back w)) w = s := by
  apply M.run_inj (M.back w)
  exact M.restore w _

/-! ## Two operational sectors at one visible place

The visible place is separate from the ordinary response. It is unifilar
when a common letter determines the next visible place independently of
the hidden state. Only the selected base fiber is assumed binary.
-/
variable {V : Type} (place : S → V)
def unifilar := ∀ s t, place s = place t → ∀ a, place (M.step s a) = place (M.step t a)
def binary (x y : S) := place x = place y ∧ ¬M.same x y ∧
  ∀ t, place t = place x → M.same t x ∨ M.same t y

theorem visible {s t : S} (fixed : M.unifilar place) (h : place s = place t)
    (w : List A) : place (M.run s w) = place (M.run t w) := by
  induction w generalizing s t with
  | nil => exact h
  | cons a w ih => exact ih (fixed s t h a)

/-- A closed route either fixes or exchanges both operational sectors.
No assumption is made on the cardinality inside each sector. -/
theorem loop_action {x y : S} (fixed : M.unifilar place)
    (two : M.binary place x y) {w : List A} (backAt : place (M.run x w) = place x) :
    (M.same (M.run x w) x ∧ M.same (M.run y w) y) ∨
    (M.same (M.run x w) y ∧ M.same (M.run y w) x) := by
  have hy : place (M.run y w) = place x :=
    (M.visible place fixed two.1 w).symm.trans backAt
  have ne : ¬M.same (M.run x w) (M.run y w) :=
    fun h => two.2.1 ((M.cancel x y w).mp h)
  rcases two.2.2 _ backAt with a|a <;> rcases two.2.2 _ hy with b|b
  · exact False.elim (ne (M.same_trans a (M.same_symm b)))
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨a,b⟩
  · exact False.elim (ne (M.same_trans a (M.same_symm b)))

def minus (x y : S) (u v : List A) := M.same (M.run x (u ++ M.back v)) y

theorem pull {s t : S} {u v : List A} :
    M.same (M.run s (u ++ M.back v)) t ↔ M.same (M.run s u) (M.run t v) := by
  rw [← M.cancel _ _ v,run_append,forward]

theorem routes {x y : S} (fixed : M.unifilar place)
    (two : M.binary place x y) {u v : List A}
    (meet : place (M.run x u) = place (M.run x v)) :
    (M.same (M.run x u) (M.run x v) ∧ M.same (M.run y u) (M.run y v)) ∨
    (M.same (M.run x u) (M.run y v) ∧ M.same (M.run y u) (M.run x v)) := by
  have backAt : place (M.run x (u ++ M.back v)) = place x := by
    rw [run_append]
    simpa using M.visible place fixed meet (M.back v)
  have act := M.loop_action place fixed two backAt
  simpa only [M.pull] using act

/-- The sign is intrinsic to future behavior. Any usable suffix exhibits
the same exchange, independently of the selected binary read. -/
theorem sign_iff {x y : S} (fixed : M.unifilar place)
    (two : M.binary place x y) {u v : List A}
    (meet : place (M.run x u) = place (M.run x v)) :
    M.minus x y u v ↔ ¬M.same (M.run x u) (M.run x v) := by
  unfold minus
  rw [M.pull]
  constructor
  · intro exchanged equal
    exact two.2.1 ((M.cancel x y v).mp (M.same_trans (M.same_symm equal) exchanged))
  · intro diff
    exact (M.routes place fixed two meet).elim (fun h => False.elim (diff h.1)) And.left

theorem forced_sign {x y : S} (fixed : M.unifilar place)
    (two : M.binary place x y) {u v : List A}
    (meet : place (M.run x u) = place (M.run x v)) (z : List A) :
    M.response x (u++z) ≠ M.response x (v++z) ↔
      M.minus x y u v ∧ M.response x (v++z) ≠ M.response y (v++z) := by
  simp only [response_append]
  rcases M.routes place fixed two meet with h|h
  · have pos : ¬M.minus x y u v := fun hm => (M.sign_iff place fixed two meet).mp hm h.1
    simp [h.1 z,pos]
  · have neg : M.minus x y u v := M.pull.mpr h.1
    simp [h.1 z,neg,ne_comm]

/-- Comparing three routes, minus signs compose by exclusive or. -/
theorem route_triangle {x y : S} (fixed : M.unifilar place)
    (two : M.binary place x y) {u v w : List A}
    (uv : place (M.run x u) = place (M.run x v))
    (vw : place (M.run x v) = place (M.run x w)) :
    M.minus x y u w ↔
      (M.minus x y u v ∧ ¬M.minus x y v w) ∨ (¬M.minus x y u v ∧ M.minus x y v w) := by
  rw [M.sign_iff place fixed two (uv.trans vw), M.sign_iff place fixed two uv,
      M.sign_iff place fixed two vw]
  by_cases a : M.same (M.run x u) (M.run x v)
  · by_cases b : M.same (M.run x v) (M.run x w)
    · simp [a,b,M.same_trans a b]
    · have c : ¬M.same (M.run x u) (M.run x w) :=
        fun h => b (M.same_trans (M.same_symm a) h)
      simp [a,b,c]
  · by_cases b : M.same (M.run x v) (M.run x w)
    · have c : ¬M.same (M.run x u) (M.run x w) :=
        fun h => a (M.same_trans h (M.same_symm b))
      simp [a,b,c]
    · have c : M.same (M.run x u) (M.run y v) :=
        (M.routes place fixed two uv).elim (fun h => False.elim (a h.1)) And.left
      have d : M.same (M.run y v) (M.run x w) :=
        (M.routes place fixed two vw).elim (fun h => False.elim (b h.1)) And.right
      simp [a,b,M.same_trans c d]

end Device

/-! ## Six phases, two directions and one answer pulse

Visible place forgets which of two sheets the device occupies. Reading is
a pulse only in phase zero. The device has no independent comparison gate.
-/
namespace Example
open Device

def dial : Device (Fin 6) Bool Bool where
  step s a := if a then s + 1 else s + 5
  read s := s == 0
  undo a := !a
  reverse := by decide +kernel

def place (s : Fin 6) := s.val % 3

theorem detect : ∀ s t : Fin 6,
    dial.trace s [true,true,true,true,true] =
      dial.trace t [true,true,true,true,true] → s = t := by decide +kernel

theorem minimal : dial.minimal := by
  intro s t h
  exact detect s t (dial.same_trace h _)

theorem fixed : dial.unifilar place := by
  unfold unifilar
  decide +kernel

theorem sectors : dial.binary place 1 4 := by
  refine ⟨rfl,fun h => ?_,?_⟩
  · have bad : (1 : Fin 6) = 4 := minimal _ _ h
    contradiction
  · have all : ∀ s : Fin 6, place s = place 1 → s = 1 ∨ s = 4 := by decide +kernel
    intro s hs
    rcases all s hs with rfl|rfl
    · exact .inl (dial.same_refl _)
    · exact .inr (dial.same_refl _)

theorem negative : dial.minus 1 4 [true,true,true] [] := by
  have eq : dial.run 1 ([true,true,true] ++ dial.back []) = 4 := by decide +kernel
  unfold minus
  rw [eq]
  exact dial.same_refl _

theorem effect :
    dial.response 1 [true,true,true] = dial.response 1 [] ∧
    dial.response 1 [true,true,true,true,true] ≠ dial.response 1 [true,true] := by
  decide +kernel

def alternating (n : Nat) := n % 2 == 0

theorem each_recurs (a : Bool) (N : Nat) : ∃ n, N ≤ n ∧ alternating n = a := by
  cases a
  · exact ⟨2*N+1,by omega,by simp [alternating]⟩
  · exact ⟨2*N,by omega,by simp [alternating]⟩

theorem oscillates (s : Fin 6) (n : Nat) :
    dial.run s (segment alternating n) =
      if n % 2 = 0 then s else dial.step s true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : segment alternating (n+1) = segment alternating n ++ [alternating n] := by
      simp [segment,List.range_succ]
    rw [eq,run_append,ih,run_cons,run_nil]
    by_cases hn : n % 2 = 0
    · simp [hn,alternating,show (n+1)%2 ≠ 0 by omega]
    · have r : dial.step (dial.step s true) false = s := dial.reverse s true
      simp [alternating,show n%2 = 1 by omega,show (n+1)%2 = 0 by omega,r]

theorem blind (n : Nat) :
    dial.response 1 (segment alternating n) = dial.response 4 (segment alternating n) := by
  unfold response
  rw [oscillates,oscillates]
  split <;> decide +kernel

end Example

namespace Device
variable {S A O : Type} (M : Device S A O)

/-- Removing repeated ordered pairs yields a finite search horizon.
The bound is convenient and need not be optimal. -/
theorem shorten (s t : S) (w : List A) (seen : List (S × S))
    (visits : ∀ p q, w = p++q → (M.run s p,M.run t p) ∈ seen)
    (diff : M.response s w ≠ M.response t w) :
    ∃ z, z.length < seen.length ∧ M.response s z ≠ M.response t z := by
  classical
  have start : (s,t) ∈ seen := visits [] _ rfl
  cases orig : w with
  | nil =>
    rw [orig] at diff
    exact ⟨[],by simpa using List.length_pos_of_mem start,diff⟩
  | cons a w =>
    rw [orig] at diff visits
    let s' := M.step s a
    let t' := M.step t a
    have bound (p q) (e : w = p++q) :
        (M.run s' p,M.run t' p) ∈ seen :=
      visits (a::p) q (by simp [e])
    have bad : M.response s' w ≠ M.response t' w := diff
    by_cases cycle : ∃ p q, w = p++q ∧ (M.run s' p,M.run t' p) = (s,t)
    · obtain ⟨p,q,eq,c⟩ := cycle
      have cs := (Prod.mk.inj c).1
      have ct := (Prod.mk.inj c).2
      rw [eq,response_append,response_append,cs,ct] at bad
      have next (u v) (e : q = u++v) : (M.run s u,M.run t u) ∈ seen := by
        have h := bound (p++u) v (by rw [eq,e,List.append_assoc])
        rw [run_append,run_append,cs,ct] at h
        exact h
      exact shorten s t q seen next bad
    · have smaller (p q) (e : w = p++q) :
          (M.run s' p,M.run t' p) ∈ seen.erase (s,t) := by
        have ne : (M.run s' p,M.run t' p) ≠ (s,t) := fun h => cycle ⟨p,q,e,h⟩
        exact (List.mem_erase_of_ne ne).mpr (bound p q e)
      obtain ⟨z,hz,d⟩ := shorten s' t' w _ smaller bad
      rw [List.length_erase_of_mem start] at hz
      exact ⟨a::z,by simp only [List.length_cons]; omega,d⟩
termination_by w.length
decreasing_by
  all_goals simp_wf
  all_goals rw [orig,List.length_cons]
  all_goals try rw [eq,List.length_append]
  all_goals omega

def square (states : List S) : List (S × S) :=
  states.flatMap fun s => states.map fun t => (s,t)

theorem square_size (states : List S) :
    (square states).length = states.length * states.length := by
  have aux (l : List S) :
      (l.flatMap fun s => states.map fun t => (s,t)).length = l.length * states.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih,
        Nat.add_mul,Nat.one_mul]
      omega
  exact aux states

theorem finite_test (states : List S) (full : ∀ s, s ∈ states) (s t : S) :
    M.same s t ↔ ∀ w, w.length < states.length * states.length →
      M.response s w = M.response t w := by
  constructor
  · exact fun h w _ => h w
  · intro h w
    apply Classical.byContradiction
    intro d
    have visits (p q) (_ : w = p++q) : (M.run s p,M.run t p) ∈ square states :=
      List.mem_flatMap.mpr ⟨_,full _,List.mem_map.mpr ⟨_,full _,rfl⟩⟩
    obtain ⟨z,hz,e⟩ := M.shorten s t w _ visits d
    rw [square_size] at hz
    exact e (h z hz)

theorem bounded_word (states : List S) (full : ∀ s, s ∈ states) :
    ∃ w, M.restores w ∧ M.universal w ∧ w.length ≤ 2 * (states.length * states.length) *
      (states.length * states.length) := by
  let B := states.length * states.length
  have probe (s t : S) : ∃ w, M.restores w ∧ M.covers w s t ∧ w.length ≤ 2*B := by
    by_cases h : M.same s t
    · exact ⟨[],fun _ => rfl,fun _ => h,Nat.zero_le _⟩
    have fails := mt (M.finite_test states full s t).mpr h
    obtain ⟨z,n⟩ := Classical.not_forall.mp fails
    have bound : z.length < B := by
      apply Classical.byContradiction
      exact fun hb => n (fun hz => False.elim (hb hz))
    have d : M.response s z ≠ M.response t z := fun e => n (fun _ => e)
    refine ⟨z++M.back z,fun x => by rw [run_append,restore],?_,?_⟩
    · exact fun ht => False.elim (d (M.last_read ((M.trace_append _ _ _ _).mp ht).1))
    · simp only [List.length_append,back,List.length_map,List.length_reverse]
      omega
  have many (ps : List (S × S)) :
      ∃ w, M.restores w ∧ (∀ p ∈ ps, M.covers w p.1 p.2) ∧ w.length ≤ 2*B*ps.length := by
    induction ps with
    | nil => exact ⟨[],fun _ => rfl,by simp,Nat.zero_le _⟩
    | cons p ps ih =>
      obtain ⟨u,hu,hit,su⟩ := probe p.1 p.2
      obtain ⟨v,hv,rest,sv⟩ := ih
      refine ⟨u++v,fun x => by rw [run_append,hu,hv],?_,?_⟩
      · intro q hq he
        obtain ⟨l,r⟩ := (M.trace_append _ _ u v).mp he
        rcases List.mem_cons.mp hq with eq|mem
        · subst q
          exact hit l
        · rw [hu,hu] at r
          exact rest q mem r
      · rw [List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
        omega
  obtain ⟨w,hr,hc,len⟩ := many (square states)
  rw [square_size] at len
  have all (s t : S) : M.covers w s t :=
    hc (s,t) (List.mem_flatMap.mpr ⟨s,full s,List.mem_map.mpr ⟨t,full t,rfl⟩⟩)
  refine ⟨w,hr,?_,len⟩
  intro s t p
  rw [← M.cancel s t p]
  exact ⟨all _ _,fun h => M.same_trace h w⟩


/-- A restoring diagnostic is silent at its endpoint for any pair with
the same initial read. The forced distinction can be entirely transient. -/
theorem terminal_silence {w : List A} (restored : M.restores w) {s t : S}
    (h : M.read s = M.read t) : M.response s w = M.response t w := by
  rw [response,response,restored,restored,h]

/-- An alternative operation commuting with ordinary work and invisible
at every immediate read acts trivially on the operational quotient. -/
theorem invisible (D : S → S) (comm : ∀ s a, D (M.step s a) = M.step (D s) a)
    (silent : ∀ s, M.read (D s) = M.read s) (s : S) : M.same (D s) s := by
  intro w
  have h : M.run (D s) w = D (M.run s w) := by
    induction w generalizing s with
    | nil => rfl
    | cons a w ih => rw [run_cons,run_cons,← comm,ih]
  rw [response,response,h,silent]

theorem rigid (small : M.minimal) (D : S → S)
    (comm : ∀ s a, D (M.step s a) = M.step (D s) a)
    (silent : ∀ s, M.read (D s) = M.read s) : D = id :=
  funext fun s => small _ _ (M.invisible D comm silent s)

#print axioms cancel
#print axioms finite_test
#print axioms bounded_word
#print axioms forced_access
#print axioms recurrent_test
#print axioms identifies
#print axioms loop_action
#print axioms forced_sign
#print axioms route_triangle
#print axioms terminal_silence
#print axioms rigid
#print axioms Example.minimal
#print axioms Example.negative
#print axioms Example.effect
#print axioms Example.each_recurs
#print axioms Example.blind

end Device
end ReturnHome.Observer
