module

public import Std

@[expose] public section

/-!
# When work remembers the order of decisions

The Order of Two Repairs, DCCCLXXXIV and DCCCLXXXV. All trit operations
are modulo three. The sign bit true selects a positive increment.
-/
namespace Chronology
abbrev T := Fin 3

def signed (e : Bool) (p : T) := if e then p else 0-p
def advance (e : Bool) (p h : T) := h + signed e p
def answer (e : Bool) (p h : T) := h - signed e p
def act (a h : T) := 0-h-a

theorem eliminate (e : Bool) (p h : T) :
    advance e p h = act (answer e p h) h := by revert h p e; decide

theorem reverse (e : Bool) (p h : T) :
    advance (!e) p (advance e p h) = h ∧ answer (!e) p (advance e p h) = answer e p h := by
  revert h p e; decide

theorem involution (a h : T) : act a (act a h) = h := by revert h a; decide

theorem two (a b h : T) : act b (act a h) = h+a-b := by revert h b a; decide

theorem order (a b h : T) : act b (act a h) = act a (act b h) ↔ a = b := by
  revert h b a; decide

def run (h : T) : List T → T
  | [] => h
  | a::xs => run (act a h) xs

theorem append_run (h : T) (xs ys : List T) :
    run h (xs ++ ys) = run (run h xs) ys := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih => exact ih (act x h)

theorem run_inj (xs : List T) (h g : T) : run h xs = run g xs ↔ h = g := by
  induction xs generalizing h g with
  | nil => exact Iff.rfl
  | cons a xs ih =>
    rw [run,run, ih]
    exact ⟨fun e => by simpa only [involution] using congrArg (act a) e,congrArg _⟩

def parity : List T → Bool
  | [] => false
  | _::xs => !parity xs

theorem affine (xs : List T) (h : T) : run h xs =
    if parity xs then run 0 xs - h else run 0 xs + h := by
  induction xs generalizing h with
  | nil => revert h; decide
  | cons a xs ih =>
    rw [run,run,ih (act a h),ih (act a 0),parity]
    generalize run 0 xs = r
    generalize parity xs = d
    revert d r h
    exact (by decide : ∀ a h r : T, ∀ d : Bool,
      (if d then r - act a h else r + act a h) =
      if !d then (if d then r - act a 0 else r + act a 0) - h
      else (if d then r - act a 0 else r + act a 0) + h) a

theorem swap (pre mid post : List T) (a b h : T) :
    run h (pre ++ (a :: (mid ++ (b :: post)))) =
    run h (pre ++ (b :: (mid ++ (a :: post)))) ↔ a = b ∨ parity mid = true := by
  rw [append_run,append_run h pre,run,append_run _ mid,run,run,append_run _ mid,
      run,run_inj,affine mid,affine mid (act b (run h pre))]
  generalize run h pre = g
  generalize run 0 mid = r
  generalize parity mid = d
  revert d r g b a
  decide

def history (h : T) (e : Bool) (n f : T) :=
  (h + signed e n + signed e f, h - signed e n)

theorem read_by_reverse (e : Bool) (n f h : T) :
    history h e n f = (answer (!e) f (advance e n h), answer e n h) := by
  revert h f n e; decide

theorem actual_order (e : Bool) (n f h : T) :
    history (advance (!e) n (advance e f h)) e n f =
      (answer e f h, answer (!e) n (advance e f h)) := by
  revert h f n e; decide

def recover (h : T) (e : Bool) (z : T × T) :=
  let n := signed e (h-z.2)
  (n, signed e (z.1-h-signed e n))

theorem recover_inputs (h : T) (e : Bool) (n f : T) :
    recover h e (history h e n f) = (n,f) := by revert f n e h; decide

theorem all_histories (h : T) (e : Bool) (a b : T) :
    history h e (recover h e (a,b)).1 (recover h e (a,b)).2 = (a,b) := by
  revert b a e h; decide

theorem missing_near (h : T) (e : Bool) (f q : T) :
    ∀ n, (history h e n f).1 = q ↔ n = signed e (q-h-signed e f) := by
  revert q f e h; decide

theorem next_answer (e : Bool) (p : T) (pre mid post : List T) (a b h : T) :
    answer e p (run h (pre ++ (a :: (mid ++ (b :: post))))) =
    answer e p (run h (pre ++ (b :: (mid ++ (a :: post))))) ↔ a = b ∨ parity mid = true := by
  have inj : ∀ e p h g, answer e p h = answer e p g ↔ h = g := by decide
  rw [inj,swap]

/-! Use a distinguished row and column, each indexed by none.
The full first row and the rest of the first column are independent
coordinates for arbitrary additive tables on these nonempty sets. -/

variable {I J : Type}
abbrev Table (I J : Type) := Option I → Option J → T
abbrev Data (I J : Type) := (Option J → T) × (I → T)

def additive (Q : Table I J) := ∃ (f : Option I → T) (g : Option J → T), ∀ i j, Q i j = (f i : T) + g j

def extract (Q : Table I J) : Data I J := (Q none,fun i => Q (some i) none)

def row (d : Data I J) : Option I → T
  | none => 0
  | some i => d.2 i - d.1 none

def build (d : Data I J) : Table I J := fun i j => row d i + d.1 j

theorem free (d : Data I J) : additive (build d) := ⟨row d,d.1,fun _ _ => rfl⟩

theorem reconstruct (Q : Table I J) (h : additive Q) : build (extract Q) = Q := by
  obtain ⟨f,g,w⟩ := h
  have diff : ∀ a b c d : T, (a+b)-(c+b)+(c+d) = a+d := by decide
  funext i j
  cases i with
  | none => exact (by decide : ∀ x : T, 0+x = x) (Q none j)
  | some i =>
    simp only [build,row,extract,w]
    exact diff _ _ _ _

theorem independent (d : Data I J) : extract (build d) = d := by
  apply Prod.ext
  · funext j
    exact (by decide : ∀ x : T, 0+x=x) (d.1 j)
  · funext i
    exact (tritcancel (d.2 i) (d.1 none))
where
  tritcancel : ∀ x y : T, x-y+y=x := by decide

theorem equal_entries (Q R : Table I J) (h : additive Q) (k : additive R) :
    Q = R ↔ extract Q = extract R := by
  refine ⟨congrArg _,fun e => ?_⟩
  rw [← reconstruct Q h,e,reconstruct R k]

end Chronology
