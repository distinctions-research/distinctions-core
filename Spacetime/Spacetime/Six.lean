module

public import Spacetime.Unprepared

@[expose] public section

/-!
# A double transposition from the raw three-position encounter

The definition of scatter and the six-port order are from
Formation/Router.lean, specialized here to the four-name alphabet.
The six calls are written out chronologically. The guards may change
inside a block. No test of guard equality occurs in the device code.
-/

namespace Unprepared.Physical

abbrev Letter := Fin 4
abbrev Targets := Wire → Letter
abbrev State := Guards × Targets
abbrev Block := Letter × Letter × Letter × Letter × Letter

/-- The only action on the three selected registers. -/
def scatter (a b c : Letter) : Letter × Letter × Letter :=
  if a = b then (c,c,a) else if a = c then (b,a,b)
  else if b = c then (b,a,a) else (a,b,c)

/-- The raw encounters visit X, Y, Z, Y, Z, X in that order. -/
def six (a b x y z : Letter) : Block :=
  let (a,b,x) := scatter a b x
  let (a,b,y) := scatter a b y
  let (a,b,z) := scatter a b z
  let (a,b,y) := scatter a b y
  let (a,b,z) := scatter a b z
  let (a,b,x) := scatter a b x
  (a,b,x,y,z)

theorem controlled : ∀ a b x y z : Letter,
    six a b x y z = if a = b then (a,b,y,z,x) else (a,b,x,y,z) := by
  decide +kernel

/-- Write all five outputs back to their original positions. -/
def store (p : Call) (s : State) (out : Block) : State :=
  let (a,b,x,y,z) := out
  ((fun i => if i = p.edge.1 then a else if i = p.edge.2 then b else s.1 i),
   (fun i => if i = p.a then x else if i = p.b then y else if i = p.c then z else s.2 i))

def block (s : State) (p : Call) : State :=
  store p s (six (s.1 p.edge.1) (s.1 p.edge.2) (s.2 p.a) (s.2 p.b) (s.2 p.c))

def valid (p : Call) : Bool :=
  p.a != p.b && p.b != p.c && p.a != p.c && p.edge.1 != p.edge.2

theorem valid_schedule : (tests.flatMap compile).all valid = true := program_size.2.2

/-- The guards are restored as an ordered pair, even when the names coincide. -/
theorem block_correct (g : Guards) (w : Targets) (p : Call) :
    block (g,w) p = (g, fun i => w (p.act g i)) := by
  simp only [block, controlled]
  split <;> apply Prod.ext
  all_goals
    funext i
    simp only [store, Call.act, eqAt, cycle]
    grind

/-- Physical register updates proceed left to right. The position map
looking back to the input consequently composes right to left. -/
theorem execute (ps : List Call) (g : Guards) (w : Targets) :
    ps.foldl block (g,w) = (g, fun i => w (run g ps i)) := by
  induction ps generalizing w with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, block_correct g w p, ih]
    rfl

theorem unconditional_six (g : Guards) (w : Targets) :
    (tests.flatMap compile).foldl block (g,w) = (g, fun i => w (V i)) := by
  rw [execute, on_words]

/-- A single contact in the full nine-register array. -/
abbrev Port := Edge × Wire

def touch (s : State) (port : Port) : State :=
  let r := scatter (s.1 port.1.1) (s.1 port.1.2) (s.2 port.2)
  ((fun i => if i = port.1.1 then r.1 else if i = port.1.2 then r.2.1 else s.1 i),
   (fun i => if i = port.2 then r.2.2 else s.2 i))

def ports (p : Call) : List Port :=
  [(p.edge,p.a), (p.edge,p.b), (p.edge,p.c), (p.edge,p.b), (p.edge,p.c), (p.edge,p.a)]

/-- Reading and writing at every contact is equivalent to processing
the five selected registers together. Distinct ports are essential here. -/
theorem six_on_array (s : State) (p : Call) (hv : valid p = true) :
    (ports p).foldl touch s = block s p := by
  simp only [valid, Bool.and_eq_true, bne_iff_ne] at hv
  obtain ⟨⟨⟨hab,hbc⟩,hac⟩,hij⟩ := hv
  simp only [ports, List.foldl_cons, List.foldl_nil, touch, block, store, six,
    hab, hbc, hac, Ne.symm hab, Ne.symm hbc, Ne.symm hac, Ne.symm hij,
    ↓reduceIte]
  apply Prod.ext <;> funext i
  · by_cases h : i = p.edge.1 <;> by_cases k : i = p.edge.2 <;>
      simp only [h, k, ↓reduceIte]
  · by_cases h : i = p.a <;> by_cases k : i = p.b <;> by_cases l : i = p.c <;>
      simp only [h, k, l, ↓reduceIte] <;> grind

theorem flatten (ps : List Call) (hv : ps.all valid = true) (s : State) :
    (ps.flatMap ports).foldl touch s = ps.foldl block s := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hv
    rw [List.flatMap_cons, List.foldl_append, six_on_array _ _ hv.1, ih hv.2, List.foldl_cons]

/-- A fixed sequence of guard-pair and target addresses. -/
def schedule : List Port := (tests.flatMap compile).flatMap ports

theorem schedule_length : schedule.length = 480 := by decide +kernel

/-- The complete chronological device. It uses only the raw encounter
on three positions at a time. Guard and target inputs are unrestricted. -/
theorem unconditional_480 (g : Guards) (w : Targets) :
    schedule.foldl touch (g,w) = (g, fun i => w (V i)) := by
  unfold schedule
  rw [flatten _ valid_schedule, unconditional_six]

#print axioms controlled
#print axioms valid_schedule
#print axioms block_correct
#print axioms execute
#print axioms unconditional_six
#print axioms six_on_array
#print axioms flatten
#print axioms schedule_length
#print axioms unconditional_480

end Unprepared.Physical
