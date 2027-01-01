module

public import Std

@[expose] public section

/-!
ContactHistory.lean

Part I. Earlier successful services constrain, but never choose,
the orientation of each connected component. A source and a later
delivery can be selected after the earlier contacts.

Part II. Anonymous local encounters act on occupied carriers. The
response is computed over all histories, including failed crossings.
-/
namespace ContactHistory
variable {V : Type}

abbrev Word (V : Type) := V → Bool
abbrev Edge (V : Type) := V × V
abbrev History (V : Type) := List (Edge V)

def cut (b : Word V) (u v : V) := b u ^^ b v
def Fits (H : History V) (b : Word V) := ∀ u v, (u,v) ∈ H → cut b u v = true
def Touch (H : History V) (u v : V) := (u,v) ∈ H ∨ (v,u) ∈ H

inductive Walk (H : History V) : V → V → Prop
 | refl (x : V) : Walk H x x
 | one {x y : V} : Touch H x y → Walk H x y
 | rev {x y : V} : Walk H x y → Walk H y x
 | join {x y z : V} : Walk H x y → Walk H y z → Walk H x z

def Fixed (H : History V) (x y : V) :=
  ∀ a b, Fits H a → Fits H b → cut a x y = cut b x y

def Opposed (H : History V) (x y : V) :=
  ∀ b, Fits H b → cut b x y = true

variable {H : History V} {a b : Word V} {x y z : V}

theorem flipped (b : Word V) (x y : V) : cut b x y = cut b y x :=
  Bool.xor_comm _ _

theorem splice (b : Word V) (x y z : V) :
    cut b x z = (cut b x y ^^ cut b y z) := by
  unfold cut
  cases b x <;> cases b y <;> cases b z <;> rfl

theorem reverse_touch (h : Touch H x y) : Touch H y x := Or.symm h

theorem actual (f : Fits H b) (h : Touch H x y) : cut b x y = true := by
  rcases h with h|h
  · exact f _ _ h
  · rw [flipped]
    exact f _ _ h

theorem distinct (f : Fits H b) (h : Touch H x y) : x ≠ y := by
  intro eq
  subst y
  have t := actual f h
  simp [cut] at t

theorem along (w : Walk H x y) : Fixed H x y := by
  intro c d hc hd
  induction w with
  | refl => simp [cut]
  | one h => rw [actual hc h, actual hd h]
  | rev _ ih => exact (flipped _ _ _).trans (ih.trans (flipped _ _ _))
  | @join i j k _ _ ih ik => rw [splice c i j k, splice d i j k, ih, ik]

noncomputable def invert (H : History V) (x : V) (b : Word V) : Word V := by
  classical
  exact fun k => if Walk H x k then !(b k) else b k

theorem invert_fits (f : Fits H b) (x : V) : Fits H (invert H x b) := by
  intro i j edge
  have p : Walk H i j := .one (Or.inl edge)
  have q : Walk H x i ↔ Walk H x j :=
    ⟨fun e => .join e p, fun e => .join e (.rev p)⟩
  have t := f i j edge
  unfold cut at t ⊢
  unfold invert
  by_cases iyes : Walk H x i
  · rw [ite_eq_left iyes, ite_eq_left (q.mp iyes)]
    cases u : b i <;> cases v : b j <;> simp_all
  · rw [ite_eq_right iyes, ite_eq_right (fun h => iyes (q.mpr h))]
    exact t

theorem exactly_connected (f : Fits H b) : Fixed H x y ↔ Walk H x y := by
  refine ⟨?_,along⟩
  intro c
  apply Classical.byContradiction
  intro nw
  have k := c b _ f (invert_fits f x)
  simp only [invert,cut] at k
  rw [ite_eq_left (Walk.refl (H:=H) x),ite_eq_right nw] at k
  cases e : b x <;> cases g : b y <;> simp [e,g] at k

theorem opposed_iff (f : Fits H b) :
    Opposed H x y ↔ Walk H x y ∧ cut b x y = true := by
  constructor
  · intro h
    exact ⟨(exactly_connected f).mp (fun c d hc hd => (h c hc).trans (h d hd).symm),
      h b f⟩
  · rintro ⟨h,e⟩ c hc
    exact (along h c b hc f).trans e

/- Swapping statuses leaves their own mutual crossing unchanged.
   Earlier successful edges are pulled along with the active contacts. -/

section
variable [DecidableEq V]

def move (x y : V) (s : Bool) (i : V) :=
  if s then (if i = x then y else if i = y then x else i) else i

def after (b : Word V) (x y : V) (s : Bool) : Word V := fun i => b (move x y s i)

theorem move_involution (x y i : V) (s : Bool) : move x y s (move x y s i) = i := by
  cases s
  · rfl
  by_cases h : i = x
  · subst i
    by_cases e : y = x
    · subst y
      simp [move]
    · simp [move,e]
  by_cases k : i = y
  · subst i
    simp [move,h]
  simp [move,h,k]

def oldEdges (H : History V) (x y : V) (s : Bool) : History V :=
  H.map fun p => (move x y s p.1,move x y s p.2)

def stepEdges (H : History V) (b : Word V) (x y : V) (s : Bool) : History V :=
  oldEdges (if cut b x y then (x,y)::H else H) x y s

theorem carry (f : Fits H b) (x y : V) (s : Bool) :
    Fits (oldEdges H x y s) (after b x y s) := by
  intro i j e
  obtain ⟨⟨u,v⟩,h,r⟩ := List.mem_map.mp e
  have hi : move x y s u = i := congrArg Prod.fst r
  have hj : move x y s v = j := congrArg Prod.snd r
  rw [← hi, ← hj]
  simp only [cut, after, move_involution]
  exact f u v h

theorem step_honest (f : Fits H b) (x y : V) (s : Bool) :
    Fits (stepEdges H b x y s) (after b x y s) := by
  apply carry
  intro i j e
  split at e
  · rename_i yes
    rcases List.mem_cons.mp e with en | old
    · have eqi : i=x := congrArg Prod.fst en
      have eqj : j=y := congrArg Prod.snd en
      rw [eqi,eqj]
      exact yes
    exact f _ _ old
  exact f _ _ e

def run : History V → Word V → List (V × V × Bool) → History V × Word V
  | H,b,[] => (H,b)
  | H,b,(i,j,s)::tail => run (stepEdges H b i j s) (after b i j s) tail

theorem history_honest (f : Fits H b) (steps : List (V × V × Bool)) :
    Fits (run H b steps).1 (run H b steps).2 := by
  induction steps generalizing H b with
  | nil => exact f
  | cons p tail ih =>
    obtain ⟨i,j,s⟩ := p
    exact ih (step_honest f i j s)

/-- A single later attempted delivery at x,z should distinguish
    whether the proposed interchange at x,y happened. -/
def Reads (H : History V) (x y z : V) :=
  ∃ baseline : Bool, ∀ b, Fits H b → ∀ s,
    cut (after b x y s) x z = (baseline ^^ s)

theorem observed (b : Word V) (x y z : V) (hz : z ≠ x) (hy : z ≠ y) :
    cut (after b x y true) x z = cut b y z := by
  simp [cut,after,move,hz,hy]

theorem read_criterion (f : Fits H b) (hz : z ≠ x) (hy : z ≠ y) :
    Reads H x y z ↔ Walk H x z ∧ Opposed H x y := by
  constructor
  · rintro ⟨v,h⟩
    have k : ∀ c, Fits H c → cut c x z = v := by
      intro c hc
      simpa [cut,after,move] using h c hc false
    refine ⟨(exactly_connected f).mp (fun c d hc hd => (k c hc).trans (k d hd).symm),?_⟩
    intro c hc
    have l := h c hc true
    rw [observed c x y z hz hy] at l
    rw [splice c x z y, flipped c z y, l, k c hc]
    cases v <;> rfl
  · rintro ⟨p,q⟩
    refine ⟨cut b x z, ?_⟩
    intro c hc s
    have r := along p c b hc f
    cases s
    · simpa [cut,after,move] using r
    · rw [observed c x y z hz hy,splice c y x z,flipped c y x,q c hc,r,Bool.xor_comm]

def Wedge (H : History V) :=
  ∃ i j k, Touch H i j ∧ Touch H i k ∧ j ≠ k

omit [DecidableEq V] in
theorem small_components (h : ¬Wedge H) (w : Walk H x y) : x=y ∨ Touch H x y := by
  induction w with
  | refl => exact Or.inl rfl
  | one t => exact Or.inr t
  | rev _ ih => exact ih.imp Eq.symm reverse_touch
  | @join i j k _ _ l r =>
    rcases l with l|l
    · subst j
      exact r
    rcases r with r|r
    · subst k
      exact Or.inr l
    exact Or.inl (Classical.byContradiction fun ne => h ⟨j,i,k,reverse_touch l,r,ne⟩)

/-- No endpoint or pair of witnesses is designated in this criterion. -/
theorem witness_exists (f : Fits H b) :
    (∃ i j k, k ≠ i ∧ k ≠ j ∧ Reads H i j k) ↔ Wedge H := by
  constructor
  · rintro ⟨i,j,k,ki,kj,r⟩
    obtain ⟨p,q⟩ := (read_criterion f ki kj).mp r
    obtain ⟨t,e⟩ := (opposed_iff f).mp q
    apply Classical.byContradiction
    intro no
    have l := (small_components no p).resolve_left (Ne.symm ki)
    have ij : i ≠ j := by intro eq; subst j; simp [cut] at e
    have u := (small_components no t).resolve_left ij
    exact no ⟨i,j,k,u,l,Ne.symm kj⟩
  · rintro ⟨i,j,k,a,c,ne⟩
    have ki := Ne.symm (distinct f c)
    have kj := Ne.symm ne
    exact ⟨i,j,k,ki,kj,(read_criterion f ki kj).mpr ⟨Walk.one c,fun _ t => actual t a⟩⟩

end

/- A second, unconditional test. Every encountered pair runs the same
   reversible operation, whether or not a visible delivery occurs.
   r xor b and q xor a are the two old logical jobs at each site. -/

abbrev Step (V : Type) := V × V × Bool
abbrev Path (V : Type) := List (Step V)
structure Stock (V : Type) where
  b : Word V
  r : Word V
  q : Word V
  a : Word V

section
variable [DecidableEq V]

def motion (p : Step V) (b : Word V) : Word V := after b p.1 p.2.1 p.2.2

def duty (i : V) (p : Step V) (b : Word V) :=
  if i = p.1 ∨ i = p.2.1 then cut b p.1 p.2.1 else false

def exchange (p : Step V) (v : Stock V) : Stock V :=
  ⟨motion p v.b,fun i => (v.r i ^^ v.b i) ^^ motion p v.b i,
   fun i => v.q i ^^ duty i p v.b, fun i => v.a i ^^ duty i p v.b⟩

def travel : Path V → Stock V → Stock V
  | [], v => v
  | p::ps, v => travel ps (exchange p v)

def shift : Path V → Word V → Word V
  | [], b => b
  | p::ps, b => shift ps (motion p b)

def toggles (i : V) : Path V → Word V → Bool
  | [], _ => false
  | p::ps, b => duty i p b ^^ toggles i ps (motion p b)

theorem after_twice (b : Word V) (x y : V) (s : Bool) :
    after (after b x y s) x y s = b := by
  funext i
  simp [after,move_involution]

theorem mutual_cut (b : Word V) (x y : V) (s : Bool) :
    cut (after b x y s) x y = cut b x y := by
  cases s
  · rfl
  by_cases eq : y=x
  · subst y
    simp [cut]
  simp [cut,after,move,eq,Bool.xor_comm]

theorem duty_stable (i : V) (p : Step V) (b : Word V) :
    duty i p (motion p b) = duty i p b := by
  simp [duty,motion,mutual_cut]

theorem gate_twice (p : Step V) (v : Stock V) : exchange p (exchange p v) = v := by
  have twice : motion p (motion p v.b) = v.b := after_twice _ _ _ _
  have cancel : ∀ u z : Bool, (u ^^ z ^^ z) = u := by decide
  simp only [exchange,twice,duty_stable,cancel]

def firstJob (v : Stock V) (i : V) := v.r i ^^ v.b i
def secondJob (v : Stock V) (i : V) := v.q i ^^ v.a i

theorem jobs_survive (ps : Path V) (v : Stock V) :
    firstJob (travel ps v) = firstJob v ∧ secondJob (travel ps v) = secondJob v := by
  induction ps generalizing v with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    have h := ih (exchange p v)
    rw [travel,h.1,h.2]
    have cancel : ∀ u z : Bool, (u ^^ z ^^ z) = u := by decide
    have equal : ∀ u w z : Bool, ((u ^^ z) ^^ (w ^^ z)) = (u ^^ w) := by decide
    constructor <;> funext i <;> simp only [firstJob,secondJob,exchange,cancel,equal]

theorem travel_append (L R : Path V) (v : Stock V) :
    travel (L++R) v = travel R (travel L v) := by
  induction L generalizing v with
  | nil => rfl
  | cons p ps ih => exact ih _

theorem travel_back (L : Path V) (v : Stock V) :
    travel L.reverse (travel L v) = v := by
  induction L generalizing v with
  | nil => rfl
  | cons p ps ih =>
    rw [List.reverse_cons,travel_append]
    change travel [p] (travel ps.reverse (travel ps (exchange p v))) = v
    rw [ih]
    exact gate_twice p v

theorem status_path (L : Path V) (v : Stock V) : (travel L v).b = shift L v.b := by
  induction L generalizing v with
  | nil => rfl
  | cons p ps ih => exact ih _

theorem toggle_path (i : V) (L : Path V) (v : Stock V) :
    (travel L v).q i = (v.q i ^^ toggles i L v.b) := by
  induction L generalizing v with
  | nil => simp [travel,toggles]
  | cons p ps ih =>
    rw [travel,ih,toggles]
    exact Bool.xor_assoc _ _ _

theorem reversed_toggle (i : V) (L : Path V) (v : Stock V) :
    toggles i L.reverse (shift L v.b) = toggles i L v.b := by
  have h := congrArg (fun z => z.q i) (travel_back L v)
  change (travel L.reverse (travel L v)).q i = v.q i at h
  rw [toggle_path,toggle_path,status_path] at h
  have cancel : ∀ u a c : Bool, (u ^^ a ^^ c) = u → c = a := by decide
  exact cancel _ _ _ h

def receipt (x y : V) (s : Bool) (A B : Path V) (b : Word V) : Bool :=
  (toggles x A b ^^ cut b x y) ^^ toggles x B (after b x y s)

theorem actual_receipt (x y : V) (s : Bool) (L R : Path V) (v : Stock V) :
    (travel (L ++ (x,y,s) :: R) v).q x =
      (v.q x ^^ receipt x y s L.reverse R (shift L v.b)) := by
  rw [travel_append,travel,toggle_path]
  unfold receipt
  rw [reversed_toggle x L v]
  simp only [exchange,motion,duty,toggle_path,status_path,true_or,ite_true,Bool.xor_assoc]

theorem duty_omitted_changes_sign (x y : V) (A B : Path V) (b : Word V)
    (d : cut b x y = true) (s : Bool) :
    receipt x y s A B b = !(toggles x A b ^^ toggles x B (after b x y s)) := by
  unfold receipt
  rw [d]
  cases toggles x A b <;> cases toggles x B (after b x y s) <;> rfl

theorem same_if_equal (x y : V) (b : Word V) (h : cut b x y = false) :
    after b x y true = b := by
  have hxy : b x = b y := by
    unfold cut at h
    cases a' : b x <;> cases b' : b y <;> simp_all
  funext i
  by_cases ix : i=x
  · simp [after,move,ix,hxy]
  by_cases iy : i=y
  · subst i
    simp [after,move,ix,hxy]
  simp [after,move,ix,iy]

end


/- Integer sums include repeated histories with multiplicity.
   Reversal and exchange invariance concern laws, not individual paths. -/

def pol (s : Bool) : Int := if s then -1 else 1
def total {X : Type} (xs : List X) (g : X → Int) := (xs.map g).sum

theorem pol_product (r t : Bool) : pol (r ^^ t) = pol r * pol t := by
  cases r <;> cases t <;> rfl

variable {X Y : Type}

theorem total_add (xs : List X) (f g : X → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change f a + g a + total xs _ = (f a + total xs f) + (g a + total xs g)
    rw [ih]
    omega

theorem total_scale (xs : List X) (f : X → Int) (k : Int) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    change k * f a + total xs _ = k * (f a + total xs f)
    rw [ih,Int.mul_add]

theorem total_change (xs : List X) {f g : X → Int} (eq : ∀ x, f x = g x) :
    total xs f = total xs g := congrArg (total xs) (funext eq)

theorem total_swap (xs : List X) (ys : List Y) (f : X → Y → Int) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change (0:Int) = total ys (fun _ => 0)
    induction ys with
    | nil => rfl
    | cons a ys h =>
       change 0 = 0 + total ys (fun _ => 0)
       rw [Int.zero_add,h.symm]
  | cons a xs ih =>
    change total ys (f a) + total xs (fun x => total ys (f x)) =
      total ys (fun y => f a y + total xs (fun x => f x y))
    rw [total_add,ih]

theorem by_count (xs : List X) (f : X → Bool) :
    total xs (fun x => pol (f x)) = (xs.length : Int) - 2*(xs.countP f : Int) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change pol (f a) + total xs (fun x => pol (f x)) = _
    rw [ih,List.countP_cons,List.length_cons]
    cases b : f a <;> simp [pol] <;> omega

def Invariant (xs : List X) (t : X → X) :=
  ∀ f : X → Int, total xs (fun x => f (t x)) = total xs f

section
variable [DecidableEq V]

def AllMoves (B : List (Word V)) :=
  ∀ x y : V, Invariant B (fun b => after b x y true)

def Reversed (P : List (Path V)) := Invariant P List.reverse

theorem shift_invariant {B : List (Word V)} (stable : AllMoves B) (ps : Path V) :
    Invariant B (shift ps) := by
  intro f
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨i,j,s⟩ := p
    cases s
    · exact ih
    · exact (stable i j (fun b => f (shift ps b))).trans ih

def score (P : List (Path V)) (x : V) (b : Word V) : Int :=
  total P fun h => pol (toggles x h b)

def center (P : List (Path V)) (x y : V) (s : Bool) (b : Word V) : Int :=
  total P fun L => total P fun R => pol (receipt x y s L R b)

def measured (P : List (Path V)) (B : List (Word V)) (x y : V) (s : Bool) : Int :=
  total P fun L => total B fun b => total P fun R =>
    pol (receipt x y s L.reverse R (shift L b))

/-- Every trial has a physical interpretation as a read of occupied q.
    r and a may be arbitrary. Their old jobs are preserved by jobs_survive. -/
theorem measured_physically (P : List (Path V)) (B : List (Word V)) (x y : V) (s : Bool)
    (r q a : Word V) :
    measured P B x y s =
      total P (fun L => total B (fun b => total P (fun R =>
        pol ((travel (L ++ (x,y,s)::R) ⟨b,r,q,a⟩).q x ^^ q x)))) := by
  have cancel : ∀ d k : Bool, ((d ^^ k) ^^ d) = k := by decide
  simp only [measured,actual_receipt,cancel]

theorem all_trials {P : List (Path V)} {B : List (Word V)} (stable : AllMoves B)
    (rev : Reversed P) (x y : V) (s : Bool) :
    measured P B x y s = total B (center P x y s) := by
  let t := fun (L : Path V) (b : Word V) =>
    total P fun R => pol (receipt x y s L R b)
  calc
    measured P B x y s = total P (fun L => total B (t L.reverse)) := by
      apply total_change
      intro L
      exact shift_invariant stable L (t L.reverse)
    _ = total P (fun L => total B (t L)) := rev (fun L => total B (t L))
    _ = total B (center P x y s) := total_swap P B t

theorem factor (P : List (Path V)) (x y : V) (s : Bool) (b : Word V) :
    center P x y s b = pol (cut b x y) * score P x b * score P x (after b x y s) := by
  unfold center score receipt
  simp only [pol_product,total_scale]
  have scaleR : ∀ (g : Path V → Int) (z : Int),
      total P (fun L => g L * z) = total P g * z := by
    intro g z
    rw [Int.mul_comm,←total_scale]
    exact total_change P (fun L => Int.mul_comm _ _)
  rw [scaleR,scaleR,Int.mul_comm _ (pol (cut b x y))]

def gap (P : List (Path V)) (x y : V) (b : Word V) :=
  score P x b - score P x (after b x y true)

theorem paired_square (P : List (Path V)) (x y : V) (b : Word V) :
    center P x y true b + center P x y true (after b x y true) =
    center P x y false b + center P x y false (after b x y true) +
    gap P x y b * gap P x y b := by
  have stay : ∀ c : Word V, after c x y false = c := fun _ => rfl
  simp only [factor,mutual_cut,after_twice,stay,gap]
  cases e : cut b x y
  · rw [same_if_equal x y b e]
    simp
  · simp only [pol,ite_true,Int.neg_mul,Int.one_mul,Int.sub_mul,Int.mul_sub]
    omega

theorem power {P : List (Path V)} {B : List (Word V)} (stable : AllMoves B)
    (rev : Reversed P) (x y : V) :
    2 * (measured P B x y true - measured P B x y false) =
      total B (fun b => gap P x y b * gap P x y b) := by
  rw [all_trials stable rev,all_trials stable rev]
  have paired := total_change B (paired_square P x y)
  rw [total_add,total_add,total_add,stable x y,stable x y] at paired
  omega

end


theorem total_sub (xs : List X) (f g : X → Int) :
    total xs (fun x => f x - g x) = total xs f - total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change f a - g a + total xs _ = (f a + total xs f) - (g a + total xs g)
    rw [ih]
    omega

theorem total_const (xs : List X) (c : Int) :
    total xs (fun _ => c) = (xs.length : Int) * c := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    change c + total xs _ = _
    rw [ih,List.length_cons,Int.natCast_add,Int.add_mul]
    simp [Int.add_comm]

theorem total_perm {xs ys : List X} (p : xs.Perm ys) (f : X → Int) :
    total xs f = total ys f := by
  induction p with
  | nil => rfl
  | cons a _ ih => exact congrArg (fun n => f a + n) ih
  | swap x y l =>
    change f y + (f x + total l f) = f x + (f y + total l f)
    omega
  | trans _ _ l r => exact l.trans r

private theorem same_members {xs ys : List X} (h : xs.Nodup) (k : ys.Nodup)
    (all : ∀ x, x ∈ xs ↔ x ∈ ys) : xs.Perm ys := by
  classical
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons y ys => exact False.elim ((List.not_mem_nil (a:=y)) ((all y).mpr (by simp)))
  | cons a xs ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp h
    refine List.cons_perm_iff_perm_erase.mpr ⟨(all a).mp (by simp),ih rest (k.erase a) ?_⟩
    intro x
    rw [k.mem_erase_iff,←all,List.mem_cons]
    constructor
    · intro hx
      exact ⟨fun e => absent (e ▸ hx),Or.inr hx⟩
    · exact fun t => t.2.resolve_left t.1

theorem exhaustive_invariant {xs : List X} (unique : xs.Nodup) (full : ∀ x, x ∈ xs)
    {t : X → X} (twice : ∀ x, t (t x) = x) : Invariant xs t := by
  have inj : ∀ x y, t x = t y → x = y :=
    fun x y e => (twice x).symm.trans ((congrArg t e).trans (twice y))
  have nd : (xs.map t).Nodup := by
    clear full
    induction xs with
    | nil => simp
    | cons a xs ih =>
      obtain ⟨ha,hxs⟩ := List.nodup_cons.mp unique
      rw [List.map_cons]
      apply List.nodup_cons.mpr
      refine ⟨?_,ih hxs⟩
      intro e
      obtain ⟨z,hz,eq⟩ := List.mem_map.mp e
      exact ha (inj z a eq ▸ hz)
  have perm := same_members nd unique (fun x =>
    ⟨fun _ => full x,fun _ => List.mem_map.mpr ⟨t x,full _,twice _⟩⟩)
  intro f
  have eq := total_perm perm f
  simpa only [total,List.map_map,Function.comp_def] using eq

private theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases k : 0 ≤ x
  · exact Int.mul_nonneg k k
  rw [←Int.neg_mul_neg]
  exact Int.mul_nonneg (by omega) (by omega)

theorem square_total (xs : List X) (f : X → Int) :
    0 ≤ total xs (fun x => f x * f x) ∧
    (total xs (fun x => f x * f x) = 0 ↔ ∀ x, x ∈ xs → f x = 0) := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    let g := fun x => f x * f x
    change 0 ≤ g a + total xs g ∧ (g a + total xs g = 0 ↔ _)
    have hn : 0 ≤ g a := square_nonneg _
    have tn : 0 ≤ total xs g := ih.1
    refine ⟨by omega, ?_, ?_⟩
    · intro h x hx
      rcases List.mem_cons.mp hx with rfl|hh
      · have z : f x * f x = 0 := show g x = 0 by omega
        exact (Int.mul_eq_zero.mp z).elim id id
      · exact ih.2.mp (show total xs g = 0 by omega) x hh
    · intro h
      have z : g a = 0 := by simp [g,h a (by simp)]
      have t := ih.2.mpr (fun x hx => h x (List.mem_cons_of_mem _ hx))
      change total xs g = 0 at t
      rw [z,t,Int.zero_add]

section
variable [DecidableEq V]

theorem all_assignments {B : List (Word V)} (unique : B.Nodup) (full : ∀ b, b ∈ B) :
    AllMoves B := by
  intro x y
  exact exhaustive_invariant unique full (fun b => after_twice b x y true)

def changed (P : List (Path V)) (B : List (Word V)) (x y : V) (s : Bool) : Int :=
  total P fun L => total B fun b => ((P.countP (fun R =>
    receipt x y s L.reverse R (shift L b))) : Int)

theorem measured_count (P : List (Path V)) (B : List (Word V)) (x y : V) (s : Bool) :
    measured P B x y s =
      (P.length : Int) * ((B.length : Int) * (P.length : Int)) - 2 * changed P B x y s := by
  unfold measured changed
  simp only [by_count,total_sub,total_scale,total_const]
  rw [Int.mul_comm (B.length : Int) ((P.length : Int) * (P.length : Int)), Int.mul_assoc]
  rw [Int.mul_comm (P.length : Int) (B.length : Int)]

/-- No history rejected. The integer on the left counts complete trials,
    with multiplication by four to remove all fractions. -/
theorem power_count {P : List (Path V)} {B : List (Word V)} (stable : AllMoves B)
    (rev : Reversed P) (x y : V) :
    4 * (changed P B x y false - changed P B x y true) =
      total B (fun b => gap P x y b * gap P x y b) := by
  have h := power stable rev x y
  rw [measured_count,measured_count] at h
  omega

theorem direction {P : List (Path V)} {B : List (Word V)} (stable : AllMoves B)
    (rev : Reversed P) (x y : V) :
    changed P B x y true ≤ changed P B x y false := by
  have h := power_count stable rev x y
  have n := (square_total B (gap P x y)).1
  omega

theorem no_signal_iff {P : List (Path V)} {B : List (Word V)} (stable : AllMoves B)
    (rev : Reversed P) (x y : V) :
    changed P B x y true = changed P B x y false ↔
      ∀ b, b ∈ B → score P x b = score P x (after b x y true) := by
  have h := power_count stable rev x y
  have e := (square_total B (gap P x y)).2
  rw [←h] at e
  simp only [gap,Int.sub_eq_zero] at e
  rw [←e]
  omega
end


/- Positive signal with a fully anonymous menu. Even an attempted
   opportunity before the central contact can be essential. -/

def singletonMoves (ps : List (Step V)) : List (Path V) := ps.map fun p => [p]

theorem reverse_one (ps : List (Step V)) : Reversed (singletonMoves ps) := by
  intro f
  simp [total,singletonMoves,Function.comp_def]

section
variable [DecidableEq V]

theorem no_past {B : List (Word V)} (stable : AllMoves B) (x y : V) (R : Path V) :
    total B (fun b => pol (receipt x y false [] R b)) =
    total B (fun b => pol (receipt x y true [] R b)) := by
  rw [←stable x y (fun b => pol (receipt x y false [] R b))]
  apply total_change
  intro b
  unfold receipt
  rw [mutual_cut]
  rfl

def sing (y : V) : Word V := fun i => decide (i=y)

theorem exchanged_singleton (x y : V) :
    after (sing y) x y true = sing x := by
  funext i
  by_cases h : i=x
  · simp [after,move,h,sing]
  by_cases k : i=y
  · subst i
    simp [after,move,h,sing,Ne.symm h]
  simp [after,move,h,k,sing]

def Other (x y : V) (p : Step V) : Bool :=
  (decide (x = p.1) && decide (x ≠ p.2.1) && decide (y ≠ p.2.1)) ||
  (decide (x = p.2.1) && decide (x ≠ p.1) && decide (y ≠ p.1))

theorem one_gap (xy : x ≠ y) (p : Step V) :
    pol (toggles x [p] (sing y)) - pol (toggles x [p] (sing x)) =
      if Other x y p then 2 else 0 := by
  rcases p with ⟨i,j,s⟩
  by_cases xi : x=i
  · subst i
    by_cases xj : x=j
    · subst j
      simp [Other,toggles,duty,cut]
    by_cases yj : y=j
    · subst j
      simp [Other,toggles,duty,cut,sing,xy,Ne.symm xy]
    simp [Other,toggles,duty,cut,sing,xy,xj,yj,Ne.symm xj,Ne.symm yj,pol]
  by_cases xj : x=j
  · subst j
    by_cases yi : y=i
    · subst i
      simp [Other,toggles,duty,cut,sing,xy,Ne.symm xy]
    simp [Other,toggles,duty,cut,sing,xy,xi,yi,Ne.symm xi,Ne.symm yi,pol]
  simp [Other,toggles,duty,xi,xj]

theorem one_menu_gap (xy : x ≠ y) (ps : List (Step V)) :
    gap (singletonMoves ps) x y (sing y) = 2 * (ps.countP (Other x y) : Int) := by
  unfold gap
  rw [exchanged_singleton]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (pol (toggles x [p] (sing y)) + score (singletonMoves ps) x (sing y)) -
      (pol (toggles x [p] (sing x)) + score (singletonMoves ps) x (sing x)) = _
    rw [List.countP_cons,Int.natCast_add]
    have e := one_gap xy p
    cases k : Other x y p <;> simp [k] at e ⊢ <;> omega

theorem unselected_strict {B : List (Word V)} (stable : AllMoves B)
    (xy : x ≠ y) (positive : sing y ∈ B) {ps : List (Step V)}
    (third : ∃ p, p ∈ ps ∧ Other x y p = true) :
    changed (singletonMoves ps) B x y true < changed (singletonMoves ps) B x y false := by
  have h := direction stable (reverse_one ps) x y
  have ne : changed (singletonMoves ps) B x y true ≠
      changed (singletonMoves ps) B x y false := by
    intro eq
    have k := (no_signal_iff stable (reverse_one ps) x y).mp eq (sing y) positive
    have z := one_menu_gap xy ps
    unfold gap at z
    rw [k] at z
    have hz : ps.countP (Other x y) = 0 := by omega
    obtain ⟨p,hp,t⟩ := third
    exact List.countP_eq_zero.mp hz p hp t
  omega

end
end ContactHistory

