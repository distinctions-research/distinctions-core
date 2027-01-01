module

public import Std

@[expose] public section

namespace Distinctions.Observer.RallyAgain

inductive Load where
  | empty | one | full
  deriving DecidableEq, Repr
open Load

def units : Load → Nat | empty => 0 | one => 1 | full => 2
def holes (x : Load) := 2 - units x
def directed (x y : Load) := units x * holes y
def weight (x y : Load) := directed x y + directed y x
def marked (b : Bool) := if b then full else empty

theorem choices : directed one one = 1 ∧ weight one one = 2 ∧
    weight empty full = 4 ∧ weight full empty = 4 ∧
    weight full full = 0 ∧ weight empty empty = 0 := by decide

theorem transfer11 (b : Bool) :
    units (marked b) + units (marked (!b)) = 2 ∧
    (units (marked b) = 2 ∧ units (marked (!b)) = 0 ∨
     units (marked b) = 0 ∧ units (marked (!b)) = 2) := by cases b <;> decide

theorem exposure (z : Load) :
    weight empty z + weight full z = 4 ∧ weight one z + weight one z = 4 := by
  cases z <;> decide

def touch (x y : Load) : List Load → Nat
  | [] => weight x y
  | z::xs => weight x z + weight y z + touch x y xs

theorem opposite (b : Bool) (xs : List Load) :
    weight (marked b) (marked (!b)) = 4 ∧
    touch (marked b) (marked (!b)) xs = 4*(xs.length+1) := by
  constructor
  · cases b <;> decide
  induction xs with
  | nil => cases b <;> rfl
  | cons z xs ih =>
    have k : weight (marked b) z + weight (marked (!b)) z = 4 := by
      cases b <;> cases z <;> decide
    rw [touch, k, ih, List.length_cons]; omega

theorem unchanged (xs : List Load) : touch one one xs = 2*(2*xs.length+1) := by
  induction xs with
  | nil => rfl
  | cons z xs ih => rw [touch,(exposure z).2,ih,List.length_cons]; omega

theorem aligned (b : Bool) : weight (marked b) (marked b) = 0 := by cases b <;> decide

inductive Site where | A | B | C | D
  deriving DecidableEq
open Site

def paired (p q : Bool) : Site → Load
  | A => marked p | B => marked (!p) | C => marked q | D => marked (!q)
def crossed (p q : Bool) : Site → Load
  | A => marked p | B => marked q | C => marked (!p) | D => marked (!q)
def tally (f : Bool → Bool → Nat) := f false false + f false true + f true false + f true true
def histogram (w : Site → Load) (x : Load) := [w A,w B,w C,w D].countP (· == x)

theorem sameHist (p q : Bool) (x : Load) :
    histogram (paired p q) x = histogram (crossed p q) x ∧
    histogram (paired p q) x = if x=one then 0 else 2 := by
  cases p <;> cases q <;> cases x <;> decide

theorem sameSite (i : Site) (x : Load) :
    tally (fun p q => if paired p q i=x then 1 else 0) =
      tally (fun p q => if crossed p q i=x then 1 else 0) ∧
    tally (fun p q => if paired p q i=x then 1 else 0) = if x=one then 0 else 2 := by
  cases i <;> cases x <;> decide

/-- Even orientation-dependent continuation scores can depend on the two tagged
    loads. All-zero scores on aligned pairs suffice. -/
theorem twice (f : Load → Load → Nat) (e : f empty empty=0) (g : f full full=0) :
    tally (fun p q => f (paired p q A) (paired p q B)) =
    2*tally (fun p q => f (crossed p q A) (crossed p q B)) := by
  simp only [tally, paired, crossed, marked, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, if_false, if_true, e, g]
  omega

theorem scores : tally (fun p q => weight (paired p q A) (paired p q B)) = 16 ∧
    tally (fun p q => weight (crossed p q A) (crossed p q B)) = 8 := by decide


section
variable {S : Type}

def sumW (xs : List S) (f : S → Nat) : Nat :=
  match xs with
  | [] => 0
  | x::ys => f x + sumW ys f

theorem sumZero (xs : List S) (f : S → Nat) (h : ∀ x, f x=0) : sumW xs f=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sumW,h,ih,Nat.zero_add]

theorem sumBound (xs : List S) (f : S → Nat) (q : Nat) (h : ∀ x, f x ≤ q) :
    sumW xs f ≤ xs.length*q := by
  induction xs with
  | nil => simp [sumW]
  | cons x xs ih =>
    rw [sumW,List.length_cons,Nat.add_mul,Nat.one_mul]
    have hx := h x
    omega

theorem sumIdentity (xs : List S) (f g : S → Nat) (j q : Nat)
    (h : ∀ x, f x+j*g x=q) :
    sumW xs f + j*sumW xs g = xs.length*q := by
  induction xs with
  | nil => simp [sumW]
  | cons x xs ih =>
    rw [sumW,sumW,Nat.mul_add,List.length_cons,Nat.add_mul,Nat.one_mul]
    have hx := h x
    omega

/-- Each external ticket names an arbitrary successor. Repetitions are allowed.
    A state may encode the entire previous history. -/
structure Race (S : Type) (T : Nat) where
  outside : S → List S
  scale : S → Nat
  D : Nat
  pos : 0 < D
  uniform : ∀ x, scale x * (T+(outside x).length) = D

def common : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*common n

theorem commonPos (n : Nat) : 0 < common n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem commonDvd (n d : Nat) (pos : 0<d) (le : d≤n) : d ∣ common n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [common]
    by_cases k : d=n+1
    · rw [k]; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

def lottery (T B : Nat) (out : S → List S) (ht : 0<T)
    (cap : ∀ x, T+(out x).length ≤ B) : Race S T where
  outside := out
  scale := fun x => common B / (T+(out x).length)
  D := common B
  pos := commonPos _
  uniform := fun x => Nat.div_mul_cancel (commonDvd _ _ (by omega) (cap x))

variable {T : Nat} (R : Race S T)

/-- Integer numerator over D^n. Tail uses terminal=1, hits=0.
    Reunion by the horizon uses terminal=0, hits=number of joint tickets. -/
def count (terminal hits : Nat) : Nat → S → Nat
  | 0, _ => terminal
  | n+1, x => R.scale x * (hits * R.D^n + sumW (R.outside x) (count terminal hits n))

theorem zeroReunion (n : Nat) (x : S) : count R 0 0 n x=0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [count, sumZero _ _ ih,Nat.zero_mul,Nat.zero_add,Nat.mul_zero]

theorem conservation (j hits : Nat) (rate : T=j*hits) (n : Nat) (x : S) :
    count R 1 0 n x + j * count R 0 hits n x = R.D^n := by
  induction n generalizing x with
  | zero => simp [count]
  | succ n ih =>
    rw [count,count,Nat.zero_mul,Nat.zero_add,Nat.mul_left_comm j (R.scale x),
      ← Nat.mul_add,Nat.mul_add j,Nat.add_left_comm,← Nat.mul_assoc j hits,
      ← rate,sumIdentity _ _ _ _ _ ih,← Nat.add_mul,← Nat.mul_assoc,R.uniform,Nat.pow_succ']

theorem scalePos (x : S) : 0<R.scale x := by
  have e := R.uniform x
  have h := R.pos
  by_cases z : R.scale x=0
  · rw [z,Nat.zero_mul] at e; omega
  · omega

theorem survival (q : Nat) (floor : ∀ x, q ≤ R.scale x*T) (n : Nat) (x : S) :
    count R 1 0 n x ≤ (R.D-q)^n := by
  induction n generalizing x with
  | zero => simp [count]
  | succ n ih =>
    have total := R.uniform x
    rw [Nat.mul_add] at total
    have low := floor x
    have b : R.scale x*(R.outside x).length ≤ R.D-q := by omega
    rw [count, Nat.zero_mul, Nat.zero_add,Nat.pow_succ']
    have a := Nat.mul_le_mul_left (R.scale x) (sumBound (R.outside x) _ _ ih)
    rw [← Nat.mul_assoc] at a
    exact Nat.le_trans a (Nat.mul_le_mul_right _ b)

theorem contrast (j hits : Nat) (rate : T=j*hits) (n : Nat) (x : S) :
    R.D^n - (R.D-T)^n ≤ j * count R 0 hits n x ∧ j * count R 0 hits n x ≤ R.D^n := by
  have law := conservation R j hits rate n x
  have decay := survival R T (fun y => Nat.le_mul_of_pos_left _ (scalePos R y)) n x
  omega

end


section
variable {S : Type} {T : Nat} (R : Race S T)

theorem bernoulli (D n : Nat) :
    (D+n)*(D-1)^n ≤ D*D^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : (D+(n+1))*(D-1) ≤ D*(D+n) := by
      rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm (D+(n+1)),
        Nat.mul_add D D (n+1), Nat.mul_succ D n, Nat.mul_add D D n]
      omega
    rw [Nat.pow_succ' (m:=D-1),← Nat.mul_assoc]
    have h := Nat.mul_le_mul_right ((D-1)^n) step
    rw [Nat.mul_assoc D (D+n)] at h
    have k := Nat.le_trans h (Nat.mul_le_mul_left D ih)
    rwa [Nat.pow_succ' (m:=D)]

theorem accuracy (j hits : Nat) (rate : T=j*hits) (ht : 0<T)
    (m n : Nat) (late : R.D*m ≤ n) (x : S) :
    j * count R 0 hits n x ≤ R.D^n ∧
    m * (R.D^n - j * count R 0 hits n x) ≤ R.D^n := by
  have law := conservation R j hits rate n x
  have tail := survival R 1 (fun y => Nat.mul_pos (scalePos R y) ht) n x
  have a := Nat.mul_le_mul (show R.D*m ≤ R.D+n from by omega) tail
  have b := Nat.le_trans a (bernoulli _ _)
  rw [Nat.mul_assoc] at b
  have c := Nat.le_of_mul_le_mul_left b R.pos
  refine ⟨by omega,?_⟩
  rwa [show R.D^n - j * count R 0 hits n x = count R 1 0 n x by omega]

theorem oppositeLaw (b : Bool) (xs : List Load) (R : Race S (touch (marked b) (marked (!b)) xs))
    (n : Nat) (x : S) :
    count R 1 0 n x + (xs.length+1) * count R 0 (weight (marked b) (marked (!b))) n x = R.D^n := by
  apply conservation
  rw [(opposite b xs).1, (opposite b xs).2, Nat.mul_comm]

theorem unchangedLaw (xs : List Load) (R : Race S (touch one one xs)) (n : Nat) (x : S) :
    count R 1 0 n x + (2*xs.length+1) * count R 0 (weight one one) n x = R.D^n := by
  apply conservation
  rw [unchanged, choices.2.1, Nat.mul_comm]

theorem alignedLaw (b : Bool) (xs : List Load)
    (R : Race S (touch (marked b) (marked b) xs)) (n : Nat) (x : S) :
    count R 0 (weight (marked b) (marked b)) n x = 0 := by
  rw [aligned,zeroReunion]

end

/-- Conditional on the two starting signs being opposed, m counts the other hosts.
    All possible histories give the same limiting numerator, on denominator m+1. -/
def numerator (u v : Bool) : Nat := if u=v then 0 else 1

theorem hazard (u v : Bool) (xs : List Load) :
    touch (marked u) (marked v) xs * numerator u v =
      (xs.length+1) * weight (marked u) (marked v) := by
  by_cases eq : u=v
  · subst v; rw [aligned]; simp [numerator]
  · have k : v=(!u) := by cases u <;> cases v <;> simp_all
    rw [numerator,if_neg eq,k,Nat.mul_one,(opposite u xs).2,(opposite u xs).1,Nat.mul_comm]

theorem historyGain :
    tally (fun p _ => numerator p (!p)) = 4 ∧ tally numerator = 2 ∧
    tally (fun p _ => numerator p (!p)) = 2*tally numerator := by decide


namespace Sockets

def sign : Load → Int | empty => -1 | one => 0 | full => 1

def product (x y : Load) : Int := sign x * sign y

def remain (n : Int) (x y : Load) : Int := n - (units x : Int) - (units y : Int)
def openSlots (n : Int) (x y : Load) : Int := n - (holes x : Int) - (holes y : Int)

/-- All nine classes of source and destination. Three classes have zero
    net effect on the two loads. Their weights are combined. -/
def totalMoves (n : Int) (x y : Load) : Int :=
  let a := (units x : Int)
  let b := (units y : Int)
  let c := (holes x : Int)
  let d := (holes y : Int)
  let i := remain n x y
  let j := openSlots n x y
  (a*c+b*d+i*j) + a*d + b*c + a*j + b*j + i*c + i*d

def moment (n : Int) (x y : Load) : Int :=
  let a := (units x : Int)
  let b := (units y : Int)
  let c := (holes x : Int)
  let d := (holes y : Int)
  let i := remain n x y
  let j := openSlots n x y
  let z := sign x
  let w := sign y
  (a*c+b*d+i*j)*(z*w) + (a*d)*((z-1)*(w+1)) + (b*c)*((z+1)*(w-1)) +
    (a*j)*((z-1)*w) + (b*j)*(z*(w-1)) + (i*c)*((z+1)*w) + (i*d)*(z*(w+1))

def eigen (n : Int) := n*n - (4*n-2)

theorem totalMoves_eq (n : Int) (x y : Load) : totalMoves n x y = n*n := by
  cases x <;> cases y <;>
    simp [totalMoves, remain, openSlots, holes, units, Int.mul_sub, Int.sub_mul] <;> omega

theorem centered (n : Int) (x y : Load) :
    moment n x y = eigen n * product x y - 2 := by
  cases x <;> cases y <;>
    simp [eigen, moment, remain, openSlots, product, sign, holes, units, Int.mul_sub,
      Int.sub_mul, Int.mul_neg, Int.neg_mul, Int.add_mul, Int.mul_add] <;> omega

theorem joint (x y : Load) : (weight x y : Int) = 2-2*product x y := by
  cases x <;> cases y <;> decide


def down : Load → Load | empty => empty | one => empty | full => one
def up : Load → Load | empty => one | one => full | full => full

/-- Positions outside 0..2 arise only under zero-weight tickets. -/
abbrev Tickets := List (Int × Load × Load)
def moves (n : Int) (x y : Load) : Tickets :=
  let a := (units x : Int)
  let b := (units y : Int)
  let c := (holes x : Int)
  let d := (holes y : Int)
  let i := remain n x y
  let j := openSlots n x y
  [(a*c+b*d+i*j,x,y), (a*d,down x,up y), (b*c,up x,down y),
    (a*j,down x,y), (b*j,x,down y), (i*c,up x,y), (i*d,x,up y)]

def integrate (f : Load → Load → Int) : Tickets → Int
  | [] => 0
  | (w,x,y)::xs => w*f x y + integrate f xs

def mass : Tickets → Int
  | [] => 0
  | (w,_,_)::xs => w + mass xs

theorem mass_eq (n : Int) (x y : Load) : mass (moves n x y) = n*n := by
  rw [← totalMoves_eq n x y]
  simp only [mass, moves, totalMoves, Int.add_assoc, Int.add_zero]

theorem integral_product (n : Int) (x y : Load) :
    integrate product (moves n x y) = moment n x y := by
  cases x <;> cases y <;>
    simp [moves, integrate, down, up, moment, remain, openSlots, product, sign, holes,
      units, Int.mul_sub, Int.sub_mul, Int.mul_neg, Int.neg_mul, Int.add_mul, Int.mul_add]
    <;> omega

theorem linear (c b : Int) (f : Load → Load → Int) (xs : Tickets) :
    integrate (fun x y => c + b*f x y) xs = c*mass xs + b*integrate f xs := by
  induction xs with
  | nil => simp [integrate,mass]
  | cons t xs ih =>
    obtain ⟨w,x,y⟩ := t
    rw [integrate, ih, mass, integrate, Int.mul_add w, Int.mul_add c, Int.mul_add b,
      Int.mul_comm w c, Int.mul_left_comm w b]
    omega

/-- Sum, over all strings of k intermediate tickets and one final ticket,
    of the indicator that the final ticket connects the two tagged carriers. -/
def future (n : Int) : Nat → Load → Load → Int
  | 0, x, y => (weight x y : Int)
  | k+1, x, y => integrate (future n k) (moves n x y)

theorem iterate (n : Int) (k : Nat) : ∃ c : Int,
    ∀ x y, future n k x y = c + ((-2)*eigen n^k)*product x y := by
  induction k with
  | zero =>
    refine ⟨2,fun x y => ?_⟩
    rw [future,joint]
    simp [Int.sub_eq_add_neg]; omega
  | succ k ih =>
    obtain ⟨c,h⟩ := ih
    let b := (-2)*eigen n^k
    refine ⟨c*(n*n)-b*2,fun x y => ?_⟩
    have e : future n k = (fun x y => c + b*product x y) :=
      funext (fun x => funext (h x))
    rw [future,e,linear, mass_eq, integral_product,centered,Int.mul_sub b,
      Int.pow_succ, ← Int.mul_assoc (-2), ← Int.mul_assoc b]
    change _ = _ + (b*eigen n)*product x y
    omega

def combined (n : Int) (k : Nat) (history : Bool → Bool → Site → Load) : Int :=
  let f := fun p q => future n k (history p q A) (history p q B)
  f false false + f false true + f true false + f true true

theorem scale (n : Int) (k : Nat) :
    combined n k paired - combined n k crossed = 8 * (eigen n)^k := by
  obtain ⟨c,h⟩ := iterate n k
  simp [combined,h,paired,crossed,marked,product,sign]
  omega


theorem positive_eigen (n : Int) (large : 4≤n) : 0 < eigen n ∧ eigen n < n*n := by
  have h := Int.mul_nonneg (show 0 ≤ n-4 by omega) (show 0 ≤ n by omega)
  rw [Int.sub_mul] at h
  unfold eigen
  omega

theorem valid (n : Int) (large : 4≤n) (x y : Load) :
    ∀ t ∈ moves n x y, 0 ≤ t.1 := by
  have i : 0 ≤ remain n x y := by cases x <;> cases y <;> simp [remain,units] <;> omega
  have j : 0 ≤ openSlots n x y := by cases x <;> cases y <;> simp [openSlots,holes,units] <;> omega
  have u (z : Load) : 0 ≤ (units z : Int) := Int.ofNat_nonneg _
  have v (z : Load) : 0 ≤ (holes z : Int) := Int.ofNat_nonneg _
  intro t h
  simp only [moves, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (u _) (v _))
      (Int.mul_nonneg (u _) (v _))) (Int.mul_nonneg i j)
  · exact Int.mul_nonneg (u _) (v _)
  · exact Int.mul_nonneg (u _) (v _)
  · exact Int.mul_nonneg (u _) j
  · exact Int.mul_nonneg (u _) j
  · exact Int.mul_nonneg i (v _)
  · exact Int.mul_nonneg i (v _)

theorem nonvanishing (n : Int) (large : 4≤n) (k : Nat) :
    combined n k crossed < combined n k paired := by
  have pos : 0 < eigen n^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Int.pow_succ]
      exact Int.mul_pos ih (positive_eigen n large).1
  have h := scale n k
  omega

end Sockets

/-- The run encodes arbitrary exterior dynamics. D is a common denominator
    for event probabilities, a counting convention independent of the rules. -/
structure Run (S : Type) (m den : Nat) (u v : Bool) where
  xs : List Load
  len : xs.length=m
  race : Race S (touch (marked u) (marked v) xs)
  same : race.D=den
  initial : S

section
variable {S : Type} {m den : Nat} {u v : Bool}

def reunion (L : Run S m den u v) (n : Nat) :=
  count L.race 0 (weight (marked u) (marked v)) n L.initial

theorem oneRun (L : Run S m den u v) (k n : Nat) (late : den*k≤n) :
    (m+1)*reunion L n ≤ numerator u v * den^n ∧
    k*(numerator u v * den^n - (m+1)*reunion L n) ≤ den^n := by
  by_cases eq : u=v
  · subst v
    rw [reunion,alignedLaw]
    simp [numerator]
  · have h : touch (marked u) (marked v) L.xs = (m+1)*weight (marked u) (marked v) := by
      have g := hazard u v L.xs
      rwa [numerator,if_neg eq,Nat.mul_one,L.len] at g
    have pos : 0<touch (marked u) (marked v) L.xs := by
      rw [h]
      apply Nat.mul_pos (Nat.succ_pos _)
      cases u <;> cases v <;> first | exact False.elim (eq rfl) | decide
    have ans := accuracy L.race _ _ h pos k n (by rwa [L.same]) L.initial
    rw [L.same] at ans
    rw [reunion,numerator,if_neg eq,Nat.one_mul]
    exact ans

/-- Finite-horizon bracket for the four equiprobable launch outcomes.
    The competitor process may differ separately in every branch. -/
theorem mix (f : Bool → Bool → Bool) (L : ∀ p q, Run S m den p (f p q))
    (k n : Nat) (late : den*k≤n) :
    let target := tally (fun p q => numerator p (f p q)) * den^n
    let hits := (m+1) * tally (fun p q => reunion (L p q) n)
    hits ≤ target ∧ k*(target-hits) ≤ 4*den^n := by
  dsimp only [tally]
  simp only [Nat.add_mul _ _ (den^n), Nat.mul_add (m+1)]
  have a := oneRun (L false false) k n late
  have b := oneRun (L false true) k n late
  have c := oneRun (L true false) k n late
  have d := oneRun (L true true) k n late
  have sep : ∀ x y z w : Nat, z≤x → w≤y → x+y-(z+w)=(x-z)+(y-w) := by
    intros; omega
  constructor
  · omega
  · rw [sep _ _ _ _ (Nat.add_le_add (Nat.add_le_add a.1 b.1) c.1) d.1,sep _ _ _ _ (Nat.add_le_add a.1 b.1) c.1,
       sep _ _ _ _ a.1 b.1,Nat.mul_add k,Nat.mul_add k,Nat.mul_add k]
    omega

end



/-- Total number of legal sockets on different carriers, with both directions. -/
def tickets : List Load → Nat
  | [] => 0
  | x::xs => sumW xs (weight x) + tickets xs

theorem field (x y : Load) (xs : List Load) :
    weight x y + sumW xs (weight x) + sumW xs (weight y) = touch x y xs := by
  induction xs with
  | nil => simp [sumW,touch]
  | cons z xs ih =>
    rw [sumW,sumW,touch,← ih]
    omega

theorem splitTickets (x y : Load) (xs : List Load) :
    tickets (x::y::xs) = touch x y xs + tickets xs := by
  rw [tickets,tickets,sumW,← field]
  omega

theorem swapTwo (x y : Load) (xs : List Load) :
    tickets (x::y::xs) = tickets (y::x::xs) := by
  have s : weight x y=weight y x := Nat.add_comm _ _
  rw [splitTickets,splitTickets,← field,← field,s]
  omega

theorem swapMiddle (x y z : Load) (xs : List Load) :
    tickets (x::y::z::xs) = tickets (x::z::y::xs) := by
  have s : weight y z=weight z y := Nat.add_comm _ _
  simp only [tickets, sumW, s]
  omega

theorem afterFirst (p : Bool) (xs : List Load) :
    tickets (marked p::marked (!p)::one::one::xs) =
      4*(xs.length+3) + tickets (one::one::xs) ∧
    tickets (marked p::one::marked (!p)::one::xs) =
      4*(xs.length+3) + tickets (one::one::xs) := by
  have h : tickets (marked p::marked (!p)::one::one::xs) =
      4*(xs.length+3) + tickets (one::one::xs) := by
    rw [splitTickets,(opposite p _).2,List.length_cons,List.length_cons]
  exact ⟨h,(swapMiddle _ _ _ _).trans h⟩

theorem afterSecond (p q : Bool) (xs : List Load) :
    tickets (marked p::marked (!p)::marked q::marked (!q)::xs) =
      4*(xs.length+3) + (4*(xs.length+1)+tickets xs) ∧
    tickets (marked p::marked q::marked (!p)::marked (!q)::xs) =
      4*(xs.length+3) + (4*(xs.length+1)+tickets xs) := by
  have h : tickets (marked p::marked (!p)::marked q::marked (!q)::xs) =
      4*(xs.length+3) + (4*(xs.length+1)+tickets xs) := by
    rw [splitTickets,(opposite p _).2,List.length_cons,List.length_cons,
      splitTickets,(opposite q _).2]
  exact ⟨h,(swapMiddle _ _ _ _).trans h⟩

theorem positiveAfterCross (p q : Bool) (xs : List Load) :
    0 < touch (marked p) (marked q) (marked (!p)::marked (!q)::xs) := by
  have pos : 0 < weight (marked p) (marked (!p)) := by rw [(opposite p []).1]; decide
  rw [touch]; omega

theorem internal11 (xs : List Load) :
    touch one one xs + directed one one + directed one one = 4*(xs.length+1) := by
  rw [unchanged, choices.1]; omega

end Distinctions.Observer.RallyAgain
