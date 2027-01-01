module

public import Std

@[expose] public section

/-!
# Which Way Does a Repair Point?  The translating rails

The two arms at a given depth are paired. At each step a packet moves
one site right. Only the link from -1 to 0 changes its contents. The
input to this construction is the reversible coding of a visible answer
at each local displacement. The inverse coding at the new displacement
forces both updated payloads. For the paper, encode by adding the
displacement and decode by subtracting it.

The bilateral trace theorem starts from arbitrary station readings,
without preferences about the time orientation. The finite current
identities refer to marked blocks of the same material on both cuts.
No reservoir preparation or infinite-volume statement is assumed.
-/

namespace RepairDirection

variable {A D : Type}

structure Codec (A D : Type) where
  encode : A → D → D
  decode : A → D → D
  read_write : ∀ a z, encode a (decode a z) = z
  write_read : ∀ a z, decode a (encode a z) = z

structure Packet (A D : Type) where
  u : A
  y : A
  z : D
  w : D
  program : A

variable (c : Codec A D)

def owed (p : Packet A D) := (c.encode p.u p.z, c.encode p.u p.w)

def gate (p : Packet A D) : Packet A D :=
  ⟨p.y, p.u, c.decode p.y (owed c p).1, c.decode p.y (owed c p).2, p.program⟩

theorem conserved (p : Packet A D) : owed c (gate c p) = owed c p := by
  simp [owed,gate,c.read_write]

theorem forced (p q : Packet A D) (hu : q.u = p.y) (hy : q.y = p.u)
    (hb : q.program = p.program) (hf : owed c q = owed c p) :
    q = gate c p := by
  cases q
  simp only [owed,Prod.mk.injEq] at hf
  simp only at hu hy hb
  simp [gate,owed,← hu,hy,hb,← hf.1,← hf.2,c.write_read]

theorem reciprocal (p : Packet A D) : gate c (gate c p) = p :=
  (forced c (gate c p) p rfl rfl rfl (conserved c p).symm).symm

abbrev Tape (A D : Type) := Int → Packet A D

def step (x : Tape A D) : Tape A D := fun j =>
  if j = 0 then gate c (x (j-1)) else x (j-1)

def back (x : Tape A D) : Tape A D := fun j =>
  if j+1 = 0 then gate c (x (j+1)) else x (j+1)

def rev (x : Tape A D) : Tape A D := fun j => x (-1-j)

theorem inverse (x : Tape A D) : back c (step c x) = x ∧ step c (back c x) = x := by
  constructor <;> funext j
  · simp only [step,back,Int.add_sub_cancel]
    split <;> simp [reciprocal]
  · simp only [step,back,Int.sub_add_cancel]
    split <;> simp [reciprocal]

theorem time_reversal (x : Tape A D) : rev (step c (rev x)) = back c x := by
  funext j
  simp only [rev,step,back,show -1-(-1-j-1) = j+1 by omega,show -1-j = 0 ↔ j+1 = 0 by omega]

theorem reflect_twice (x : Tape A D) : rev (rev x) = x := by
  funext j
  simp only [rev,show -1-(-1-j) = j by omega]

/-- Packet r crosses between cuts r and r+1. -/
def history (s : Tape A D) (t : Int) : Tape A D := fun j =>
  if j < 0 then s (t-j-1) else gate c (s (t-j-1))

theorem crossing (s : Tape A D) (r : Int) :
    history c s r (-1) = s r ∧ history c s (r+1) 0 = gate c (s r) := by
  simp [history,show r-(-1)-1 = r by omega]

theorem evolves (s : Tape A D) (t : Int) :
    history c s (t+1) = step c (history c s t) := by
  funext j
  simp only [history,step,show t-(j-1)-1 = t+1-j-1 by omega]
  split <;> split <;> split <;> first | rfl | omega

/-- Read the station in any complete trajectory to recover the unique
incoming word for every crossing. This proves there are no additional
hidden consistency conditions between successive windows. -/
theorem representation (H : Int → Tape A D) (law : ∀ t, H (t+1) = step c (H t)) :
    H = history c (fun r => H r (-1)) := by
  let s := fun r => H r (-1)
  have incoming (r : Int) (n : Nat) : H (r-n) (-1-n) = s r := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      have u := law (r-↑(n+1))
      rw [show r-↑(n+1:Nat)+1 = r-n by omega] at u
      rw [u] at ih
      simp only [step,ite_eq_right (show (-1: Int)-n ≠ 0 by omega),
        show (-1:Int)-n-1 = -1-↑(n+1:Nat) by omega] at ih
      exact ih
  have outgoing (r : Int) (n : Nat) : H (r+1+n) n = gate c (s r) := by
    induction n with
    | zero => simp [law r,step,s]
    | succ n ih =>
      rw [show r+1+↑(n+1:Nat) = r+1+n+1 by omega, law (r+1+n), step,
        ite_eq_right (by omega),show (↑(n+1:Nat):Int)-1 = n by omega]
      exact ih
  funext t j
  change H t j = history c s t j
  unfold history
  split
  · have h := incoming (t-j-1) (-1-j).toNat
    rw [show t-j-1-↑(-1-j).toNat = t by omega,show (-1:Int)-↑(-1-j).toNat = j by omega] at h
    exact h
  · have h := outgoing (t-j-1) j.toNat
    rw [show t-j-1+1+↑j.toNat = t by omega,show (↑j.toNat:Int) = j by omega] at h
    exact h

theorem reverse_history (s : Tape A D) (t : Int) :
    history c (fun r => gate c (s (-1-r))) t = rev (history c s (-t)) := by
  funext j
  simp only [history,rev,reciprocal,show -t-(-1-j)-1 = -1-(t-j-1) by omega]
  split <;> split <;> first | rfl | omega

/-- Two consecutive jobs are both incoming on the early cut and both
outgoing on the late cut. Apply this separately to each neighboring rail. -/
theorem window (s : Tape A D) (t : Int) :
    (history c s (t-1) (-1), history c s (t-1) (-2)) = (s (t-1),s t) ∧
    (history c s (t+1) 1, history c s (t+1) 0) = (gate c (s (t-1)),gate c (s t)) := by
  simp [history, show t-1-(-1)-1 = t-1 by omega,
    show t-1+2-1 = t by omega, show t+1-1-1 = t-1 by omega]


/-- Follow a marked packet through the two velocity channels. -/
def sample (s : Tape A D) (t r : Int) : Packet A D := history c s t (t-r-1)

theorem positions (s : Tape A D) (t r : Int) :
    sample c s t r = if t ≤ r then s r else gate c (s r) := by
  simp only [sample,history,show t-(t-r-1)-1 = r by omega,
    show t-r-1 < 0 ↔ t ≤ r by omega]

theorem conserved_along_rail (s : Tape A D) (t r : Int) :
    owed c (sample c s t r) = owed c (s r) := by
  rw [positions]
  split
  · rfl
  · exact conserved _ _

variable [DecidableEq A] (zero : A)

/-- An excitation counts one energy unit regardless of the nonzero label. -/
def level (a : A) : Int := if a = zero then 0 else 1

def flux (p : Packet A D) := level zero p.u - level zero p.y

theorem reversed_flux (p : Packet A D) : flux zero (gate c p) = -flux zero p := by
  simp [gate,flux]
  omega

theorem joint_constant (s : Tape A D) (t r : Int) :
    level zero (sample c s t r).u + level zero (sample c s t r).y =
    level zero (s r).u + level zero (s r).y := by
  rw [positions]
  split
  · rfl
  · simp [gate,Int.add_comm]

def right (s : Tape A D) (t : Int) (block : List Int) :=
  (block.map fun r => level zero (sample c s t r).y).sum

def transferred (s : Tape A D) (block : List Int) :=
  (block.map fun r => flux zero (s r)).sum

/-- Between cuts a and b, the gain of the receiving bank is precisely
the sum of the currents at the contacts in the block. Each marked packet
must cross inside the window. A list with repeats gives weighted sums. -/
theorem balance (s : Tape A D) (a b : Int) (block : List Int)
    (inWindow : ∀ r ∈ block, a ≤ r ∧ r < b) :
    right c zero s b block - right c zero s a block = transferred zero s block := by
  induction block with
  | nil => simp [right,transferred]
  | cons r rs ih =>
    have h := inWindow r List.mem_cons_self
    have t := ih fun i hi => inWindow i (List.mem_cons_of_mem _ hi)
    change level zero (sample c s b r).y + right c zero s b rs -
      (level zero (sample c s a r).y + right c zero s a rs) =
      flux zero (s r) + transferred zero s rs
    rw [positions,positions,ite_eq_right (by omega),ite_eq_left h.1,flux]
    simp only [gate]
    omega

def active (p : Packet A D) : Bool := p.u != zero || p.y != zero

/-- A positive observer calls the late cut working, a negative observer the early. -/
def working (p : Packet A D) (positive : Bool) :=
  if positive then p.y = zero else p.u = zero

omit [DecidableEq A] in
theorem visible (p : Packet A D) (positive : Bool)
    (detect : ∀ a z, c.encode a z = z ↔ a = zero) :
    let q := if positive then gate c p else p
    (owed c p = (q.z,q.w)) ↔ working zero p positive := by
  cases positive
  · simp [owed,detect,working]
  · simp only [ite_true]
    rw [← conserved c p]
    simp [owed,detect,working,gate]

theorem single_direction (p : Packet A D) (positive : Bool) (h : working zero p positive) :
    flux zero p =
      if active zero p then (if positive then 1 else -1) else 0 := by
  cases positive <;> simp [working] at h
  · by_cases hy : p.y = zero <;> simp [active,flux,level,h,hy]
  · by_cases hu : p.u = zero <;> simp [active,flux,level,h,hu]

/-- On a jointly usable window the measured gain equals the signed
number of real repairs. Idle jobs contribute nothing in either direction. -/
theorem measured_current (s : Tape A D) (a b : Int) (block : List Int) (positive : Bool)
    (inWindow : ∀ r ∈ block, a ≤ r ∧ r < b)
    (usable : ∀ r ∈ block, working zero (s r) positive) :
    right c zero s b block - right c zero s a block =
      (if positive then 1 else -1 : Int) *
        ((block.filter fun r => active zero (s r)).length : Int) := by
  rw [balance c zero s a b block inWindow]
  clear inWindow
  induction block with
  | nil => simp [transferred]
  | cons r rs ih =>
    have hr := single_direction zero (s r) positive (usable r List.mem_cons_self)
    have tail := ih fun i hi => usable i (List.mem_cons_of_mem _ hi)
    change flux zero (s r) + transferred zero s rs = _
    rw [hr,tail,List.filter_cons]
    cases active zero (s r) <;> cases positive <;> simp <;> omega

/-- Time reflection of an entire finite experiment changes the sign of
the current, independently of viability or conditioning. -/
theorem reflected_current (s : Tape A D) (block : List Int) :
    transferred zero (fun r => gate c (s (-1-r))) (block.map fun r => -1-r) =
    -transferred zero s block := by
  induction block with
  | nil => simp [transferred]
  | cons r rs ih =>
    simp only [transferred,List.map_cons,List.sum_cons,reversed_flux,
      show -1-(-1-r) = r by omega] at *
    omega


/-! ## Choosing a direction using the inspected past

A list of draws records integer multiplicities. The two rails draw
independently from the same list, and the payload may be any function
of the two draws. Each new packet has this same prior. A signed stake
depending on the whole inspected history can reverse its orientation,
discard a trial, or stop making predictions. It has zero total gain over
all continuations for every finite horizon.
-/

def draws (pool : List A) (data : A → A → D × D × A) : List (Packet A D) :=
  pool.flatMap fun u => pool.map fun y =>
    ⟨u,y,(data u y).1,(data u y).2.1,(data u y).2.2⟩

omit [DecidableEq A] in
private theorem sum_minus (xs : List A) (z : Int) (f : A → Int) :
    (xs.map fun a => z - f a).sum = xs.length * z - (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one,
      Int.add_mul,Int.one_mul,ih]
    omega

private theorem isumAppend (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Int.add_assoc]

private theorem rows (xs ys : List A) (data : A → A → D × D × A) :
    ((xs.flatMap fun u => ys.map fun y =>
      (⟨u,y,(data u y).1,(data u y).2.1,(data u y).2.2⟩ : Packet A D)).map (flux zero)).sum =
    ys.length * (xs.map (level zero)).sum - xs.length * (ys.map (level zero)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.map_append,isumAppend,ih,
      List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,
      Int.one_mul,Int.mul_add,List.map_map,Function.comp_def,flux]
    rw [sum_minus]
    omega

theorem no_prospective_current (pool : List A) (data : A → A → D × D × A) :
    ((draws pool data).map (flux zero)).sum = 0 := by
  rw [draws,rows,Int.sub_self]

abbrev Stake (A D : Type) := List (Packet A D) → Int

/-- A history is kept most recent first. This is the sum of signed gains
over all equally counted continuations of the prescribed length. The first
gain occurs once for every possible suffix. -/
def score (supply : List (Packet A D)) (bet : Stake A D) :
    Nat → List (Packet A D) → Int
  | 0, _ => 0
  | n+1, past =>
    (supply.map fun p => (supply.length : Int)^n * bet past * flux zero p +
      score supply bet n (p::past)).sum

private theorem scale_sum {X : Type} (xs : List X) (c : Int) (f : X → Int) :
    (xs.map fun a => c * f a).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]

theorem no_adaptive_gain (pool : List A) (data : A → A → D × D × A)
    (bet : Stake A D) (n : Nat) (past : List (Packet A D)) :
    score zero (draws pool data) bet n past = 0 := by
  induction n generalizing past with
  | zero => rfl
  | succ n ih =>
    simp only [score,ih,Int.add_zero]
    rw [scale_sum, no_prospective_current, Int.mul_zero]

end RepairDirection
