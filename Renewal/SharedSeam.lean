module

public import Std

@[expose] public section

/-!
# Counts of actual signed contacts in a finite connector

An idle contact gets one entry of its prescribed weight regardless of
which local orders would permit it. A working contact records its sign. Two successive working
contacts must agree. Each link may have a different rational activity,
represented by integer multiplicities for idle and for each working sign.

This file distinguishes standalone connectors from connectors attached
to two independently oriented active populations. It gives a factor-four
comparison of their transmission probabilities by counting signed
histories, without immobile sign labels at idle internal vertices.
-/
namespace SharedSeam

abbrev Mark := Option Bool
structure Link where
  idle : Nat
  work : Nat

def ok : Mark → Mark → Bool
  | some a, some b => a == b
  | _, _ => true

/-- One signed history and its integer multiplicity. -/
abbrev Row := List Mark × Nat

def extend (x : Mark) (n : Nat) (rs : List Row) : List Row :=
  rs.map fun r => (x :: r.1,n * r.2)

def insert (x y : Mark) (w : Nat) (rs : List Row) : List Row :=
  if ok x y then extend y w rs else []

/-- The two outer marks encode boundary conditions. They contribute no
multiplicity. The rows record only the interior contacts. -/
def histories (x : Mark) : List Link → Mark → List Row
  | [], y => if ok x y then [([],1)] else []
  | l::ls,y =>
    extend none l.idle (histories none ls y) ++
    insert x (some true) l.work (histories (some true) ls y) ++
    insert x (some false) l.work (histories (some false) ls y)

def mass (rs : List Row) := (rs.map Prod.snd).sum

def full (rs : List Row) :=
  (rs.map fun r => if r.1.all Option.isSome then r.2 else 0).sum

def count (x : Mark) (ls : List Link) (y : Mark) := mass (histories x ls y)
def transmitted (x : Mark) (ls : List Link) (y : Mark) := full (histories x ls y)

theorem append (rs ss : List Row) :
    mass (rs ++ ss) = mass rs + mass ss ∧ full (rs ++ ss) = full rs + full ss := by
  induction rs with
  | nil => simp [mass,full]
  | cons r rs ih =>
    simp only [mass,full,List.cons_append,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih.1,ih.2,Nat.add_assoc,Nat.add_assoc]
    exact ⟨rfl,rfl⟩

theorem extend_count (x : Mark) (w : Nat) (rs : List Row) :
    mass (extend x w rs) = w * mass rs ∧
    full (extend x w rs) = if x.isSome then w * full rs else 0 := by
  induction rs with
  | nil => simp [extend,mass,full]
  | cons r rs ih =>
    simp only [mass,full,extend,List.map_cons,List.sum_cons,List.all_cons] at ih ⊢
    rw [ih.1,ih.2,Nat.mul_add,Nat.mul_add]
    cases x <;> by_cases e : r.1.all Option.isSome = true <;> simp [e]

private theorem step (x : Mark) (l : Link) (ls : List Link) (y : Mark) :
    count x (l::ls) y = l.idle * count none ls y +
      (if ok x (some true) then l.work * count (some true) ls y else 0) +
      (if ok x (some false) then l.work * count (some false) ls y else 0) := by
  simp only [count,histories,(append _ _).1,(extend_count _ _ _).1,insert]
  cases x with
  | none => simp [ok,(extend_count _ _ _).1]
  | some a => cases a <;> simp [ok,(extend_count _ _ _).1,show mass [] = 0 from rfl]

private theorem travel (x : Mark) (l : Link) (ls : List Link) (y : Mark) :
    transmitted x (l::ls) y =
      (if ok x (some true) then l.work * transmitted (some true) ls y else 0) +
      (if ok x (some false) then l.work * transmitted (some false) ls y else 0) := by
  simp only [transmitted,histories,(append _ _).2,(extend_count _ _ _).2,insert]
  cases x with
  | none => simp [ok,(extend_count _ _ _).2]
  | some a => cases a <;> simp [ok,(extend_count _ _ _).2,show full [] = 0 from rfl]

def jobs : List Link → Nat
  | [] => 1
  | l::ls => l.work * jobs ls

theorem signed_path (a : Bool) (ls : List Link) (y : Mark) :
    transmitted (some a) ls y = if ok (some a) y then jobs ls else 0 := by
  induction ls with
  | nil =>
    simp only [transmitted,histories,jobs]
    split <;> rfl
  | cons l ls ih =>
    rw [travel]
    cases a <;> cases y <;> simp [ok,ih,jobs] <;> (try split) <;> simp_all

theorem standalone (l : Link) (ls : List Link) :
    transmitted none (l::ls) none = 2 * jobs (l::ls) := by
  rw [travel,signed_path,signed_path]
  simp [ok,jobs,Nat.two_mul]

def same (ls : List Link) := count (some true) ls (some true)
def opposite (ls : List Link) := count (some true) ls (some false)
def free (ls : List Link) := count none ls none

theorem reflect (x : Mark) (ls : List Link) (y : Mark) :
    count (x.map (!·)) ls (y.map (!·)) = count x ls y := by
  induction ls generalizing x with
  | nil =>
    cases x with
    | none => rfl
    | some a => cases y with
      | none => rfl
      | some b => cases a <;> cases b <;> rfl
  | cons l ls ih =>
    have p := ih (some false)
    have m := ih (some true)
    have z := ih none
    change count (some true) ls _ = _ at p
    change count (some false) ls _ = _ at m
    change count none ls _ = _ at z
    rw [step,step,z,p,m]
    cases x with
    | none => simp [ok,Nat.add_right_comm]
    | some a => cases a <;> simp [ok]

/-- The entire excess mass favoring equal signs consists of chains in
which every contact works. -/
theorem gap (ls : List Link) : same ls = opposite ls + jobs ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have eq : count none ls (some false) = count none ls (some true) := reflect none ls (some true)
    simp only [same,opposite] at ih ⊢
    rw [step,step,eq,ih,jobs]
    simp [ok,Nat.mul_add,Nat.add_assoc]

/-- Adding a working terminal to the right allows either one or two signs
for each fixed signed history. The bound counts both extensions. -/
theorem add_right (x : Mark) (ls : List Link) :
    count x ls none ≤ count x ls (some true) + count x ls (some false) ∧
    count x ls (some true) + count x ls (some false) ≤ 2 * count x ls none := by
  induction ls generalizing x with
  | nil =>
    cases x with
    | none => exact ⟨by decide, by decide⟩
    | some a => cases a <;> exact ⟨by decide, by decide⟩
  | cons l ls ih =>
    have weighted (z : Mark) (w : Nat) :
        w * count z ls none ≤ w * count z ls (some true) + w * count z ls (some false) ∧
        w * count z ls (some true) + w * count z ls (some false) ≤ 2 * (w * count z ls none) := by
      rw [← Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm 2,Nat.mul_assoc]
      exact ⟨Nat.mul_le_mul_left w (ih z).1, Nat.mul_le_mul_left w (ih z).2⟩
    have a := weighted none l.idle
    have b := weighted (some true) l.work
    have c := weighted (some false) l.work
    simp only [step]
    cases x with
    | none => simp only [ok,ite_true] <;> omega
    | some q => cases q <;> simp [ok] <;> omega

/-- The same two-sided comparison when adding a left terminal. -/
theorem add_left (ls : List Link) (y : Mark) :
    count none ls y ≤ count (some true) ls y + count (some false) ls y ∧
    count (some true) ls y + count (some false) ls y ≤ 2 * count none ls y := by
  cases ls with
  | nil =>
    cases y with
    | none => exact ⟨by decide, by decide⟩
    | some a => cases a <;> exact ⟨by decide, by decide⟩
  | cons l ls => simp [step,ok] <;> omega

/-- With both terminals working, half the total mass lies between one
half and twice the standalone mass. The inequalities allow zero weights. -/
theorem denominators (ls : List Link) :
    free ls ≤ 2 * (same ls + opposite ls) ∧ same ls + opposite ls ≤ 2 * free ls := by
  have a := add_left ls none
  have b := add_right (some true) ls
  have c : count (some false) ls none = count (some true) ls none :=
    reflect (some true) ls none
  unfold free same opposite
  omega

/-- Cross-multiplied comparison. Divide by the two positive masses
to obtain p(free)/4 ≤ p(attached) ≤ p(free). In the attached experiment
the left terminal is fixed and the right one summed over both signs. -/
theorem transmission_comparison (l : Link) (ls : List Link) :
    let s := l::ls
    let attached := transmitted (some true) s (some true) + transmitted (some true) s (some false)
    let alone := transmitted none s none
    attached * free s ≤ alone * (same s + opposite s) ∧
    alone * (same s + opposite s) ≤ 4 * (attached * free s) := by
  dsimp only
  rw [standalone,signed_path,signed_path]
  simp only [ok,beq_self_eq_true,ite_true,Bool.true_beq,Bool.false_eq_true,ite_false,Nat.add_zero]
  have d := denominators (l::ls)
  have low := Nat.mul_le_mul_left (jobs (l::ls)) d.1
  have high := Nat.mul_le_mul_left (jobs (l::ls)) d.2
  rw [← Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc] at low high
  rw [Nat.mul_assoc]
  omega

/-- Exact partition recurrence for a heterogeneous chain. For identical
links of idle weight one and working weight λ the coefficients are
1 + λ and λ. -/
theorem recurrence (l k : Link) (ls : List Link) :
    free (l::k::ls) =
      (l.idle + l.work) * free (k::ls) + (l.work * k.idle) * free ls := by
  simp [free,step,ok,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  ac_rfl

/-- Independent connector interiors, with the same oriented populations
on their boundaries. The right terminal sign is shared by all chains. -/
def parallel (y : Bool) : List (List Link) → Nat
  | [] => 1
  | ls::rest => count (some true) ls (some y) * parallel y rest

def product : List Nat → Nat
  | [] => 1
  | n::ns => n * product ns

/-- A connector either fails to transmit or contributes one copy of the
working product to the equal-sign total. -/
theorem parallel_mass (chains : List (List Link)) :
    parallel true chains = product (chains.map fun ls => opposite ls + jobs ls) ∧
    parallel false chains = product (chains.map opposite) := by
  induction chains with
  | nil => exact ⟨rfl,rfl⟩
  | cons ls rest ih =>
    rw [parallel,parallel,ih.1,ih.2,← same,← opposite,gap]
    simp [product]

/-- For n separate contacts, disagreement has relative mass
idle^n / ((idle + work)^n + idle^n) under equal prior weights. -/
theorem direct_contacts (l : Link) (n : Nat) :
    parallel true (List.replicate n [l]) = (l.idle + l.work) ^ n ∧
    parallel false (List.replicate n [l]) = l.idle ^ n := by
  have u : opposite [l] = l.idle := by
    unfold opposite
    rw [step]
    change l.idle * 1 + l.work * 0 + 0 = _
    simp
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ,parallel,parallel,ih.1,ih.2,← same,← opposite,gap,u]
    simp [jobs,Nat.pow_succ,Nat.mul_comm]

end SharedSeam
