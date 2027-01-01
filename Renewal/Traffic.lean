module

public import Flux

@[expose] public section

/-!
# What a recurrent signed flow costs

The index can name a time, an edge, a label, or a pair of time-reversed
histories. Forward and backward are the actual masses of these alternatives
in a fixed window, expressed in common units. No stationarity is required.
One can also use counts, in which case the result concerns those counts.

At each index write a = F + B, j = F - B. We clear a denominator q in
the bias r = q j / a. Then cost / q² is exactly Σ j² / a, with zero
assigned to idle contacts. Every finite table has such a denominator.
A detector d assigns credit d to a forward crossing and -d to its reverse.

The cost is a discrepancy between two fluxes. A heat or entropy statement
would require a physical model relating the paired probabilities to that
quantity. Pairing a channel with its actual reverse, counting all visits,
and distinguishing repeatable work from initial stock are modeling choices.
-/
namespace Traffic
open Seed
variable {α : Type}

structure Table (α : Type) where
  forward : α → Nat
  backward : α → Nat

namespace Table

variable (M : Table α)

def gross (x : α) := M.forward x + M.backward x
def flow (x : α) := (M.forward x : Int) - M.backward x
def units (xs : List α) := xs.flatMap (fun x => List.replicate (M.gross x) x)
def volume (xs : List α) : Int := S xs (fun x => M.gross x)
def net (xs : List α) := S xs M.flow
def signed (xs : List α) (d : α → Int) := S xs (fun x => M.flow x * d x)
def load (xs : List α) (d : α → Int) := Q (M.units xs) d
def cost (xs : List α) (r : α → Int) := Q (M.units xs) r

/-- The bias at an idle entry is immaterial to every weighted sum. -/
def Exact (xs : List α) (q : Int) (r : α → Int) :=
  0 < q ∧ ∀ x ∈ xs, (M.gross x : Int) * r x = q * M.flow x

theorem idle (x : α) (h : M.gross x = 0) : M.flow x = 0 := by
  unfold gross at h
  unfold flow
  omega

/-- The product of the positive masses is one possible common scale. -/
theorem clears (as : List Int) :
    ∃ q : Int, 0 < q ∧ ∀ a ∈ as, 0 < a → a ∣ q := by
  induction as with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons a as ih =>
    obtain ⟨q,p,h⟩ := ih
    by_cases ha : 0 < a
    · refine ⟨a*q,Int.mul_pos ha p,?_⟩
      intro b hb pb
      rcases List.mem_cons.mp hb with rfl|k
      · exact ⟨q,rfl⟩
      · obtain ⟨z,e⟩ := h b k pb
        exact ⟨a*z,by rw [e,Int.mul_left_comm]⟩
    · refine ⟨q,p,?_⟩
      intro b hb pb
      rcases List.mem_cons.mp hb with rfl|k
      · contradiction
      · exact h b k pb

def bias (q : Int) (x : α) := (q / (M.gross x : Int)) * M.flow x

theorem exact_of_scale (xs : List α) (q : Int) (pos : 0 < q)
    (dvd : ∀ x ∈ xs, 0 < M.gross x → (M.gross x : Int) ∣ q) :
    M.Exact xs q (M.bias q) := by
  refine ⟨pos,?_⟩
  intro x hx
  by_cases z : M.gross x = 0
  · simp [bias,M.idle x z]
  · unfold bias
    rw [← Int.mul_assoc,Int.mul_comm (M.gross x : Int),Int.ediv_mul_cancel (dvd x hx (by omega))]

theorem exact_exists (xs : List α) : ∃ q : Int, M.Exact xs q (M.bias q) := by
  obtain ⟨q,p,h⟩ := clears (xs.map (fun x => (M.gross x : Int)))
  refine ⟨q,M.exact_of_scale xs q p ?_⟩
  intro x hx px
  exact h _ (List.mem_map.mpr ⟨x,hx,rfl⟩) (by omega)

theorem sum_join (xs ys : List α) (f : α → Int) : S (xs ++ ys) f = S xs f + S ys f := by
  induction xs with
  | nil => simp [S]
  | cons a xs ih => rw [List.cons_append,sum_cons,sum_cons,ih,Int.add_assoc]

theorem weighted (xs : List α) (f : α → Int) :
    S (M.units xs) f = S xs (fun x => (M.gross x : Int) * f x) := by
  have copy (n : Nat) (x : α) : S (List.replicate n x) f = (n : Int)*f x := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      rw [List.replicate_succ,sum_cons,ih,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change S (List.replicate (M.gross x) x ++ M.units xs) f = _
    rw [sum_join,copy,ih,sum_cons]

theorem cost_formula (xs : List α) (r : α → Int) :
    M.cost xs r = S xs (fun x => (M.gross x : Int) * sq (r x)) :=
  M.weighted xs _

theorem exact_line {xs : List α} {q : Int} {r : α → Int} (h : M.Exact xs q r)
    (x : α) (hx : x ∈ xs) :
    (M.gross x : Int) * ((M.gross x : Int) * sq (r x)) = sq q * sq (M.flow x) := by
  rw [← Int.mul_assoc]
  change sq (M.gross x : Int) * sq (r x) = _
  rw [← product_sq,h.2 _ hx,product_sq]

theorem readout {xs : List α} {q : Int} {r : α → Int}
    (h : M.Exact xs q r) (d : α → Int) :
    pair (M.units xs) r d = q * M.signed xs d := by
  unfold pair signed
  rw [weighted,← sum_mul]
  unfold S
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [← Int.mul_assoc,h.2 _ hx,Int.mul_assoc]

theorem signed_limit {xs : List α} {q : Int} {r : α → Int}
    (h : M.Exact xs q r) (d : α → Int) :
    sq (q * M.signed xs d) ≤ M.load xs d * M.cost xs r := by
  rw [← M.readout h d,Int.mul_comm]
  exact cs _ _ _

theorem unit_load (xs : List α) : M.load xs (fun _ => 1) = M.volume xs := by
  unfold load Q volume
  rw [weighted]
  simp only [sq,Int.mul_one]

theorem unit_signed (xs : List α) : M.signed xs (fun _ => 1) = M.net xs := by
  simp only [signed,net,Int.mul_one]

theorem net_limit {xs : List α} {q : Int} {r : α → Int}
    (h : M.Exact xs q r) :
    sq (q * M.net xs) ≤ M.volume xs * M.cost xs r := by
  have e := M.signed_limit h (fun _ => 1)
  rwa [unit_load,unit_signed] at e

theorem volume_nonneg (xs : List α) : 0 ≤ M.volume xs := by
  rw [← M.unit_load]
  exact Q_nn _ _

theorem cost_nonneg (xs : List α) (r : α → Int) : 0 ≤ M.cost xs r := Q_nn _ _

/-- The bias itself is an optimal signed detector. The same contacts
must supply both the observed current and the detector load. -/
theorem optimal_test {xs : List α} {q : Int} {r : α → Int} (h : M.Exact xs q r) :
    q * M.signed xs r = M.cost xs r := (M.readout h r).symm

/-- Variational form. The scaled cost is the smallest universal
constant that controls every signed detector in this window. -/
theorem least_budget {xs : List α} {q : Int} {r : α → Int} (h : M.Exact xs q r)
    (C : Int) (pos : 0 ≤ C) :
    M.cost xs r ≤ C ↔ ∀ d, sq (q * M.signed xs d) ≤ M.load xs d * C := by
  constructor
  · intro k d
    exact Int.le_trans (M.signed_limit h d)
      (Int.mul_le_mul_of_nonneg_left k (Q_nn _ _))
  · intro k
    by_cases p : 0 < M.cost xs r
    · have test := k r
      rw [M.optimal_test h] at test
      exact Int.le_of_mul_le_mul_left test p
    · omega

theorem cost_ceiling {xs : List α} {q : Int} {r : α → Int} (h : M.Exact xs q r) :
    M.cost xs r ≤ sq q * M.volume xs := by
  rw [M.cost_formula,volume,← sum_mul]
  apply sum_le
  intro x hx
  by_cases a : M.gross x = 0
  · simp [a]
  have l : -(M.gross x : Int) ≤ M.flow x ∧ M.flow x ≤ (M.gross x : Int) := by
    unfold gross flow
    omega
  have v : sq (M.flow x) ≤ sq (M.gross x : Int) := by
    by_cases n : 0 ≤ M.flow x
    · exact Int.mul_self_le_mul_self n l.2
    · unfold sq
      rw [← Int.neg_mul_neg (M.flow x)]
      exact Int.mul_self_le_mul_self (by omega) (by omega)
  apply Int.le_of_mul_le_mul_left _ (show 0 < (M.gross x : Int) by omega)
  rw [M.exact_line h x hx,Int.mul_left_comm (M.gross x : Int)]
  exact Int.mul_le_mul_of_nonneg_left v (sq_nn q)

theorem grouped (groups : List (List α)) (f : α → Int) :
    S groups.flatten f = S groups (fun xs => S xs f) := by
  induction groups with
  | nil => rfl
  | cons xs groups ih =>
    rw [List.flatten_cons,sum_join,sum_cons,ih]

theorem zero_square (xs : List α) (f : α → Int) :
    Q xs f = 0 ↔ ∀ x ∈ xs, f x = 0 := by
  induction xs with
  | nil => simp [Q,S]
  | cons x xs ih =>
    change sq (f x) + Q xs f = 0 ↔ _
    constructor
    · intro e
      have nn := Q_nn xs f
      have p := sq_nn (f x)
      have v : sq (f x) = 0 := by omega
      have u : f x = 0 := (Int.mul_eq_zero.mp v).elim id id
      have t := ih.mp (by omega)
      simpa [u] using t
    · intro h
      have u := h x List.mem_cons_self
      have t := ih.mpr (fun i hi => h i (List.mem_cons_of_mem _ hi))
      simp [sq,u,t]

theorem active (xs : List α) (x : α) :
    x ∈ M.units xs ↔ x ∈ xs ∧ 0 < M.gross x := by
  rw [units,List.mem_flatMap]
  constructor
  · rintro ⟨z,h,j⟩
    obtain ⟨pos,rfl⟩ := List.mem_replicate.mp j
    exact ⟨h,by omega⟩
  · rintro ⟨h,p⟩
    exact ⟨x,h,List.mem_replicate.mpr ⟨by omega,rfl⟩⟩

theorem vanishing_cost {xs : List α} {q : Int} {r : α → Int} (h : M.Exact xs q r) :
    M.cost xs r = 0 ↔ ∀ x ∈ xs, M.forward x = M.backward x := by
  rw [cost,zero_square]
  constructor
  · intro hz x hx
    have l := h.2 x hx
    have p := h.1
    by_cases z : M.gross x = 0
    · unfold gross at z; omega
    rw [hz x ((M.active xs x).mpr ⟨hx,by omega⟩),Int.mul_zero] at l
    have f : M.flow x = 0 := (Int.mul_eq_zero.mp l.symm).resolve_left (by omega)
    unfold flow at f
    omega
  · intro bal x hx
    obtain ⟨m,p⟩ := (M.active xs x).mp hx
    have e := h.2 x m
    simp only [flow,bal _ m,Int.sub_self,Int.mul_zero] at e
    exact (Int.mul_eq_zero.mp e).resolve_left (by omega)

/-- A candidate group bias. Enlarge the scale until both the group
and individual ratios are exact, as guaranteed by mean_exists. -/
def aggregate (q : Int) (xs : List α) : Int := (q / M.volume xs) * M.net xs

def ClearGroups (groups : List (List α)) (q : Int) (r : α → Int)
    (mean : List α → Int) :=
  M.Exact groups.flatten q r ∧
    ∀ xs ∈ groups, M.volume xs * mean xs = q * M.net xs

theorem mean_exists (groups : List (List α)) :
    ∃ q, M.ClearGroups groups q (M.bias q) (M.aggregate q) := by
  obtain ⟨q,p,k⟩ := clears
    ((groups.flatten.map (fun x => (M.gross x : Int))) ++ groups.map M.volume)
  have h : M.Exact groups.flatten q (M.bias q) := by
    apply M.exact_of_scale _ _ p
    intro x hx px
    apply k
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
    · omega
  refine ⟨q,h,?_⟩
  intro xs hx
  have exact' : M.Exact xs q (M.bias q) :=
    ⟨p,fun x u => h.2 x (List.mem_flatten.mpr ⟨xs,hx,u⟩)⟩
  by_cases pos : 0 < M.volume xs
  · have d := k (M.volume xs) (List.mem_append_right _
      (List.mem_map.mpr ⟨xs,hx,rfl⟩)) pos
    unfold aggregate
    rw [← Int.mul_assoc,Int.mul_comm (M.volume xs),Int.ediv_mul_cancel d]
  · have n := M.volume_nonneg xs
    have z : M.volume xs = 0 := by omega
    have b := M.net_limit exact'
    rw [z,Int.zero_mul] at b
    have j := sq_nn (q*M.net xs)
    have e : sq (q*M.net xs) = 0 := by omega
    rw [z,Int.zero_mul]
    exact ((Int.mul_eq_zero.mp e).elim id id).symm

def residual (r : α → Int) (m : Int) (xs : List α) :=
  M.cost xs (fun x => r x - m)

theorem variance {xs : List α} {q m : Int} {r : α → Int} (h : M.Exact xs q r)
    (avg : M.volume xs * m = q * M.net xs) :
    M.cost xs r = M.volume xs * sq m + M.residual r m xs := by
  have a := M.readout h (fun _ => m)
  have b : M.signed xs (fun _ => m) = m*M.net xs := by
    simp only [signed,net,Int.mul_comm _ m,sum_mul]
  have c : Q (M.units xs) (fun _ => m) = M.volume xs * sq m := by
    unfold Q volume
    rw [weighted]
    simp only [Int.mul_comm _ (sq m),sum_mul]
  have d : pair (M.units xs) r (fun _ => m) = M.volume xs * sq m := by
    rw [a,b,Int.mul_left_comm q,← avg,sq,Int.mul_left_comm m]
  unfold residual cost
  rw [Q_sub,c,d]
  omega

/-- Hiding time or edge labels discards exactly the within-group
variation of the bias. Groups form a partition of the listed occurrences
by construction. A repeated occurrence is counted with multiplicity. -/
theorem decomposition {groups : List (List α)} {q : Int} {r : α → Int}
    {mean : List α → Int} (h : M.ClearGroups groups q r mean) :
    M.cost groups.flatten r =
      S groups (fun xs => M.volume xs * sq (mean xs)) +
      S groups (fun xs => M.residual r (mean xs) xs) := by
  rw [cost_formula,grouped,← sum_add]
  unfold S
  congr 1
  apply List.map_congr_left
  intro xs hx
  have lo : M.Exact xs q r :=
    ⟨h.1.1,fun x u => h.1.2 x (List.mem_flatten.mpr ⟨xs,hx,u⟩)⟩
  exact (M.cost_formula xs r).symm.trans (M.variance lo (h.2 xs hx))

theorem coarsen {groups : List (List α)} {q : Int} {r : α → Int}
    {mean : List α → Int} (h : M.ClearGroups groups q r mean) :
    S groups (fun xs => M.volume xs * sq (mean xs)) ≤ M.cost groups.flatten r := by
  have s : S groups (fun _ => 0) ≤ S groups (fun xs => M.residual r (mean xs) xs) :=
    sum_le _ (fun _ _ => Q_nn _ _)
  rw [sum_const,Int.mul_zero] at s
  rw [M.decomposition h]
  omega

theorem tight_iff {xs : List α} {q m : Int} {r : α → Int}
    (h : M.Exact xs q r) (p : 0 < M.volume xs)
    (avg : M.volume xs * m = q * M.net xs) :
    sq (q * M.net xs) = M.volume xs * M.cost xs r ↔
      ∀ x ∈ xs, 0 < M.gross x → r x = m := by
  rw [← avg,product_sq,M.variance h avg,Int.mul_add,sq,
    Int.mul_assoc (M.volume xs) (M.volume xs)]
  have e : M.residual r m xs = 0 ↔ ∀ x ∈ xs, 0 < M.gross x → r x = m := by
    unfold residual cost
    rw [zero_square]
    simp only [active,Int.sub_eq_zero, and_imp]
  rw [← e]
  constructor
  · intro j
    have t : M.volume xs * M.residual r m xs = 0 := by omega
    exact (Int.mul_eq_zero.mp t).resolve_left (by omega)
  · intro t
    rw [t,Int.mul_zero,Int.add_zero]

end Table
end Traffic
