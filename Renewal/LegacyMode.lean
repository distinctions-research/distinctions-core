module

public import PendingGap

@[expose] public section

/-!
# Writing a direction with the transitions that also mix it

A path starts in a reversal-even contrast. Its pairing with an odd
observable starts at zero. The change of pairing at each step is
bounded by Cauchy against the squared transport error of that edge.
All scales are cleared. Lists can count repeated path copies to
represent rational frequencies. We assume the path family represents
the actual pending ensemble, including occupations rather than just
the starting jobs.

For the exchange workload we also count the loss on odd-dimensional
invariant blocks. The real spin decomposition and the Wallis bounds
are external inputs to the counting result.
-/

namespace LegacyMode
open Seed

variable {V A C I : Type}

/-- Every allowed step preserves an invariant operator's expectation.
No sequence, including one selected after seeing the path, can change it. -/
def travel (f : A → V → V) (v : V) : List A → V
  | [] => v
  | a::rest => travel f (f a v) rest

theorem frozen (f : A → V → V) (read : V → I)
    (fixed : ∀ a v, read (f a v) = read v) (path : List A) (v : V) :
    read (travel f v path) = read v := by
  induction path generalizing v with
  | nil => rfl
  | cons a rest ih => rw [travel,ih,fixed]

theorem unwritable (f : A → V → V) (read : V → I)
    (fixed : ∀ a v, read (f a v) = read v) (positive negative : List A)
    (x y : V) (same : read x = read y) :
    read (travel f x positive) = read (travel f y negative) := by
  rw [frozen f read fixed, frozen f read fixed, same]

/-- Orthogonal transmission through a single contact. -/
theorem write_step (xs : List V) (before after sent source : V → Int)
    (transport : pair xs before source = pair xs sent source)
    (limit : Int) (bound : Q xs source ≤ limit) :
    sq (pair xs after source - pair xs before source) ≤
      limit * Q xs (fun i => after i - sent i) := by
  have e : pair xs after source - pair xs sent source =
      pair xs (fun i => after i - sent i) source := by
    simp only [pair,Int.sub_mul,sum_sub]
  rw [transport,e,Int.mul_comm limit]
  exact Int.le_trans (cs _ _ _) (Int.mul_le_mul_of_nonneg_left bound (Q_nn _ _))

theorem cauchy (xs : List V) (f : V → Int) :
    sq (S xs f) ≤ (xs.length : Int)*Q xs f := by
  have h := cs xs (fun _ => 1) f
  simp only [pair,Q,Int.one_mul,show sq 1 = 1 by decide,sum_const,Int.mul_one] at h
  exact h

theorem range_total (n : Nat) (f : Nat → Int) :
    S (List.range n) f = total f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have app (xs : List Nat) : S (xs ++ [n]) f = S xs f + f n := by
      induction xs with
      | nil => simp [S]
      | cons x xs ih => rw [List.cons_append,sum_cons,sum_cons,ih,Int.add_assoc]
    rw [List.range_succ,app,total,ih]

theorem path_cost (n : Nat) (z d : Nat → Int) (h : Int)
    (even : z 0 = 0)
    (step : ∀ i, i < n → sq (z i - z (i+1)) ≤ h*d i) :
    sq (z n) ≤ ((n:Int)*h)*total d n := by
  have w := cauchy (List.range n) (fun i => z i - z (i+1))
  rw [range_total,telescope,even,Int.zero_sub,Q,range_total,List.length_range] at w
  rw [show sq (-z n) = sq (z n) by unfold sq; rw [Int.neg_mul_neg]] at w
  have k := total_le step
  rw [total_mul] at k
  rw [Int.mul_assoc]
  exact Int.le_trans w (Int.mul_le_mul_of_nonneg_left k (by omega))

theorem exchange_sums (cs : List C) (xs : List A) (f : C → A → Int) :
    S cs (fun c => S xs (f c)) = S xs (fun e => S cs (fun c => f c e)) := by
  induction cs with
  | nil =>
    change 0 = S xs (fun _ => (0:Int))
    rw [sum_const,Int.mul_zero]
  | cons c tail ih => simp only [sum_cons,sum_add,ih]

/-- d is squared transport error. occ counts the directed edge
visits on each path. L bounds the load against the reference traffic.
The right hand sum is twice the odd-part energy in that traffic. -/
theorem congestion (cs : List C) (edges : List A) (z d : C → Nat → Int)
    (n : C → Nat) (h : C → Int) (occ : C → A → Int)
    (err rate : A → Int) (L : Int)
    (even : ∀ c, z c 0 = 0)
    (step : ∀ c i, i < n c → sq (z c i - z c (i+1)) ≤ h c*d c i)
    (visits : ∀ c, total (d c) (n c) = S edges (fun e => occ c e * err e))
    (nn : ∀ e, 0 ≤ err e)
    (load : ∀ e, S cs (fun c => ((n c:Int)*h c)*occ c e) ≤ L*rate e) :
    sq (S cs (fun c => z c (n c))) ≤
      (cs.length : Int)*(L*S edges (fun e => rate e * err e)) := by
  apply Int.le_trans (cauchy _ _)
  apply Int.mul_le_mul_of_nonneg_left _ (by omega)
  unfold Q
  let w := fun c e => (((n c:Int)*h c)*occ c e)*err e
  have per : ∀ c, sq (z c (n c)) ≤ S edges (w c) := by
    intro c
    have b := path_cost (n c) (z c) (d c) (h c) (even c) (step c)
    rw [visits,← sum_mul] at b
    simpa only [w,Int.mul_assoc] using b
  apply Int.le_trans (sum_le cs (g := fun c => S edges (w c)) (fun c _ => per c))
  rw [exchange_sums,← sum_mul]
  apply sum_le
  intro e _
  have b := Int.mul_le_mul_of_nonneg_right (load e) (nn e)
  have eq : S cs (fun c => w c e) =
      S cs (fun c => ((n c:Int)*h c)*occ c e) * err e := by
    rw [Int.mul_comm _ (err e), ← sum_mul]
    unfold w
    apply congrArg (S cs)
    funext c
    rw [Int.mul_comm]
  rw [eq, ← Int.mul_assoc]
  exact b

/-- Schur multiplicities telescope to the central weight.
The input row is C(2N,N-j) for j = 0,...,N, followed by zero. -/
theorem null_lines (row : Nat → Int) (N : Nat) (last : row (N+1) = 0) :
    total (fun j => row j - row (j+1)) (N+1) = row 0 := by
  rw [telescope,last,Int.sub_zero]

theorem odd_blocks (row dim loss : Nat → Int) (N : Nat) (last : row (N+1) = 0)
    (multiplicity : ∀ j, j ≤ N → 0 ≤ row j - row (j+1))
    (one : ∀ j, j ≤ N → 1 ≤ dim j - loss j) :
    row 0 ≤ total (fun j => (row j - row (j+1))*(dim j - loss j)) (N+1) := by
  have h := null_lines row N last
  rw [← h]
  apply total_le
  intro j hj
  have u := Int.mul_le_mul_of_nonneg_left (one j (by omega)) (multiplicity j (by omega))
  rw [Int.mul_one] at u
  exact u

/-- With 3.1415926 < π < 3.1415927. These are endpoint checks for
1/(π(N+1/2)) < c_N² < 1/(π N), where c_N is the tie probability. -/
theorem wallis_bracket :
    4*(154472:Nat)^2*31415927*(2*3334959+1) < 2*10^7*10^18 ∧
    (10:Nat)^7*10^18 < 4*154472^2*31415926*3334960 := by decide +kernel

/-- If P is the continuation contrast on scale M, inspection of
the same process controls the energy available for writing. -/
theorem dissipation {M P T E D F s g : Int}
    (resp : PendingGap.Response M P T E D F s g) :
    2*E ≤ s*(M-P) := by
  have u := resp.square 1 1
  have v := resp.unused
  have r := Int.mul_le_mul_of_nonneg_left resp.score (Int.le_of_lt resp.rate)
  simp only [Int.one_mul, Int.mul_one, Int.mul_add] at u
  rw [Int.mul_sub]
  omega

theorem price {M P T E D F s g : Int} {a b : Int}
    (resp : PendingGap.Response M P T E D F s g)
    (pos : 0 ≤ a) (write : b*sq P ≤ a*M*(2*E)) :
    b*sq P ≤ (a*s)*M*(M-P) := by
  have u := Int.mul_le_mul_of_nonneg_left (dissipation resp)
    (Int.mul_nonneg pos (Int.le_of_lt resp.scale))
  rw [show a*s*M*(M-P) = a*M*(s*(M-P)) by ac_rfl]
  exact Int.le_trans write u

/-- If a/b is the load times the maximal exit rate, the target
forces a/b > 3234. This is a necessary condition, even at zero gap. -/
theorem target {M P a b : Int}
    (scale : 0 < M) (pos : 0 ≤ a) (base : 0 < b)
    (law : b*sq P ≤ a*M*(M-P)) (ok : 999691056*M ≤ 1000000000*P) :
    3234*b < a := by
  have hM : P ≤ M := by
    by_cases p : P ≤ M
    · exact p
    have zn := Int.mul_nonneg pos (Int.le_of_lt scale)
    have s := Int.mul_nonpos_of_nonneg_of_nonpos zn (show M-P ≤ 0 by omega)
    have q := Int.mul_pos base (Int.mul_pos (show 0 < P by omega) (show 0 < P by omega))
    unfold sq at law
    omega
  by_cases cases : 3234*b < a
  · exact cases
  have u := Int.mul_le_mul_of_nonneg_right (show a ≤ 3234*b by omega)
    (Int.mul_nonneg (show 0 ≤ M by omega) (show 0 ≤ M-P by omega))
  rw [Int.mul_assoc a] at law
  have w : sq P ≤ 3234*(M*(M-P)) := by
    apply Int.le_of_mul_le_mul_left _ base
    rw [← Int.mul_assoc,Int.mul_comm b 3234]
    exact Int.le_trans law u
  have l := Int.mul_self_le_mul_self (show 0 ≤ 999691056*M by omega) ok
  rw [show 999691056*M*(999691056*M) = (999691056*999691056)*(M*M) by ac_rfl,
    show 1000000000*P*(1000000000*P) = (1000000000*1000000000)*(P*P) by ac_rfl] at l
  have k := Int.mul_le_mul_of_nonneg_right ok (Int.le_of_lt scale)
  rw [Int.mul_assoc,Int.mul_assoc,Int.mul_comm P] at k
  have m := Int.mul_pos scale scale
  rw [sq,Int.mul_sub] at w
  omega

theorem balanced_paths {k a b : Int}
    (nonneg : 0 ≤ k) (pos : 0 < b)
    (uniform : a ≤ k*k*b) (pricey : 3234*b < a) : 57 ≤ k := by
  by_cases h : k ≤ 56
  · have u := Int.mul_self_le_mul_self nonneg h
    have v := Int.mul_le_mul_of_nonneg_right u (Int.le_of_lt pos)
    omega
  omega

end LegacyMode
