module

public import Relays

@[expose] public section

/-!
# Protected histories, finite error budgets and classical relay tests

One sample has a single local order at each vertex. Some vertices are
required to retain opposite orders. An edge's budget bounds the number
of samples in which it can lose its strict two-bit relay guarantee.
Tests can differ across samples. Within one test, the same calibrated
table must serve every allowed relay.

The exact feasibility criterion is that every path between opposed
terminals has total budget at least the sample size. Necessity counts
the conflicts along a path. Sufficiency uses thresholds of the capped
shortest-path distance. This is a construction of correlated samples
and makes no assertion that a dynamics generates them or that every
hardware platform permits all cuts. A sample index can be shared randomness.

No enumeration of the graph is needed until prices are assigned.
Parallel links use separate edge identities.
-/

namespace SharedBudgets

variable {V E : Type}

structure Graph (V E : Type) where
  left : E → V
  right : E → V

def pins (src dst : V → Prop) (s : V → Bool) :=
  (∀ v, src v → s v = true) ∧ (∀ v, dst v → s v = false)

/-- A walk from any source, counted with its actual edge budgets.
Each edge can be traversed either way. -/
inductive Walk (g : Graph V E) (src : V → Prop) (b : E → Nat) : V → Nat → Prop
  | start {v} (h : src v) : Walk g src b v 0
  | forward (e : E) {n} (h : Walk g src b (g.left e) n) :
      Walk g src b (g.right e) (n + b e)
  | back (e : E) {n} (h : Walk g src b (g.right e) n) :
      Walk g src b (g.left e) (n + b e)

def separated (g : Graph V E) (src dst : V → Prop) (b : E → Nat) (N : Nat) :=
  ∀ v n, Walk g src b v n → dst v → N ≤ n

def conflicts (g : Graph V E) (s : Nat → V → Bool) (N : Nat) (e : E) :=
  (List.range N).countP fun i => s i (g.left e) != s i (g.right e)

def late (s : Nat → V → Bool) (N : Nat) (v : V) :=
  (List.range N).countP fun i => !(s i v)

theorem late_le (s : Nat → V → Bool) (N : Nat) (v : V) : late s N v ≤ N :=
  by
    unfold late
    exact Nat.le_trans List.countP_le_length (by simp)

theorem late_pins (s : Nat → V → Bool) (N : Nat) (src dst : V → Prop)
    (h : ∀ i, i < N → pins src dst (s i)) :
    (∀ v, src v → late s N v = 0) ∧ (∀ v, dst v → late s N v = N) := by
  induction N with
  | zero => simp [late]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih fun i hi => h i (by omega)
    have k := h n (by omega)
    constructor
    · intro v hv
      simpa [late,List.range_succ,k.1 v hv] using a v hv
    · intro v hv
      simpa [late,List.range_succ,k.2 v hv] using b v hv

theorem late_bound (g : Graph V E) (s : Nat → V → Bool) (N : Nat) (e : E) :
    late s N (g.left e) ≤ late s N (g.right e) + conflicts g s N e ∧
    late s N (g.right e) ≤ late s N (g.left e) + conflicts g s N e := by
  induction N with
  | zero => simp [late,conflicts]
  | succ n ih =>
    simp only [late,conflicts] at ih ⊢
    rw [List.range_succ]
    cases a : s n (g.left e) <;> cases b : s n (g.right e) <;>
      simp [a,b] <;> omega

theorem path_lower (g : Graph V E) (s : Nat → V → Bool) (src dst : V → Prop)
    (b : E → Nat) (N : Nat) (h : ∀ i, i < N → pins src dst (s i))
    (hb : ∀ e, conflicts g s N e ≤ b e) : separated g src dst b N := by
  obtain ⟨a,z⟩ := late_pins s N src dst h
  have reach (v : V) (n : Nat) (w : Walk g src b v n) : late s N v ≤ n := by
    induction w with
    | start p => rw [a _ p]; exact Nat.le_refl _
    | forward e _ ih => exact Nat.le_trans (late_bound g s N e).2 (Nat.add_le_add ih (hb e))
    | back e _ ih => exact Nat.le_trans (late_bound g s N e).1 (Nat.add_le_add ih (hb e))
  intro v n w hv
  rw [← z v hv]
  exact reach v n w

def sweep (d : V → Nat) (i : Nat) (v : V) : Bool := decide (d v ≤ i)

/-- Every swept sign changes at most once in the list of samples. -/
theorem nested (d : V → Nat) {i j : Nat} (h : i ≤ j) (v : V)
    (a : sweep d i v = true) : sweep d j v = true := by
  simp only [sweep,decide_eq_true_eq] at *
  exact Nat.le_trans a h

private theorem distance (x y N : Nat) :
    ((List.range N).countP fun i => decide (x ≤ i) != decide (y ≤ i)) =
      (min x N - min y N) + (min y N - min x N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.countP_append,ih]
    by_cases a : x ≤ n <;> by_cases b : y ≤ n <;> simp [a,b] <;> omega

theorem sweep_count (g : Graph V E) (N : Nat) (d : V → Nat) (hd : ∀ v, d v ≤ N)
    (e : E) : conflicts g (sweep d) N e =
      (d (g.left e) - d (g.right e)) + (d (g.right e) - d (g.left e)) := by
  simpa only [conflicts,sweep,Nat.min_eq_left (hd _)] using
    distance (d (g.left e)) (d (g.right e)) N

/-- Any collection of sign assignments can be replaced by nested cuts
with the same vertex marginals and no increase on any edge. -/
theorem compress (g : Graph V E) (s : Nat → V → Bool) (N : Nat) :
    let t := sweep (late s N)
    (∀ v, late t N v = late s N v) ∧
    ∀ e, conflicts g t N e ≤ conflicts g s N e := by
  constructor
  · intro v
    have a := distance (late s N v) 0 N
    rw [Nat.min_eq_left (late_le s N v)] at a
    simpa [late,sweep] using a
  · intro e
    rw [sweep_count _ _ _ (late_le _ _)]
    have := late_bound g s N e
    omega

private theorem least (p : Nat → Prop) (n : Nat) (hn : p n) :
    ∃ k, p k ∧ ∀ m, p m → k ≤ m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases low : ∃ k, k < n ∧ p k
    · obtain ⟨k,hk,hp⟩ := low
      exact ih k hk hp
    · exact ⟨n,hn,fun m hm => Nat.le_of_not_gt (fun h => low ⟨m,h,hm⟩)⟩

theorem potential (g : Graph V E) (src dst : V → Prop) (b : E → Nat) (N : Nat)
    (h : separated g src dst b N) :
    ∃ d : V → Nat, (∀ v, d v ≤ N) ∧
      (∀ v, src v → d v = 0) ∧ (∀ v, dst v → d v = N) ∧
      ∀ e, d (g.left e) ≤ d (g.right e) + b e ∧
           d (g.right e) ≤ d (g.left e) + b e := by
  let ok := fun v n => n = N ∨ Walk g src b v n
  have ex (v : V) := least (ok v) N (.inl rfl)
  let d := fun v => Classical.choose (ex v)
  have att (v : V) : ok v (d v) := (Classical.choose_spec (ex v)).1
  have bound (v : V) (n : Nat) (hn : ok v n) : d v ≤ n :=
    (Classical.choose_spec (ex v)).2 n hn
  have cap (v : V) := bound v N (.inl rfl)
  refine ⟨d,cap,?_,?_,?_⟩
  · intro v hv
    exact Nat.eq_zero_of_le_zero (bound v 0 (.inr (.start hv)))
  · intro v hv
    rcases att v with eq|w
    · exact eq
    · exact Nat.le_antisymm (cap v) (h v (d v) w hv)
  · intro e
    constructor
    · rcases att (g.right e) with eq|w
      · rw [eq]; exact Nat.le_trans (cap _) (Nat.le_add_right _ _)
      · exact bound _ _ (.inr (.back e w))
    · rcases att (g.left e) with eq|w
      · rw [eq]; exact Nat.le_trans (cap _) (Nat.le_add_right _ _)
      · exact bound _ _ (.inr (.forward e w))

theorem feasible_iff (g : Graph V E) (src dst : V → Prop) (b : E → Nat) (N : Nat) :
    (∃ s, (∀ i, i < N → pins src dst (s i)) ∧ ∀ e, conflicts g s N e ≤ b e) ↔
    separated g src dst b N := by
  constructor
  · rintro ⟨s,h,hb⟩
    exact path_lower g s src dst b N h hb
  · intro h
    obtain ⟨d,cap,a,z,edge⟩ := potential g src dst b N h
    refine ⟨sweep d,?_,?_⟩
    · intro i hi
      exact ⟨fun v hv => by simp [sweep,a v hv],fun v hv => by simp [sweep,z v hv,hi]⟩
    · intro e
      rw [sweep_count _ _ _ cap]
      have := edge e
      omega

/-! ## From two-bit relay tables to cuts

The only normalization test needed for opposite orientations is the
pair of reversible local bit shifts from Relays. The strict score is
more than one half. Losing the guarantee allows equality with one half.
The converse below uses independent modules permitted to adapt to
the prescribed orders, one calibrated table per link and sample. -/

open Relays

abbrev Kernel := Bool × Bool → Bool × Bool → Nat

def passes (K : Kernel) : Bool :=
  decide (mass twoBits K < 2 * event twoBits K (fun i a => decide (a = Prod.swap i)))

def calibrated (K : Kernel) (opposed : Prop) :=
  ∃ d : Nat, 0 < d ∧ (∀ a, tot twoBits (fun i => K i a) = d) ∧
    (opposed → ∀ h, score twoBits K (pairRelay bitShift bitShift h) ≤ d)

def cut (g : Graph V E) (s : V → Bool) (e : E) :=
  s (g.left e) != s (g.right e)

def tested (g : Graph V E) (s : V → Bool) (K : E → Kernel) :=
  ∀ e, calibrated (K e) (cut g s e = true)

theorem propagation (g : Graph V E) (s : V → Bool) (K : E → Kernel)
    (h : tested g s K) (e : E) (cross : cut g s e = true) : passes (K e) = false := by
  obtain ⟨d,_,cal,norm⟩ := h e
  have u := bit_joint (K e) d cal (norm cross)
  exact decide_eq_false (Nat.not_lt_of_ge u)

theorem passive_full : passes passive = true := by decide

def independent (g : Graph V E) (s : V → Bool) (e : E) : Kernel :=
  if cut g s e then source else passive

theorem available (g : Graph V E) (s : V → Bool) :
    tested g s (independent g s) ∧
      ∀ e, (!passes (independent g s e)) = cut g s e := by
  constructor
  · intro e
    unfold independent
    cases h : cut g s e
    · exact ⟨1,by decide,passive_calibration,fun a => Bool.false_ne_true a |>.elim⟩
    · exact ⟨1,by decide,source_calibration,fun _ v => Nat.le_of_eq (source_normal v)⟩
  · intro e
    unfold independent
    cases cut g s e <;> decide

/-- The list enumerates physical links. A repeated identifier charges
the link repeatedly, so use distinct identifiers for a once-only bill. -/
def bill (edges : List E) (price : E → Nat) (lost : E → Bool) :=
  tot edges fun e => if lost e then price e else 0

def cutBill (g : Graph V E) (edges : List E) (price : E → Nat) (s : V → Bool) :=
  bill edges price (cut g s)

def relayBill (edges : List E) (price : E → Nat) (K : E → Kernel) :=
  bill edges price (fun e => !passes (K e))

theorem cut_lower (g : Graph V E) (edges : List E) (price : E → Nat)
    (s : V → Bool) (K : E → Kernel) (h : tested g s K) :
    cutBill g edges price s ≤ relayBill edges price K := by
  apply tot_mono
  intro e _
  cases u : cut g s e with
  | false => exact Nat.zero_le _
  | true => simp [propagation g s K h e u]

theorem cut_exact (g : Graph V E) (edges : List E) (price : E → Nat)
    (s : V → Bool) : relayBill edges price (independent g s) = cutBill g edges price s := by
  unfold relayBill cutBill
  simp only [(available g s).2]

/-- Finite weighted minimum cut with an explicit attaining family of
relay tables. If a technology disallows independent tables, cut_lower
still applies. -/
theorem minimum_cut (g : Graph V E) (src dst : V → Prop) (edges : List E)
    (price : E → Nat) (disjoint : ∀ v, src v → ¬dst v) :
    ∃ s K, pins src dst s ∧ tested g s K ∧
      cutBill g edges price s = relayBill edges price K ∧
      (∀ t, pins src dst t → cutBill g edges price s ≤ cutBill g edges price t) ∧
      ∀ t R, pins src dst t → tested g t R →
        relayBill edges price K ≤ relayBill edges price R := by
  classical
  let t₀ := fun v => decide (src v)
  have h₀ : pins src dst t₀ :=
    ⟨fun _ hv => decide_eq_true hv,
     fun v hv => decide_eq_false (fun a => disjoint v a hv)⟩
  let att := fun n => ∃ s, pins src dst s ∧ cutBill g edges price s = n
  obtain ⟨n,⟨s,hs,eq⟩,minim⟩ := least att (cutBill g edges price t₀) ⟨t₀,h₀,rfl⟩
  have hmin (t) (ht : pins src dst t) : cutBill g edges price s ≤ cutBill g edges price t :=
    eq.symm ▸ minim _ ⟨t,ht,rfl⟩
  refine ⟨s,independent g s,hs,(available g s).1,(cut_exact g edges price s).symm,hmin,?_⟩
  intro t R ht hR
  rw [cut_exact]
  exact Nat.le_trans (hmin _ ht) (cut_lower _ _ _ _ _ hR)

def misses (K : Nat → E → Kernel) (N : Nat) (e : E) :=
  (List.range N).countP fun i => !passes (K i e)

theorem count_conflicts (g : Graph V E) (s : Nat → V → Bool) (K : Nat → E → Kernel)
    (N : Nat) (h : ∀ i, i < N → tested g (s i) (K i)) (e : E) :
    conflicts g s N e ≤ misses K N e := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have tail := ih fun i hi => h i (by omega)
    have p := propagation g (s n) (K n) (h n (by omega)) e
    unfold cut at p
    simp only [conflicts,misses] at tail ⊢
    rw [List.range_succ,List.countP_append,List.countP_append]
    by_cases x : (s n (g.left e) != s n (g.right e)) = true
    · simp [x,p x]; exact tail
    · simp [x]; omega

/-- Sharp joint feasibility under individual miss limits. In the
necessary direction the condition of being calibrated refers to each
sample separately, so averaging tables cannot evade the path bound. -/
theorem relay_budgets (g : Graph V E) (src dst : V → Prop) (b : E → Nat) (N : Nat) :
    (∃ (s : Nat → V → Bool) (K : Nat → E → Kernel),
      (∀ i, i < N → pins src dst (s i) ∧ tested g (s i) (K i)) ∧
      ∀ e, misses K N e ≤ b e) ↔ separated g src dst b N := by
  constructor
  · rintro ⟨s,K,h,bound⟩
    exact path_lower g s src dst b N (fun i hi => (h i hi).1) (fun e =>
      Nat.le_trans (count_conflicts g s K N (fun i hi => (h i hi).2) e) (bound e))
  · intro h
    obtain ⟨s,r,z⟩ := (feasible_iff g src dst b N).mpr h
    refine ⟨s,fun i => independent g (s i),fun i hi => ⟨r i hi,(available g (s i)).1⟩,?_⟩
    intro e
    have eq (i : Nat) := (available g (s i)).2 e
    simp only [misses,eq]
    exact z e

end SharedBudgets
