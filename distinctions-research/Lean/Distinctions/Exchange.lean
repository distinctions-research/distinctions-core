module

public import Distinctions.Memory

@[expose] public section

/-!
# How many exchanges reveal a network?

Here we formalize the communication and coding arguments in §§1–1.2
and the extremal grouping calculation in §§3.2–3.4. We start downstream
of the choice of a disjoint red and blue cut. Each charged or public
message is a function of one free list and the previous record, exactly
the independence supplied by locality after fixing the other inputs.
The reduction from an arbitrary DAG to this model and the invocation of
integral maximum flow are separate steps.
-/

namespace Distinctions.Exchange

open Distinctions.Networks

/-- A chronological record after fixing the inputs outside the cut.
A step can be nonlinear, depend on all previous messages, and append
an arbitrary number of bits. A neutral step can ignore its list argument. -/
inductive Trace (A B : Type) : (n : Nat) → (A → B → W n) → Prop where
  | nil : Trace A B 0 (fun _ _ => blank 0)
  | red {n k} {t : A → B → W n} (h : Trace A B n t) (f : A → W n → W k) :
      Trace A B (n+k) (fun a b => cat (t a b) (f a (t a b)))
  | blue {n k} {t : A → B → W n} (h : Trace A B n t) (f : B → W n → W k) :
      Trace A B (n+k) (fun a b => cat (t a b) (f b (t a b)))

variable {A B : Type} {n : Nat} {t : A → B → W n}

/-- If opposite corners produce the same record, the crossed corner
produces it too. This holds even with feedback. -/
theorem Trace.rectangle (H : Trace A B n t) {a u : A} {b v : B}
    (e : t a b = t u v) : t a v = t a b := by
  induction H with
  | nil => rfl
  | red h f ih =>
    obtain ⟨e₁,_⟩ := cat_inj e
    dsimp only
    rw [ih e₁]
  | blue h f ih =>
    obtain ⟨e₁,e₂⟩ := cat_inj e
    dsimp only
    rw [ih e₁]
    rw [← e₁] at e₂
    rw [e₂]

/-- Knowing either list and the record identifies the other list. It
suffices for the public part alone to have this property. -/
structure Decodes (t : A → B → W n) : Prop where
  left : ∀ a u b, t a b = t u b → a = u
  right : ∀ a b v, t a b = t a v → b = v

theorem Trace.unique (H : Trace A B n t) (D : Decodes t) {a u : A} {b v : B}
    (e : t a b = t u v) : a = u ∧ b = v := by
  have r := H.rectangle e
  exact ⟨D.left a u v (r.trans e), D.right a b v r.symm⟩

/-- §1.1. For a free bits in red, b free bits in blue, P public bits and
Q bits crossing outward, P+Q ≥ a+b. -/
theorem cut_bound {a b P Q : Nat} {record : W a → W b → W (P+Q)}
    (T : Trace (W a) (W b) (P+Q) record) (D : Decodes record) : a+b ≤ P+Q := by
  have size : 2^(a+b) ≤ 2^(P+Q) := by
    apply fin_size (fun i : W (a+b) => record (low i) (high i))
    intro i j eq
    obtain ⟨ei,ej⟩ := T.unique D eq
    rw [← recat i,ei,ej,recat]
  apply Classical.byContradiction
  intro h
  have lt := Nat.pow_lt_pow_right (a := 2) (by decide) (show P+Q < a+b by omega)
  omega

/-- For every cut with disjoint red and blue sets, a transcript saving m
forces capacity at least m in the doubled network. -/
theorem doubled_cut {a b P Q N m : Nat} {record : W a → W b → W (P+Q)}
    (T : Trace (W a) (W b) (P+Q) record) (D : Decodes record)
    (saving : P+m ≤ N) : m ≤ N-(a+b)+Q := by
  have := cut_bound T D
  omega

/-! ## A binary slot that preserves both bases

The old forms not being replaced are grouped in a single observation h.
A new Boolean form is acceptable exactly when it separates the remaining
collisions of h. Translation compatibility of h is automatic for a list
of linear forms. We prove the slot rule directly from linearity.
-/

def Resolves {X Y : Type} (h : X → Y) (f : X → Bool) : Prop :=
  ∀ x y, h x = h y → f x = f y → x = y

def Compatible {X Y : Type} (plus : X → X → X) (h : X → Y) : Prop :=
  ∀ x y u v, h x = h y → h u = h v → h (plus x u) = h (plus y v)

def Additive {X : Type} (plus : X → X → X) (f : X → Bool) : Prop :=
  ∀ x y, f (plus x y) = (f x ^^ f y)

theorem compatible_linear_list {X : Type} (plus : X → X → X)
    (fs : List (X → Bool)) (forms : ∀ f ∈ fs, Additive plus f) :
    Compatible plus (fun x => fs.map (fun f => f x)) := by
  induction fs with
  | nil => intro x y u v _ _; rfl
  | cons f fs ih =>
    intro x y u v e d
    simp only [List.map_cons,List.cons.injEq] at e d ⊢
    have lin := forms f (by simp)
    exact ⟨by rw [lin,lin,e.1,d.1],
      ih (fun g m => forms g (List.mem_cons_of_mem _ m)) x y u v e.2 d.2⟩

theorem xor_additive {X : Type} {plus : X → X → X} {f g : X → Bool}
    (hf : Additive plus f) (hg : Additive plus g) :
    Additive plus (fun x => f x ^^ g x) := by
  intro x y
  dsimp only
  rw [hf,hg]
  cases f x <;> cases f y <;> cases g x <;> cases g y <;> rfl

theorem resolves_or_xor {X Y : Type} {plus : X → X → X}
    {h : X → Y} {f g : X → Bool} (hs : Compatible plus h)
    (hf : Additive plus f) (hg : Additive plus g) (old : Resolves h f)
    (bad : ¬ Resolves h g) : Resolves h (fun x => f x ^^ g x) := by
  intro u v huv heq
  apply Classical.byContradiction
  intro uv
  apply bad
  intro x y hxy gxy
  apply Classical.byContradiction
  intro xy
  have fxy : f x ≠ f y := fun e => xy (old x y hxy e)
  have fuv : f u ≠ f v := fun e => uv (old u v huv e)
  have eq : plus x u = plus y v := by
    apply old _ _ (hs x y u v hxy huv)
    rw [hf,hf]
    revert fxy fuv
    cases f x <;> cases f y <;> cases f u <;> cases f v <;> decide
  have k := congrArg g eq
  rw [hg,hg,gxy] at k
  dsimp only at heq
  revert k heq fuv
  cases g y <;> cases f u <;> cases f v <;> cases g u <;> cases g v <;> decide

/-- §1.2. A and B are the two restrictions of each form. Choose the same
one of three available actions (first path, second path, or their XOR)
for both. No assumption about the dimensions of the lists is needed. -/
theorem shared_slot {Y Z : Type} {pa : A → A → A} {pb : B → B → B}
    {ha : A → Y} {hb : B → Z} {fa ga : A → Bool} {fb gb : B → Bool}
    (ca : Compatible pa ha) (cb : Compatible pb hb)
    (la : Additive pa fa) (lb : Additive pb fb)
    (ma : Additive pa ga) (mb : Additive pb gb)
    (a : Resolves ha fa) (b : Resolves hb gb) :
    (Resolves ha fa ∧ Resolves hb fb) ∨
    (Resolves ha ga ∧ Resolves hb gb) ∨
    (Resolves ha (fun x => fa x ^^ ga x) ∧ Resolves hb (fun y => fb y ^^ gb y)) := by
  by_cases u : Resolves hb fb
  · exact Or.inl ⟨a,u⟩
  by_cases v : Resolves ha ga
  · exact Or.inr (Or.inl ⟨v,b⟩)
  refine Or.inr (Or.inr ⟨resolves_or_xor ca la ma a v,?_⟩)
  have h := resolves_or_xor cb mb lb b u
  intro x y e d
  apply h x y e
  dsimp only
  rw [Bool.xor_comm (gb x),Bool.xor_comm (gb y)]
  exact d

end Distinctions.Exchange


namespace Distinctions.Exchange

/-! ## Integer grouping on the triangular grid -/

/-- Each within-group pair contributes twice to this count. -/
def pairs2 (x : Nat) := x * (x-1)

def shares : List Nat → Nat
  | [] => 0
  | x::xs => pairs2 x + shares xs

theorem pairs_add (x y : Nat) :
    pairs2 (x+y) = pairs2 x + pairs2 y + 2*(x*y) := by
  cases x with
  | zero => simp [pairs2]
  | succ x =>
    cases y with
    | zero => simp [pairs2]
    | succ y =>
      unfold pairs2
      rw [show x+1+(y+1)-1 = x+y+1 by omega, Nat.add_sub_cancel, Nat.add_sub_cancel]
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_comm]
      omega

theorem transfer {k s d r : Nat} (total : s+d = k+r) (a : s ≤ k) (b : r ≤ s) :
    pairs2 s + pairs2 d ≤ pairs2 k + pairs2 r := by
  let x := s-r
  let y := k-s
  have hs : s = r+x := by unfold x; omega
  have hd : d = r+y := by unfold y; omega
  have hk : k = r+x+y := by omega
  rw [hs,hd,hk,pairs_add r x,pairs_add r y,pairs_add (r+x) y,pairs_add r x,Nat.add_mul]
  omega

/-- For *every* list of copy occupancies, including nondivisible m,
the maximum number of shared slots is obtained by filling copies. -/
theorem shares_upper (k a r : Nat) (xs : List Nat) (rem : r ≤ k)
    (size : xs.sum = a*k+r) (cap : ∀ x ∈ xs, x ≤ k) :
    shares xs ≤ a*pairs2 k + pairs2 r := by
  induction xs generalizing a r with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have cx := cap x (by simp)
    have cxs : ∀ y ∈ xs, y ≤ k := fun y h => cap y (List.mem_cons_of_mem _ h)
    rw [List.sum_cons] at size
    rw [shares]
    by_cases b : x ≤ r
    · have h := ih a (r-x) (by omega) (by omega) cxs
      have e := pairs_add x (r-x)
      rw [Nat.add_sub_of_le b] at e
      omega
    · cases a with
      | zero => rw [Nat.zero_mul] at size; omega
      | succ a =>
        rw [Nat.succ_mul] at size
        rw [Nat.succ_mul]
        have h := ih a (k+r-x) (by omega) (by omega) cxs
        have tr := transfer (k := k) (r := r) (s := x) (d := k+r-x) (by omega) cx (by omega)
        omega

def filled (k r : Nat) : Nat → List Nat
  | 0 => [r]
  | a+1 => k :: filled k r a

/-- Attainment. The zero remainder may be retained as an empty copy. -/
theorem shares_attain (k a r : Nat) (rem : r ≤ k) :
    (filled k r a).sum = a*k+r ∧ (∀ x ∈ filled k r a, x ≤ k) ∧
      shares (filled k r a) = a*pairs2 k + pairs2 r := by
  induction a with
  | zero => simp [filled,rem,shares]
  | succ a ih =>
    rw [filled,List.sum_cons,shares,Nat.succ_mul,Nat.succ_mul,ih.1,ih.2.2]
    refine ⟨by omega,?_,by omega⟩
    intro x h
    rcases List.mem_cons.mp h with e|m
    · exact Nat.le_of_eq e
    · exact ih.2.1 x m

def gridBill (m : Nat) (xs : List Nat) : Nat := pairs2 m - shares xs / 2

/-- The exact lower bound in the copy grid, given the forced diagonal
paths and their one shared slot per same-copy unordered pair. -/
theorem grid_min (k a r : Nat) (xs : List Nat) (rem : r ≤ k)
    (size : xs.sum = a*k+r) (cap : ∀ x ∈ xs, x ≤ k) :
    gridBill (a*k+r) (filled k r a) ≤ gridBill (a*k+r) xs := by
  have h := shares_upper k a r xs rem size cap
  unfold gridBill
  rw [(shares_attain k a r rem).2.2]
  omega

theorem five_pair_table :
    [gridBill 5 (filled 1 0 5), gridBill 5 (filled 2 1 2),
     gridBill 5 (filled 3 2 1), gridBill 5 (filled 4 1 1),
     gridBill 5 (filled 5 0 1)] = [20,18,16,14,10] := by decide

/-! ## Repeated workloads

After clearing rational denominators, excess costs are natural numbers.
The only premise needed here is the ability to append a perfectly priced
batch of size d. A moving sum avoids choosing residue-class representatives.
-/

theorem stabilize (f : Nat → Nat) (noninc : ∀ n, f (n+1) ≤ f n) :
    ∃ n, ∀ i, n ≤ i → f (i+1) = f i := by
  suffices h : ∀ m i, f i = m → ∃ n, ∀ j, n ≤ j → f (j+1) = f j from h (f 0) 0 rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro i e
    by_cases lower : ∃ j, f j < m
    · obtain ⟨j,h⟩ := lower
      exact ih _ h j rfl
    · refine ⟨i,?_⟩
      intro j hj
      have up : f j ≤ m := by
        induction hj with
        | refl => exact Nat.le_of_eq e
        | step _ p => exact Nat.le_trans (noninc _) p
      have dn : m ≤ f (j+1) := Nat.le_of_not_gt (fun t => lower ⟨_,t⟩)
      exact Nat.le_antisymm (noninc _) (Nat.le_trans up dn)

def window (f : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => window f i d + f (i+d)

/-- The window at i loses f(i), and gains f(i+d). -/
theorem slide (f : Nat → Nat) (i d : Nat) :
    window f (i+1) d + f i = window f i d + f (i+d) := by
  induction d with
  | zero => simp [window]
  | succ d ih =>
    rw [window,window,show i+1+d = i+(d+1) by omega]
    omega

/-- §1.2. An integer-valued excess becomes periodic once appending
a size-d optimal batch cannot increase it. -/
theorem eventual_period (f : Nat → Nat) (d : Nat) (batch : ∀ n, f (n+d) ≤ f n) :
    ∃ n, ∀ i, n ≤ i → f (i+d) = f i := by
  have step : ∀ i, window f (i+1) d ≤ window f i d := by
    intro i
    have := slide f i d
    have := batch i
    omega
  obtain ⟨n,hn⟩ := stabilize (fun i => window f i d) step
  refine ⟨n,?_⟩
  intro i h
  have eq := slide f i d
  rw [hn i h] at eq
  omega

end Distinctions.Exchange


namespace Distinctions.Exchange

/-! ## Costs and averaging
Nonnegative integer prices also cover finite collections of rational
prices by clearing a common denominator. -/

def mass {X : Type} (xs : List X) (f : X → Nat) : Nat := (xs.map f).sum

theorem mass_nil {X : Type} (f : X → Nat) : mass [] f = 0 := rfl

theorem mass_cons {X : Type} (x : X) (xs : List X) (f : X → Nat) :
    mass (x::xs) f = f x + mass xs f := by simp [mass]

theorem mass_const {X : Type} (xs : List X) (c : Nat) :
    mass xs (fun _ => c) = xs.length*c := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => rw [mass_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem mass_le {X : Type} (xs : List X) (f g : X → Nat)
    (le : ∀ x ∈ xs, f x ≤ g x) : mass xs f ≤ mass xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [mass_cons,mass_cons]
    exact Nat.add_le_add (le x (by simp)) (ih (fun y h => le y (List.mem_cons_of_mem _ h)))

theorem mass_add {X : Type} (xs : List X) (f g : X → Nat) :
    mass xs (fun x => f x + g x) = mass xs f + mass xs g := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => rw [mass_cons,mass_cons,mass_cons,ih]; omega

theorem mass_mul {X : Type} (xs : List X) (c : Nat) (g : X → Nat) :
    mass xs (fun x => c*g x) = c*mass xs g := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => rw [mass_cons,mass_cons,ih,Nat.mul_add]

theorem mass_swap {X Y : Type} (xs : List X) (ys : List Y) (f : X → Y → Nat) :
    mass xs (fun x => mass ys (f x)) = mass ys (fun y => mass xs (fun x => f x y)) := by
  induction xs with
  | nil => simp only [mass_nil,mass_const,Nat.mul_zero]
  | cons x xs ih =>
    simp only [mass_cons]
    rw [ih,mass_add]

/-- For any fixed system of paths, sharing slots between colors never
increases the bill, and independent transport costs at most twice as much. -/
theorem independent_transport {E : Type} (es : List E) (price a b : E → Nat) :
    let joint := mass es (fun e => price e * max (a e) (b e))
    let separate := mass es (fun e => price e * (a e + b e))
    joint ≤ separate ∧ separate ≤ 2*joint := by
  dsimp only
  constructor
  · exact mass_le es _ _ (fun e _ => Nat.mul_le_mul_left _ (by omega))
  · rw [← mass_mul]
    apply mass_le
    intro e _
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)

/-- Merging two groups at a level of the outward tree cannot increase
the charge. This is the local comparison used in §2.2. -/
theorem merge_groups (a b c d : Nat) :
    max (a+c) (b+d) ≤ max a b + max c d := by omega

/-- The common height is recovered from two one-pair prices and one
crossed experiment. With error ε on each reading, the common length
changes by at most 3ε. The two paths in a rooted tree have lengths
s+a and s+b with an initial common segment s. -/
theorem branch_measurement (s a b : Nat) : (s+a)+(s+b)-(s+a+b) = s := by omega

theorem branch_error {s a b t c d ε : Nat}
    (h1 : s+a ≤ t+c+ε ∧ t+c ≤ s+a+ε)
    (h2 : s+b ≤ t+d+ε ∧ t+d ≤ s+b+ε)
    (h3 : s+a+b ≤ t+c+d+ε ∧ t+c+d ≤ s+a+b+ε) :
    s ≤ t+3*ε ∧ t ≤ s+3*ε := by omega

/-- Two trees with all costs positive, same root-to-leaf prices and
different crossed bills. The two leaves are incomparable in both. -/
theorem first_order_insufficient :
    ∃ s a b t c d : Nat, 0 < s ∧ 0 < a ∧ 0 < b ∧ 0 < t ∧ 0 < c ∧ 0 < d ∧
      s+a = t+c ∧ s+b = t+d ∧ s+a+b ≠ t+c+d := by
  exact ⟨1,2,2,2,1,1,by decide⟩

/-- §3.2. Suppose a finite family of partitions preserves each paid
slot in at least the fraction u/v of its trials. Suppose further that
a split slot adds at most its cost in each trial, and that recombining
optimal group experiments provides the other network's upper bound.
Then v·other ≤ (2v−u)·bill, stated without division or subtraction.
Weights may be arbitrary, and the survival events may be correlated. -/
theorem ambiguity {P E : Type} (ps : List P) (es : List E)
    (weight : E → Nat) (keep : P → E → Nat) (u v other : Nat)
    (nonempty : 0 < ps.length)
    (cover : ∀ e ∈ es, u*ps.length ≤ v*mass ps (fun p => keep p e))
    (transferBound : ∀ p ∈ ps,
      other + mass es (fun e => weight e * keep p e) ≤ 2*mass es weight) :
    v*other + u*mass es weight ≤ v*(2*mass es weight) := by
  let contribution (p : P) (e : E) := weight e * keep p e
  have bill : mass ps (fun p => other + mass es (contribution p)) ≤
      mass ps (fun _ => 2*mass es weight) := mass_le _ _ _ transferBound
  rw [mass_add,mass_const,mass_const,mass_swap ps es contribution] at bill
  have save : mass es (fun e => (u*ps.length)*weight e) ≤
      mass es (fun e => v*mass ps (fun p => contribution p e)) := by
    apply mass_le
    intro e he
    unfold contribution
    rw [mass_mul,Nat.mul_comm (u*ps.length),Nat.mul_left_comm v]
    exact Nat.mul_le_mul_left _ (cover e he)
  rw [mass_mul,mass_mul] at save
  have both := Nat.mul_le_mul_left v bill
  rw [Nat.mul_add] at both
  have total := Nat.le_trans (Nat.add_le_add_left save _) both
  apply (Nat.mul_le_mul_left_iff nonempty).mp
  rw [Nat.mul_add,Nat.mul_left_comm ps.length v other,Nat.mul_left_comm ps.length u,
      Nat.mul_left_comm ps.length v (2*mass es weight)]
  rw [Nat.mul_assoc] at total
  exact total

end Distinctions.Exchange


namespace Distinctions.Exchange

/-! ## The chain in §§3–3.1

After replacing free meetings by their zero-cost paths, every remaining
short pair uses exactly one designated paid edge, while a long pair uses
all L edges or the direct route. We formalize the minimization over all
such plans for a fixed matching. Each entry (x,y) gives multiplicities
of the two short orientations at one edge.
-/

abbrev Loads := List (Nat × Nat)

def shorts (xs : Loads) := mass xs (fun xy => xy.1+xy.2)

def chain (xs : Loads) (a b : Nat) := mass xs (fun xy => max (xy.1+a) (xy.2+b))

theorem chain_charge (xs : Loads) (a b : Nat) :
    chain xs 0 0 + xs.length * max a b ≤ chain xs a b + shorts xs * max a b := by
  induction xs with
  | nil => simp [shorts,chain,mass]
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    have one : max x y + max a b ≤ max (x+a) (y+b) + (x+y)*max a b := by
      by_cases z : x+y = 0
      · rw [z,Nat.zero_mul]; omega
      have h := Nat.mul_le_mul_right (max a b) (show 1 ≤ x+y by omega)
      rw [Nat.one_mul] at h
      omega
    unfold chain shorts at *
    simp only [mass_cons,List.length_cons,Nat.add_zero,Nat.succ_mul,Nat.add_mul] at *
    omega

/-- Price with a,b long paths on the chain, and u,v on the direct link. -/
def plan (xs : Loads) (D a b u v : Nat) := chain xs a b + D*max u v

/-- For all reduced routings with at most k pairs, shifting every long
path to the direct link is never more expensive. -/
theorem reroute (xs : Loads) (k a b u v : Nat)
    (long : k ≤ xs.length) (small : shorts xs + a + b + u + v ≤ k) :
    plan xs (xs.length-k+1) 0 0 (a+u) (b+v) ≤ plan xs (xs.length-k+1) a b u v := by
  let D := xs.length-k+1
  by_cases nz : a+b = 0
  · have e : a = 0 := by omega
    have f : b = 0 := by omega
    simp only [e,f,Nat.zero_add,Nat.le_refl]
  have enough : D + shorts xs ≤ xs.length := by unfold D; omega
  have h := Nat.mul_le_mul_right (max a b) enough
  rw [Nat.add_mul] at h
  have t := chain_charge xs a b
  have merge := Nat.mul_le_mul_left D (merge_groups a b u v)
  rw [Nat.mul_add] at merge
  change chain xs 0 0 + D * max (a+u) (b+v) ≤ chain xs a b + D * max u v
  omega

/-- Exact optimality over all possible splits of long pairs between
the two routes. When the entrance is absent, only a=b=0 is available. -/
def BestPlan (xs : Loads) (D A B w : Nat) : Prop :=
  (∃ a b u v, a+u=A ∧ b+v=B ∧ plan xs D a b u v = w) ∧
  ∀ a b u v, a+u=A → b+v=B → w ≤ plan xs D a b u v

theorem small_workloads (xs : Loads) (k A B : Nat)
    (long : k ≤ xs.length) (small : shorts xs + A+B ≤ k) :
    BestPlan xs (xs.length-k+1) A B (plan xs (xs.length-k+1) 0 0 A B) := by
  refine ⟨⟨0,0,A,B,by omega,by omega,rfl⟩,?_⟩
  intro a b u v ha hb
  subst A B
  exact reroute xs k a b u v long (by omega)

/-- The separating experiment puts one short B path on every link
and a single long A path through the chain or the direct connection. -/
def diagonal (L : Nat) : Loads := List.replicate L (0,1)

theorem diagonal_bill (L a b : Nat) :
    chain (diagonal L) a b = L * max a (1+b) := by
  induction L with
  | zero => simp [chain,diagonal,mass]
  | succ L ih =>
    unfold chain diagonal at *
    rw [List.replicate_succ,mass_cons,ih,Nat.succ_mul]
    simp [Nat.add_comm]

/-- Exact pair of bills on the forced diagonal plan, for every order.
In particular L=k gives bills k and k+1. -/
theorem separating_workload (k L : Nat) (long : k ≤ L) :
    BestPlan (diagonal L) (L-k+1) 1 0 L ∧
    plan (diagonal L) (L-k+1) 0 0 1 0 = 2*L-k+1 ∧
    L < 2*L-k+1 := by
  refine ⟨⟨⟨1,0,0,0,rfl,rfl,?_⟩,?_⟩,?_,by omega⟩
  · simp [plan,diagonal_bill]
  · intro a b u v ha hb
    unfold plan
    rw [diagonal_bill]
    have h := Nat.mul_le_mul_left L (show 1 ≤ max a (1+b) by omega)
    rw [Nat.mul_one] at h
    omega
  · simp [plan,diagonal_bill]
    omega

end Distinctions.Exchange


namespace Distinctions.Exchange

private theorem same_sum {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [List.sum_cons,ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j

/-- In either triangular incidence relation, every complete matching
is forced to be diagonal. Each side lists the same multiset of indices.
The lemma also applies to repeated indices. -/
theorem triangular_forces_diagonal (pairs : List (Nat × Nat))
    (balance : (pairs.map Prod.fst).Perm (pairs.map Prod.snd))
    (triangular : ∀ p ∈ pairs, p.1 ≤ p.2) : ∀ p ∈ pairs, p.1 = p.2 := by
  have h := same_sum balance
  clear balance
  induction pairs with
  | nil => simp
  | cons p pairs ih =>
    have tail : ∀ q ∈ pairs, q.1 ≤ q.2 :=
      fun q hq => triangular q (List.mem_cons_of_mem _ hq)
    have t := mass_le pairs Prod.fst Prod.snd tail
    unfold mass at t
    have x := triangular p (by simp)
    simp only [List.map_cons,List.sum_cons] at h
    intro q hq
    rcases List.mem_cons.mp hq with e|m
    · subst q; omega
    · exact ih tail (by omega) q m

theorem pairs2_even (m : Nat) : 2*(pairs2 m/2) = pairs2 m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pairs_add]
    have : pairs2 1 = 0 := rfl
    omega

/-- Exact doubled bill. Equivalently, the restricted-copy bill divided
by the full-grid bill equals 2 minus the within-copy pair fraction when
there are at least two indices. -/
theorem sharp_ratio (a k r m : Nat) (rem : r ≤ k) (total : m = a*k+r) :
    2*gridBill m (filled k r a) + (a*pairs2 k + pairs2 r) = 2*pairs2 m := by
  have hw := (shares_attain k a r rem).2.2
  have h := shares_upper m 1 0 (filled k r a) (Nat.zero_le _) (by
    rw [(shares_attain k a r rem).1]
    omega) (by
      intro x hx
      have le : ∀ xs : List Nat, ∀ y ∈ xs, y ≤ xs.sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons y ys ih =>
          intro z hz
          rw [List.sum_cons]
          rcases List.mem_cons.mp hz with e|t
          · omega
          · have := ih z t; omega
      have l := le _ x hx
      rw [(shares_attain k a r rem).1] at l
      omega)
  rw [Nat.one_mul,show pairs2 0 = 0 by rfl] at h
  have h1 := congrArg (fun z => a*z) (pairs2_even k)
  rw [Nat.mul_left_comm] at h1
  have h2 := pairs2_even r
  unfold gridBill
  omega

end Distinctions.Exchange

