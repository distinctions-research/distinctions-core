module

public import GrowingPath

@[expose] public section

/-!
# The record needed at simultaneous cuts

Recursion LIX pp. 7–10, 16. Finite exact records before a future query.
Even a question with just one positive suffix bit separates any two
different assignments. We count the assignments without quotienting
labels. The many-cut result combines the two branch budgets with
an external record, using integer local support sizes. Passing from
quantum supports to those dimension inequalities is a separate step.
-/
namespace CutBudget

variable {α : Type} [DecidableEq α]

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

/-- Successive choices of a remaining suffix for the current prefix. -/
def orders : Nat → List α → List (List α)
  | 0, _ => [[]]
  | n+1, xs => xs.flatMap fun a => (orders n (xs.erase a)).map (a :: ·)

theorem order_iff (n : Nat) (xs ys : List α) (len : xs.length = n) :
    ys ∈ orders n xs ↔ xs.Perm ys := by
  induction n generalizing xs ys with
  | zero =>
    have hh : xs = [] := List.eq_nil_of_length_eq_zero len
    rw [hh]
    simp [orders]
  | succ n ih =>
    rw [orders,List.mem_flatMap]
    constructor
    · rintro ⟨a,u,v⟩
      obtain ⟨l,w,rfl⟩ := List.mem_map.mp v
      have er : (xs.erase a).length = n := by rw [List.length_erase_of_mem u,len]; rfl
      exact (List.perm_cons_erase u).trans (.cons a ((ih _ _ er).mp w))
    · intro h
      cases ys with
      | nil => have := h.length_eq; simp [len] at this
      | cons a ys =>
        have u := h.mem_iff.mpr (List.mem_cons_self (a := a) (l := ys))
        have er : (xs.erase a).length = n := by rw [List.length_erase_of_mem u,len]; rfl
        refine ⟨a,u,List.mem_map.mpr ⟨ys,(ih _ _ er).mpr ?_,rfl⟩⟩
        exact ((List.perm_cons_erase u).symm.trans h).cons_inv

theorem distinct_orders (n : Nat) (xs : List α) (nd : xs.Nodup) :
    (orders n xs).Nodup := by
  induction n generalizing xs with
  | zero => simp [orders]
  | succ n ih =>
    rw [orders]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      exact List.Pairwise.map _ (fun i j h e => h (List.cons.inj e).2)
        (ih _ (nd.erase a))
    · apply nd.imp
      intro a b h i hi j hj eq
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hj
      exact h (List.cons.inj eq).1

theorem repeated_sum (n m : Nat) : (List.replicate n m).sum = n*m := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]

theorem order_count (n : Nat) (xs : List α) (len : xs.length = n) :
    (orders n xs).length = factorial n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [orders,List.length_flatMap,factorial]
    have eq : (xs.map fun a => ((orders n (xs.erase a)).map (a :: ·)).length) =
        xs.map (fun _ => factorial n) := by
      apply List.map_congr_left
      intro a h
      rw [List.length_map]
      exact ih _ (by rw [List.length_erase_of_mem h,len]; rfl)
    rw [eq,List.map_const',repeated_sum,len]

/-- If the same record can answer every one-hot question for two
assignments of equal length, the assignments must coincide. -/
theorem separate (a b : List α) (len : a.length = b.length)
    (h : ∀ (i : Nat) u v, a[i]? = some u → b[i]? = some v →
      ∀ z : α, decide (u = z) = decide (v = z)) : a = b := by
  induction a generalizing b with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have eq := h 0 x y rfl rfl x
      have head : y = x := by simpa using eq.symm
      have tail : xs = ys := by
        apply ih _ (by simpa using len)
        intro i u v r s
        apply h (i+1) u v
        · exact r
        · exact s
      rw [head,tail]

theorem injective_on {β γ : Type} (f : β → γ) (xs : List β) (nd : xs.Nodup)
    (one : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨npos,tail⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih tail ?_⟩
    · intro bad
      obtain ⟨a,h,e⟩ := List.mem_map.mp bad
      have := one a (by simp [h]) x (by simp) e
      exact npos (this ▸ h)
    · intro a h b g
      exact one a (by simp [h]) b (by simp [g])

/-- Exact capacity for arbitrary record alphabets. The query may choose
the prefix and the binary report function after encoding. -/
theorem one_hot_lower {R : Type} [DecidableEq R] (labels : List α) (nd : labels.Nodup)
    (states : List R) (encode : List α → R) (decode : R → Nat → (α → Bool) → Bool)
    (lands : ∀ a, labels.Perm a → encode a ∈ states)
    (exactRead : ∀ a, labels.Perm a → ∀ (i : Nat) u, a[i]? = some u →
      ∀ z : α, decode (encode a) i (fun j => decide (j = z)) = decide (u = z)) :
    factorial labels.length ≤ states.length := by
  let perms := orders labels.length labels
  have distinct : (perms.map encode).Nodup := by
    apply injective_on _ _ (distinct_orders _ _ nd)
    · intro a ha b hb eq
      have u := (order_iff _ _ _ rfl).mp ha
      have v := (order_iff _ _ _ rfl).mp hb
      apply separate a b (u.length_eq.symm.trans v.length_eq)
      intro i x y hx hy z
      exact (exactRead a u _ _ hx z).symm.trans (by rw [eq,exactRead b v _ _ hy z])
  have cap := GrowingPath.count_subset _ states distinct (by
    intro t ht
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp ht
    exact lands a ((order_iff _ _ _ rfl).mp h))
  rwa [List.length_map,order_count _ _ rfl] at cap

theorem factorial_lower {R : Type} [DecidableEq R] (labels : List α) (nd : labels.Nodup)
    (states : List R) (encode : List α → R) (decode : R → Nat → (α → Bool) → Bool)
    (lands : ∀ a, labels.Perm a → encode a ∈ states)
    (exactRead : ∀ a, labels.Perm a → ∀ (i : Nat) u, a[i]? = some u →
      ∀ y : α → Bool, decode (encode a) i y = y u) :
    factorial labels.length ≤ states.length := by
  apply one_hot_lower labels nd states encode decode lands
  intro a hp i u hi z
  exact exactRead a hp i u hi (fun j => decide (j = z))

theorem factorial_attainable (labels : List α) :
    ∃ states : List (List α), states.length = factorial labels.length ∧
      ∀ a, labels.Perm a → a ∈ states ∧
        ∀ (i : Nat) u, a[i]? = some u → ∀ y : α → Bool,
          ((a[i]?).map y).getD false = y u := by
  refine ⟨orders _ labels,order_count _ _ rfl,?_⟩
  intro a ha
  refine ⟨(order_iff _ _ _ rfl).mpr ha,?_⟩
  intro i u hi y
  rw [hi]
  rfl


/-- Local minima for the two common branches. Their sum is bounded by
the dimension left over after reserving each piece's private word. -/
structure Piece where
  z : Nat
  o : Nat
  cap : Nat
  fits : z + o ≤ cap

/-- For each private word, record the two support dimensions at
y = 0,1. If these distinguishable sectors fit together into K·D
dimensions, the two separate minima sum to at most D. The minima
need not occur at the same private word. -/
theorem minima_fit (sizes : List (Nat × Nat)) (z o D : Nat)
    (nonempty : 0 < sizes.length)
    (lower : ∀ p ∈ sizes, z ≤ p.1 ∧ o ≤ p.2)
    (fits : (sizes.map (fun p => p.1+p.2)).sum ≤ sizes.length*D) : z+o ≤ D := by
  have bound : sizes.length*(z+o) ≤ (sizes.map (fun p => p.1+p.2)).sum := by
    clear fits nonempty
    induction sizes with
    | nil => simp
    | cons p ps ih =>
      have q := lower p (by simp)
      have s := ih (fun i hi => lower i (List.mem_cons_of_mem _ hi))
      rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
      omega
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans bound fits) nonempty

def volume (f : Piece → Nat) : List Piece → Nat
  | [] => 1
  | p::ps => f p * volume f ps

private theorem ordered (a b : Nat) (h : a ≤ b) :
    (2*a)*(2*b) ≤ (a+b)*(a+b) := by
  have e₁ := Nat.mul_le_mul_left a h
  have e₀ := Nat.mul_le_mul_right b h
  have e₂ := Nat.mul_le_mul_right (b-a) h
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm b a] at e₂
  have e₃ : (2*a)*(2*b) = 4*(a*b) := by
    change _ = (2*2)*(a*b)
    ac_rfl
  rw [e₃,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm b a]
  omega

theorem local_budget (p : Piece) : (2*p.z)*(2*p.o) ≤ p.cap*p.cap := by
  apply Nat.le_trans _ (Nat.mul_le_mul p.fits p.fits)
  rcases Nat.le_total p.z p.o with h | h
  · exact ordered _ _ h
  · rw [Nat.mul_comm (2*p.z),Nat.add_comm p.z]
    exact ordered _ _ h

theorem product_budget (ps : List Piece) :
    (2^ps.length * volume Piece.z ps)*(2^ps.length * volume Piece.o ps) ≤
    volume Piece.cap ps * volume Piece.cap ps := by
  induction ps with
  | nil => simp [volume]
  | cons p ps ih =>
    simp only [List.length_cons,Nat.pow_succ,volume]
    calc
      _ = ((2*p.z)*(2*p.o)) *
        ((2^ps.length * volume Piece.z ps)*(2^ps.length * volume Piece.o ps)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul (local_budget p) ih
      _ = _ := by ac_rfl

/-- P possible assemblies must fit for *each* common bit, with E
outside record states available. No independence of records is assumed. -/
theorem many_cut (ps : List Piece) (P E : Nat)
    (hz : P ≤ E * volume Piece.z ps) (ho : P ≤ E * volume Piece.o ps) :
    2^ps.length * P ≤ E * volume Piece.cap ps := by
  have sq : (2^ps.length * P)*(2^ps.length * P) ≤
      (E * volume Piece.cap ps)*(E * volume Piece.cap ps) := by
    calc
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left (2^ps.length) hz)
        (Nat.mul_le_mul_left (2^ps.length) ho)
      _ = (E*E)*((2^ps.length * volume Piece.z ps)*
        (2^ps.length * volume Piece.o ps)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (product_budget ps)
      _ = _ := by ac_rfl
  apply Nat.le_of_not_lt
  intro h
  exact Nat.not_lt.mpr sq (Nat.mul_lt_mul_of_lt_of_lt h h)

/-- Charge only for additional states. The m prefixes already supply a
two-state slot apiece. Each of the k detached blocks still costs a bit. -/
theorem additional (ps : List Piece) (m k P E extra : Nat) (len : ps.length = m+k)
    (hz : P ≤ E * volume Piece.z ps) (ho : P ≤ E * volume Piece.o ps)
    (cap : volume Piece.cap ps ≤ 2^m * extra) : 2^k * P ≤ E * extra := by
  have h := Nat.le_trans (many_cut ps P E hz ho) (Nat.mul_le_mul_left _ cap)
  rw [len,Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm E] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))

/-- One slot per piece is enough in the dimension model. Use one
external index per assembly. -/
def slot : Piece := ⟨1,1,2,by decide⟩

theorem equality_case (n P : Nat) :
    let ps := List.replicate n slot
    P = P * volume Piece.z ps ∧ P = P * volume Piece.o ps ∧
    2^ps.length * P = P * volume Piece.cap ps := by
  have h : ∀ f : Piece → Nat, volume f (List.replicate n slot) = (f slot)^n := by
    intro f
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,volume,ih,Nat.pow_succ,Nat.mul_comm]
  simp only [h,List.length_replicate]
  simp [slot,Nat.mul_comm]

end CutBudget
