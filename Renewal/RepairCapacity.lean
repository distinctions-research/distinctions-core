module

public import Std

@[expose] public section

/-!
# Exact entropy-current relation at trace, on a finite interaction graph

A list of positions and a list of symbols enumerate every bank word.
The alphabet contains exactly one zero and q−1 nonzero entries. The
entropy interpretation takes each alphabet entry to be distinct. Contacts
on opposite banks have an arbitrary exclusion relation. One-sided bans
are allowed, e.g. a plus boundary excludes selected right excitations.

For the uniform distribution on successful pairs, let N count those pairs,
X and Y be the summed nonzero counts over all pairs for the two banks, and
P, Q the products of marginal counts to their own powers. Thus for example
P = ∏_u count(u)^count(u). Zero counts contribute 1.

The entropy-current theorem proves the exact natural-number equation

    q^(q X) P^(q−1) = q^(q Y) Q^(q−1).

Taking base-two logarithms and dividing by N gives
(q−1) (H(U) − H(Y)) = q log₂(q) E[J], J = #U − #Y.
The proof checks the products directly without formal real logarithms.
It covers the uniform law, not the general finite-temperature formula.
-/
namespace RepairCapacity

variable {I A B : Type}

def total (xs : List A) (f : A → Nat) := (xs.map f).sum

def product (xs : List A) (f : A → Nat) := xs.foldr (fun x n => f x * n) 1

private theorem cons_total (x : A) (xs : List A) (f : A → Nat) :
    total (x::xs) f = f x + total xs f := by simp [total]

private theorem append_total (xs ys : List A) (f : A → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [List.cons_append,cons_total,ih,cons_total,Nat.add_assoc]

private theorem cross_total (xs : List A) (g : A → List B) (f : B → Nat) :
    total (xs.flatMap g) f = total xs (fun x => total (g x) f) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [List.flatMap_cons,append_total,ih,cons_total]

private theorem map_total (xs : List A) (g : A → B) (f : B → Nat) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by
  simp [total,List.map_map,Function.comp_def]

private theorem add_total (xs : List A) (f g : A → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [cons_total,ih,cons_total,cons_total]; omega

private theorem times_total (xs : List A) (n : Nat) (f : A → Nat) :
    total xs (fun x => n * f x) = n * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [cons_total,ih,cons_total,Nat.mul_add]

private theorem total_times (xs : List A) (n : Nat) (f : A → Nat) :
    total xs (fun x => f x * n) = total xs f * n := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [cons_total,ih,cons_total,Nat.add_mul]

private theorem total_const (xs : List A) (n : Nat) :
    total xs (fun _ => n) = xs.length * n := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [cons_total,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

abbrev Word (I A : Type) := List (I × A)

def words (pool : List A) : List I → List (Word I A)
  | [] => [[]]
  | i :: is => pool.flatMap fun a => (words pool is).map fun w => (i,a)::w

variable [DecidableEq A] (zero : A)

def one (a : A) : Nat := if a = zero then 0 else 1

def fires (w : Word I A) := total w (fun e => one zero e.2)

def legal (f : I → Bool) (w : Word I A) :=
  w.all fun e => f e.1 || e.2 == zero

def unitMass (f : I → Bool) (w : Word I A) : Nat := if legal zero f w then 1 else 0

def freedom (f : I → Bool) (is : List I) := (is.filter f).length

def mass (pool : List A) (f : I → Bool) (is : List I) :=
  total (words pool is) (unitMass zero f)

def work (pool : List A) (f : I → Bool) (is : List I) :=
  total (words pool is) fun w => unitMass zero f w * fires zero w

def allowed (e : Bool) (a : A) : Nat := if e || a == zero then 1 else 0

theorem mass_step (pool : List A) (f : I → Bool) (i : I) (is : List I) :
    mass zero pool f (i::is) =
    total pool (allowed zero (f i)) * mass zero pool f is := by
  unfold mass
  rw [words,cross_total]
  simp only [map_total]
  have fact (a : A) (w : Word I A) :
      unitMass zero f ((i,a)::w) = allowed zero (f i) a * unitMass zero f w := by
    have e : legal zero f ((i,a)::w) = ((f i || a == zero) && legal zero f w) := rfl
    simp only [unitMass,allowed,e]
    cases (f i || a == zero) <;> cases legal zero f w <;> decide
  simp only [fact,times_total,total_times]

theorem work_step (pool : List A) (f : I → Bool) (i : I) (is : List I) :
    work zero pool f (i::is) =
      total pool (fun a => allowed zero (f i) a * one zero a) * mass zero pool f is +
      total pool (allowed zero (f i)) * work zero pool f is := by
  unfold work
  rw [words,cross_total]
  simp only [map_total]
  have fact (a : A) (w : Word I A) :
      unitMass zero f ((i,a)::w) * fires zero ((i,a)::w) =
      allowed zero (f i) a * one zero a * unitMass zero f w +
      allowed zero (f i) a * (unitMass zero f w * fires zero w) := by
    have e : unitMass zero f ((i,a)::w) = allowed zero (f i) a * unitMass zero f w := by
      have e : legal zero f ((i,a)::w) = ((f i || a == zero) && legal zero f w) := rfl
      simp only [unitMass,allowed,e]
      cases (f i || a == zero) <;> cases legal zero f w <;> decide
    rw [e,show fires zero ((i,a)::w) = one zero a + fires zero w from cons_total _ _ _,
      Nat.mul_add,Nat.mul_right_comm _ _ (one zero a),Nat.mul_assoc _ _ (fires zero w)]
  simp only [fact,add_total,times_total,total_times,mass]


theorem alphabet (tail : List A) (nz : ∀ a ∈ tail, a ≠ zero) (e : Bool) :
    total (zero::tail) (allowed zero e) = (if e then tail.length+1 else 1) ∧
    total (zero::tail) (fun a => allowed zero e a * one zero a) =
      (if e then tail.length else 0) := by
  have aux : total tail (allowed zero e) = (if e then tail.length else 0) ∧
      total tail (fun a => allowed zero e a * one zero a) =
      (if e then tail.length else 0) := by
    induction tail with
    | nil => simp [total]
    | cons a xs ih =>
      obtain ⟨x,y⟩ := ih (fun b h => nz b (List.mem_cons_of_mem _ h))
      rw [cons_total,cons_total,x,y]
      have h := nz a List.mem_cons_self
      cases e <;> simp [allowed,one,h,Nat.add_comm]
  rw [cons_total,cons_total,aux.1,aux.2]
  cases e <;> simp [allowed,one,Nat.add_comm]

theorem conditional_count (tail : List A) (nz : ∀ a ∈ tail, a ≠ zero)
    (f : I → Bool) (is : List I) :
    mass zero (zero::tail) f is = (tail.length+1)^freedom f is ∧
    (tail.length+1) * work zero (zero::tail) f is =
      tail.length * (freedom f is * mass zero (zero::tail) f is) := by
  induction is with
  | nil => simp [work,mass,words,total,unitMass,legal,fires,freedom]
  | cons i xs ih =>
    obtain ⟨a,b⟩ := alphabet zero tail nz (f i)
    rw [work_step,mass_step,a,b]
    have fe : freedom f (i::xs) = if f i then freedom f xs + 1 else freedom f xs := by
      simp [freedom,List.filter_cons]
      split <;> simp
    rw [fe]
    cases f i with
    | false => simpa using ih
    | true =>
      simp only [ite_true]
      constructor
      · rw [ih.1,Nat.pow_succ,Nat.mul_comm]
      · rw [Nat.mul_add,ih.2,Nat.add_mul (freedom f xs),Nat.one_mul,Nat.mul_add tail.length,
          Nat.add_comm]
        congr 1 <;> ac_rfl

def marginal (xs : List A) (w : A → B → Nat) (y : B) := total xs (fun x => w x y)

def moment (xs : List (Word I A)) (w : Word I A → B → Nat) (y : B) :=
  total xs (fun x => w x y * fires zero x)

def multiplicity (xs : List A) (ys : List B) (w : A → B → Nat) :=
  product ys (fun y => marginal xs w y ^ marginal xs w y)

def conditional (w : Word I A → B → Nat) :=
  ∀ y, (∀ x, w x y = 0) ∨ ∃ f : I → Bool, ∀ x, w x y = unitMass zero f x

theorem row_power (tail : List A) (nz : ∀ a ∈ tail, a ≠ zero) (is : List I)
    (w : Word I A → B → Nat) (hw : conditional zero w) (y : B) :
    let xs := words (zero::tail) is
    (marginal xs w y ^ marginal xs w y)^tail.length =
      (tail.length+1) ^ ((tail.length+1) * moment zero xs w y) := by
  dsimp only [marginal,moment]
  rcases hw y with h|⟨f,h⟩
  · simp [h,total_const]
  · simp only [h]
    change (mass zero (zero::tail) f is ^ mass zero (zero::tail) f is)^tail.length =
      (tail.length+1) ^ ((tail.length+1)*work zero (zero::tail) f is)
    obtain ⟨a,b⟩ := conditional_count zero tail nz f is
    rw [b,a,← Nat.pow_mul,← Nat.pow_mul]
    congr 1
    ac_rfl

theorem bank_power (tail : List A) (nz : ∀ a ∈ tail, a ≠ zero) (is : List I)
    (ys : List B) (w : Word I A → B → Nat) (hw : conditional zero w) :
    let xs := words (zero::tail) is
    multiplicity xs ys w ^ tail.length =
      (tail.length+1) ^ ((tail.length+1) * total ys (moment zero xs w)) := by
  dsimp only
  induction ys with
  | nil => simp [multiplicity,product,total]
  | cons y ys ih =>
    let xs := words (zero::tail) is
    change (marginal xs w y ^ marginal xs w y * multiplicity xs ys w) ^ tail.length = _
    rw [Nat.mul_pow, row_power zero tail nz is w hw y,ih,cons_total,Nat.mul_add,Nat.pow_add]

/-- A row is empty when the other bank violates a local ban. Otherwise a
position may be excited precisely when its own unary condition permits
it and all conflicting positions in the opposite bank are idle. -/
def eligible (ban : I → Bool) (edge : I → I → Bool) (w : Word I A) (i : I) : Bool :=
  !ban i && w.all (fun e => !edge i e.1 || e.2 == zero)

def weight (b c : I → Bool) (edge : I → I → Bool) (u y : Word I A) : Nat :=
  if legal zero (fun i => !(c i)) y then
    unitMass zero (eligible zero b edge y) u
  else 0

theorem rows_eligible (b c : I → Bool) (edge : I → I → Bool) :
    conditional zero (weight zero b c edge) := by
  intro y
  by_cases h : legal zero (fun i => !(c i)) y
  · exact .inr ⟨eligible zero b edge y, fun x => ite_eq_left h⟩
  · exact .inl fun x => ite_eq_right h

theorem admissible (b : I → Bool) (edge : I → I → Bool) (u y : Word I A) :
    legal zero (eligible zero b edge y) u = true ↔
    legal zero (fun i => !(b i)) u = true ∧
    ∀ p ∈ u, ∀ r ∈ y, edge p.1 r.1 = true → p.2 = zero ∨ r.2 = zero := by
  simp only [legal,eligible,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',beq_iff_eq]
  constructor
  · intro h
    constructor
    · exact fun p hp => (h p hp).imp_left And.left
    · intro p hp r hr e
      rcases h p hp with ⟨_,k⟩|z
      · exact .inr ((k r hr).resolve_left (by simp [e]))
      · exact .inl z
  · rintro ⟨h,k⟩ p hp
    by_cases z : p.2 = zero
    · exact .inr z
    refine .inl ⟨(h p hp).resolve_right z,fun r hr => ?_⟩
    cases e : edge p.1 r.1 with
    | false => exact .inl rfl
    | true => exact .inr ((k p hp r hr e).resolve_left z)

theorem turn (b c : I → Bool) (edge : I → I → Bool) (u y : Word I A) :
    weight zero b c edge u y = weight zero c b (fun i j => edge j i) y u := by
  have eq : (∀ p ∈ u, ∀ r ∈ y, edge p.1 r.1 = true → p.2 = zero ∨ r.2 = zero) ↔
      (∀ r ∈ y, ∀ p ∈ u, edge p.1 r.1 = true → r.2 = zero ∨ p.2 = zero) :=
    ⟨fun h r hr p hp e => (h p hp r hr e).symm, fun h p hp r hr e => (h r hr p hp e).symm⟩
  simp only [weight,unitMass,admissible,eq]
  by_cases hu : legal zero (fun i => !(b i)) u = true <;>
    by_cases hy : legal zero (fun i => !(c i)) y = true <;>
      simp only [hu,hy,ite_true,ite_false,true_and,false_and,Bool.false_eq_true]

/-- The uniform entropy-current law, in exponentiated form. Unary bans
and exclusions need not be translation invariant, or symmetric if the
banks are interchanged. -/
theorem entropy_current (tail : List A) (nz : ∀ a ∈ tail, a ≠ zero) (is : List I)
    (b c : I → Bool) (edge : I → I → Bool) :
    let ws := words (zero::tail) is
    let w := weight zero b c edge
    let t := fun x y => w y x
    let X := total ws (moment zero ws w)
    let Y := total ws (moment zero ws t)
    let P := multiplicity ws ws t
    let Q := multiplicity ws ws w
    let q := tail.length+1
    q^(q*X) * P^tail.length = q^(q*Y) * Q^tail.length := by
  let ws := words (zero::tail) is
  let w := weight zero b c edge
  let t := fun x y => w y x
  have ht : conditional zero t := by
    have rw_t : t = weight zero c b (fun i j => edge j i) :=
      funext fun x => funext fun y => turn zero b c edge y x
    rw [rw_t]
    exact rows_eligible _ _ _ _
  dsimp only
  rw [bank_power zero tail nz is ws t ht,bank_power zero tail nz is ws w (rows_eligible _ _ _ _)]
  exact Nat.mul_comm _ _

private theorem compare_powers {a d n : Nat} (hn : n ≠ 0) :
    a^n < d^n ↔ a < d := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge (fun u => Nat.not_lt_of_ge (Nat.pow_le_pow_left u n) h)
  · intro h
    exact Nat.pow_lt_pow_left h hn

/-- The entire incoming bank has smaller entropy than the outgoing
bank precisely for strictly positive mean current. The larger product
of multiplicities corresponds to the lower Shannon entropy. -/
theorem strict_gain (tail : List A) (nz : ∀ a ∈ tail, a ≠ zero)
    (many : tail.length ≠ 0) (is : List I) (b c : I → Bool) (edge : I → I → Bool) :
    let ws := words (zero::tail) is
    let w := weight zero b c edge
    let t := fun x y => w y x
    multiplicity ws ws t < multiplicity ws ws w ↔
      total ws (moment zero ws t) < total ws (moment zero ws w) := by
  let ws := words (zero::tail) is
  let w := weight zero b c edge
  let t := fun x y => w y x
  have ht : conditional zero t := by
    have rw_t : t = weight zero c b (fun i j => edge j i) :=
      funext fun x => funext fun y => turn zero b c edge y x
    rw [rw_t]
    exact rows_eligible _ _ _ _
  dsimp only
  rw [← compare_powers many,bank_power zero tail nz is ws t ht,
    bank_power zero tail nz is ws w (rows_eligible _ _ _ _),
    Nat.pow_lt_pow_iff_right (by omega : 1 < tail.length+1),
    Nat.mul_lt_mul_left (by omega : 0 < tail.length+1)]

/-- Equal bans, symmetric exclusions, and no sign selection imply
zero total current and identical marginal histograms at either cut. -/
theorem neutral (pool : List A) (is : List I) (ban : I → Bool)
    (edge : I → I → Bool) (symm : ∀ i j, edge i j = edge j i) :
    let ws := words pool is
    let w := weight zero ban ban edge
    let t := fun x y => w y x
    marginal ws w = marginal ws t ∧
      total ws (moment zero ws w) = total ws (moment zero ws t) := by
  have sym : (fun i j => edge j i) = edge := funext fun i => funext fun j => symm j i
  have eq : (fun x y => weight zero ban ban edge y x) = weight zero ban ban edge := by
    funext x y
    rw [turn zero ban ban edge y x,sym]
  dsimp only
  rw [eq]
  exact ⟨rfl,rfl⟩

end RepairCapacity
