module

public import Std

@[expose] public section

/-!
# The last witness bit

Single-site flips act by permuting both indices of a density matrix.
Store its real and imaginary components as integers in common units.
A squared-norm certificate gives a finite route to the exact rigidity
conclusion. No diagonal or product-state restriction enters that route.

The Bell decoder section works with the real components of channel
entries evaluated on witness preparations in common probability units.
-/

namespace WitnessBit

/-- A block of two successive black junctions in cyclic order.
The white coordinates are the two receivers within this block. -/
structure Block where
  black : Bool
  nextBlack : Bool
  white : Bool
  nextWhite : Bool

def two (b w v : Bool) := (b ^^ w) ^^ (b ^^ v)

theorem two_hits (b w v : Bool) : two b w v = (w ^^ v) := by
  cases b <;> cases w <;> cases v <;> rfl

def firstWhite (z : Bool) : List Block → Bool
  | [] => z
  | a::_ => a.white

def evenParity : List Block → Bool
  | [] => false
  | a::xs => two a.black a.white a.nextWhite ^^ evenParity xs

def oddParity (z : Bool) : List Block → Bool
  | [] => false
  | a::xs => two a.nextBlack a.nextWhite (firstWhite z xs) ^^ oddParity z xs

theorem path (z : Bool) (xs : List Block) :
    oddParity z xs = (evenParity xs ^^ firstWhite z xs ^^ z) := by
  induction xs with
  | nil => cases z <;> rfl
  | cons a xs ih =>
    rw [oddParity,evenParity,two_hits,two_hits,ih,firstWhite]
    cases a.white <;> cases a.nextWhite <;> cases firstWhite z xs <;>
      cases evenParity xs <;> cases z <;> rfl

theorem conserved (a : Block) (xs : List Block) (j w : Bool) :
    ((j ^^ evenParity (a::xs)) ^^ (w ^^ oddParity a.white (a::xs))) = (j ^^ w) := by
  rw [path,firstWhite]
  cases evenParity (a::xs) <;> cases a.white <;> cases j <;> cases w <;> rfl

section Orthogonal
variable {I : Type}
def total (xs : List I) (f : I → Int) : Int := (xs.map f).sum
def dot (xs : List I) (a b : I → Int) := total xs (fun i => a i * b i)
def norm (xs : List I) (a : I → Int) := dot xs a a

theorem head_dot (x : I) (xs : List I) (a b : I → Int) :
    dot (x::xs) a b = a x*b x + dot xs a b := by simp [dot,total]

theorem sum_reorder {xs ys : List I} (e : xs.Perm ys) (f : I → Int) :
    total xs f=total ys f := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp [total] at *; omega
  | swap a b xs => simp [total]; omega
  | trans _ _ h k => exact h.trans k

theorem reorder [DecidableEq I] (xs : List I) (listed : ∀ x, xs.count x = 1)
    (t : I → I) (back : ∀ i, t (t i)=i) : (xs.map t).Perm xs := by
  apply List.perm_iff_count.mpr
  intro i
  rw [listed i,← listed (t i)]
  rw [List.count_eq_countP,List.count_eq_countP,List.countP_map]
  apply List.countP_congr
  intro j _
  simp only [Function.comp_apply,beq_iff_eq]
  exact ⟨fun h => by rw [← h,back],fun h => by rw [h,back]⟩

theorem dot_reindex (xs : List I) (t : I → I) (perm : (xs.map t).Perm xs)
    (a b : I → Int) : dot xs (a ∘ t) (b ∘ t) = dot xs a b := by
  have h := sum_reorder perm (fun i => a i*b i)
  simpa [dot,total,Function.comp_def] using h

theorem sq_nonneg (a : Int) : 0≤a*a := by
  by_cases h : 0≤a
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem norm_nonneg (xs : List I) (a : I → Int) : 0≤norm xs a := by
  unfold norm
  induction xs with
  | nil => exact Int.le_refl _
  | cons i xs ih => rw [head_dot];exact Int.add_nonneg (sq_nonneg _) ih

theorem norm_detect (xs : List I) (a : I → Int) (h : norm xs a ≤ 0) (i : I)
    (hi : i ∈ xs) : a i=0 := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    rw [norm,head_dot] at h
    have u := sq_nonneg (a j)
    have b : 0≤dot xs a a := norm_nonneg _ _
    rcases List.mem_cons.mp hi with e|e
    · rw [e]
      have p : a j*a j = 0 := by omega
      exact or_self_iff.mp (Int.mul_eq_zero.mp p)
    · apply ih _ e; unfold norm; omega


theorem square (a b u : Int) :
    (a+b-2*u)*(a+b-2*u) =
      a*a+b*b+2*(a*b)-4*(a*u)-4*(b*u)+4*(u*u) := by
  rw [show 2*u=u+u by omega]
  simp only [Int.sub_mul,Int.add_mul,Int.mul_sub,Int.mul_add,Int.mul_comm]
  omega

theorem defect_expand (xs : List I) (a b u : I → Int) :
    norm xs (fun i => a i+b i-2*u i) =
      norm xs a + norm xs b + 2*dot xs a b
      - 4*dot xs a u - 4*dot xs b u + 4*norm xs u := by
  unfold norm
  induction xs with
  | nil => simp [dot,total]
  | cons i xs ih =>
    simp only [head_dot,square]
    omega

/-- The tracial center u is invariant, and the density a has the
same trace as u. The overlap and excess purity determine the exact
squared error of the complementary-state condition. -/
theorem defect_identity (xs : List I) (a u : I → Int) (t : I → I)
    (perm : (xs.map t).Perm xs) (fixed : u ∘ t = u)
    (trace : dot xs a u = norm xs u) :
    norm xs (fun i => a i + a (t i) - 2*u i) =
      2 * (norm xs a - 2*norm xs u + dot xs a (a ∘ t)) := by
  have e := dot_reindex xs t perm a u
  rw [fixed] at e
  have f : norm xs (a ∘ t) = norm xs a := dot_reindex xs t perm a a
  change norm xs (fun i => a i + (a ∘ t) i - 2*u i) = _
  rw [defect_expand xs a (a ∘ t) u]
  omega

theorem purity_price (xs : List I) (a u : I → Int) (t : I → I)
    (perm : (xs.map t).Perm xs) (fixed : u ∘ t = u)
    (trace : dot xs a u = norm xs u) :
    2*norm xs u ≤ norm xs a + dot xs a (a ∘ t) := by
  have h := norm_nonneg xs (fun i => a i + a (t i) - 2*u i)
  rw [defect_identity xs a u t perm fixed trace] at h
  omega

theorem complementary (xs : List I) (a u : I → Int) (t : I → I)
    (perm : (xs.map t).Perm xs) (fixed : u ∘ t = u)
    (trace : dot xs a u = norm xs u) (budget : norm xs a ≤ 2*norm xs u)
    (orthogonal : dot xs a (a ∘ t)=0) (i : I) (hi : i ∈ xs) :
    a i + a (t i) = 2*u i := by
  have p := defect_identity xs a u t perm fixed trace
  have k := norm_detect xs (fun i => a i + a (t i) - 2*u i)
    (by rw [p];omega) i hi
  omega

end Orthogonal

abbrev Word (n : Nat) := Fin n → Bool
structure Cell (n : Nat) where
  row : Word n
  col : Word n
  imag : Bool

variable {n : Nat}
def toggle (i : Fin n) (w : Word n) : Word n :=
  fun j => if j=i then !w j else w j

def switch (i : Fin n) (x : Cell n) : Cell n :=
  ⟨toggle i x.row,toggle i x.col,x.imag⟩

theorem cancel_toggle (i : Fin n) (w : Word n) : toggle i (toggle i w)=w := by
  funext j
  unfold toggle;split <;> simp

theorem cancel_switch (i : Fin n) (x : Cell n) : switch i (switch i x)=x := by
  simp [switch,cancel_toggle]

open Classical in
noncomputable def center (k : Int) (x : Cell n) :=
  if x.row=x.col ∧ x.imag=false then k else 0

theorem center_fixed (k : Int) (i : Fin n) :
    (center k) ∘ (switch i) = center k := by
  funext x
  have e : toggle i x.row=toggle i x.col ↔ x.row=x.col :=
    ⟨fun h => by simpa [cancel_toggle] using congrArg (toggle i) h,
     fun h => congrArg _ h⟩
  simp only [Function.comp_apply,center,switch]
  by_cases h : x.row = x.col
  · simp [h]
  · simp [h,mt e.mp h]

abbrev Matrix (n : Nat) := Cell n → Int
def Perfect (a u : Matrix n) :=
  ∀ (i : Fin n) (x : Cell n), a x + a (switch i x) = 2*u x

theorem rigidity [DecidableEq (Cell n)] (a : Matrix n) (k : Int) (xs : List (Cell n))
    (listed : ∀ x, xs.count x=1)
    (trace : dot xs a (center k)=norm xs (center k))
    (budget : norm xs a ≤ 2*norm xs (center k))
    (orthogonal : ∀ i, dot xs a (a ∘ switch i)=0) : Perfect a (center k) := by
  intro i x
  exact complementary xs a _ (switch i) (reorder xs listed _ (cancel_switch i))
    (center_fixed k i) trace budget (orthogonal i) x
    (List.count_pos_iff.mp (by rw [listed];decide))


/-- Hit any finite list of sites, allowing repeats and arbitrary order. -/
def hit (a : Matrix n) : List (Fin n) → Matrix n
  | [] => a
  | i::is => hit a is ∘ switch i

theorem receipt {a : Matrix n} {k : Int} (h : Perfect a (center k))
    (is : List (Fin n)) (x : Cell n) :
    hit a is x = if is.length % 2 = 0 then a x else 2*center k x-a x := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    have e : center k (switch i x) = center k x := congrFun (center_fixed k i) x
    have p := h i x
    rw [hit,Function.comp_apply,ih,e,List.length_cons]
    split <;> split <;> omega

theorem branch_distinct (a : Matrix n) (xs : List (Cell n)) (i : Fin n)
    (w : 0 < norm xs a) (h : dot xs a (a ∘ switch i)=0) : a ≠ a ∘ switch i := by
  intro f
  rw [← f] at h
  exact Int.ne_of_gt w h

/-- At a coordinate whose omitted row and column indices are all zero,
this recurrence computes exactly the partial trace. Other coordinates
are redundant extensions and are not kept by the reader. -/
def discard (a : Matrix n) : List (Fin n) → Matrix n
  | [] => a
  | i::is => discard (fun x => a x + a (switch i x)) is

theorem discarded_center (k r : Int) (lost : List (Fin n)) (x : Cell n) :
    discard (fun y => r * center k y) lost x =
      2^lost.length * r * center k x := by
  induction lost generalizing r with
  | nil => simp [discard]
  | cons i is ih =>
    have e : (fun y : Cell n => r*center k y + r*center k (switch i y)) =
        (fun y => (2*r)*center k y) := by
      funext y
      have b : center k (switch i y)=center k y := congrFun (center_fixed k i) y
      rw [b,Int.mul_assoc];omega
    rw [discard,e,ih,List.length_cons,Int.pow_succ,Int.mul_assoc _ 2 r]

theorem erased {a : Matrix n} {k : Int} (h : Perfect a (center k))
    (hits : List (Fin n)) (i : Fin n) (rest : List (Fin n)) (x : Cell n) :
    discard (hit a hits) (i::rest) x = 2^(rest.length+1)*center k x := by
  have e : (fun y => hit a hits y + hit a hits (switch i y)) =
      (fun y => 2*center k y) := by
    funext y
    have c : center k (switch i y)=center k y := congrFun (center_fixed k i) y
    have g := h i y
    rw [receipt h,receipt h,c]
    split <;> omega
  rw [discard,e,discarded_center,Int.pow_succ]

theorem any_loss [DecidableEq (Cell n)] (a : Matrix n) (k : Int) (xs : List (Cell n))
    (listed : ∀ x, xs.count x=1)
    (trace : dot xs a (center k)=norm xs (center k))
    (budget : norm xs a ≤ 2*norm xs (center k))
    (orthogonal : ∀ i, dot xs a (a ∘ switch i)=0)
    (left right lost : List (Fin n)) (missing : lost ≠ []) :
    discard (hit a left) lost = discard (hit a right) lost := by
  have h := rigidity a k xs listed trace budget orthogonal
  cases lost with
  | nil => contradiction
  | cons i rest =>
    funext x
    rw [erased h,erased h]


/-! ## Strict integer AM–GM at an entropy threshold

An eigenvalue m/(dk) contributes m copies of the reciprocal charge
2kt/m. Its block has total charge 2kt. Taking t a common multiple
allows a proof with no logarithms or approximations.
-/
namespace Spectrum

def product : List Int → Int
  | [] => 1
  | a::xs => a * product xs

theorem split_prod (xs ys : List Int) (a : Int) :
    product (xs ++ a::ys)=a * product (xs++ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,List.cons_append,product,product,ih,Int.mul_left_comm]

theorem split_sum (xs ys : List Int) (a : Int) :
    (xs ++ a::ys).sum=a+(xs++ys).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,List.cons_append,List.sum_cons,List.sum_cons,ih];omega

theorem product_pos (xs : List Int) (h : ∀ x ∈ xs, 0<x) : 0<product xs := by
  induction xs with
  | nil => exact Int.zero_lt_one
  | cons x xs ih =>
    exact Int.mul_pos (h x List.mem_cons_self) (ih (fun i g => h i (List.mem_cons_of_mem _ g)))

theorem no_high (xs : List Int) (t : Int) (h : ∀ x ∈ xs, x≤t) :
    xs.sum ≤ (xs.length:Int)*t := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.sum_cons,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
    have := h a List.mem_cons_self
    have := ih (fun i g => h i (List.mem_cons_of_mem _ g))
    omega

theorem no_low (xs : List Int) (t : Int) (h : ∀ x ∈ xs, t≤x) :
    (xs.length:Int)*t ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.sum_cons,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
    have := h a List.mem_cons_self
    have := ih (fun i g => h i (List.mem_cons_of_mem _ g))
    omega

theorem exchange {a b t : Int} (h : (a<t ∧ t<b) ∨ (b<t ∧ t<a)) :
    a*b < t*(a+b-t) := by
  have p : 0<(t-a)*(b-t) := by
    rcases h with h|h
    · exact Int.mul_pos (by omega) (by omega)
    · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.mul_comm] at *
  omega

theorem arithmetic (t : Int) (ht : 0<t) (n : Nat) (zs : List Int)
    (len : zs.length=n) (pos : ∀ x ∈ zs, 0<x) (low : zs.sum ≤ (n:Int)*t) :
    product zs ≤ t^n ∧ (t^n ≤ product zs → ∀ x ∈ zs, x=t) := by
  induction n generalizing zs with
  | zero =>
    have := List.eq_nil_of_length_eq_zero len
    simp [this,product]
  | succ n ih =>
    cases zs with
    | nil => simp at len
    | cons a xs =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      have h := pos a List.mem_cons_self
      have p : ∀ x ∈ xs, 0<x := fun i g => pos i (List.mem_cons_of_mem _ g)
      rw [List.sum_cons,Int.natCast_succ,Int.add_mul,Int.one_mul] at low
      rw [product,Int.pow_succ,Int.mul_comm _ t]
      by_cases easy : a≤t ∧ xs.sum ≤ (n:Int)*t
      · obtain ⟨q,r⟩ := ih xs len p easy.2
        have pp := product_pos xs p
        have u := Int.mul_le_mul_of_nonneg_right easy.1 (Int.le_of_lt pp)
        have v := Int.mul_le_mul_of_nonneg_left q (Int.le_of_lt ht)
        refine ⟨Int.le_trans u v,?_⟩
        intro eq x hx
        have d := Int.le_of_mul_le_mul_left (Int.le_trans eq u) ht
        rcases List.mem_cons.mp hx with f|f
        · rw [f]
          have g := Int.le_of_mul_le_mul_right (Int.le_trans v eq) pp
          omega
        · exact r d x f
      have pair : ∃ b ∈ xs, (a<t ∧ t<b) ∨ (b<t ∧ t<a) := by
        apply Classical.byContradiction
        intro none
        by_cases k : a≤t
        · have r := no_high xs t (by
            intro b hb
            by_cases j : b≤t
            · exact j
            · exact False.elim (none ⟨b,hb,.inl ⟨by omega,by omega⟩⟩))
          rw [len] at r
          omega
        · have r := no_low xs t (by
            intro b hb
            by_cases j : t≤b
            · exact j
            · exact False.elim (none ⟨b,hb,.inr ⟨by omega,by omega⟩⟩))
          rw [len] at r
          omega
      obtain ⟨b,hb,hpair⟩ := pair
      have z := p b hb
      obtain ⟨ys,zs,rfl⟩ := List.mem_iff_append.mp hb
      rw [split_sum] at low
      have g : ∀ x ∈ ys++zs, 0<x := by
        intro x h'
        apply p
        simp only [List.mem_append,List.mem_cons] at *
        rcases h' with l|l
        · exact .inl l
        · exact .inr (.inr l)
      have l : ((a+b-t)::(ys++zs)).length=n := by simp at len ⊢;omega
      have bound := (ih _ l (by
        intro x hx
        rcases List.mem_cons.mp hx with e|e
        · omega
        · exact g _ e) (by rw [List.sum_cons];omega)).1
      rw [product] at bound
      have strict := Int.mul_lt_mul_of_pos_right (exchange hpair) (product_pos _ g)
      have r := Int.mul_le_mul_of_nonneg_left bound (Int.le_of_lt ht)
      rw [← Int.mul_assoc t] at r
      rw [split_prod,← Int.mul_assoc]
      exact ⟨by omega,fun _ => by omega⟩


def expand (charge : Nat → Int) : List Nat → List Int
  | [] => []
  | a::xs => List.replicate a (charge a) ++ expand charge xs

theorem expanded_size (q : Nat → Int) (ms : List Nat) :
    (expand q ms).length=ms.sum := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [expand,ih]

theorem repeats (a : Int) (ys : List Int) (m : Nat) :
    (List.replicate m a ++ ys).sum=(m:Int)*a + ys.sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,List.sum_cons,ih,
      Int.natCast_succ,Int.add_mul,Int.one_mul];omega

theorem expanded_total (ms : List Nat) (q : Nat → Int) (z : Int)
    (law : ∀ m ∈ ms, (m:Int)*q m = z) :
    (expand q ms).sum=(ms.length:Int)*z := by
  induction ms with
  | nil => simp [expand]
  | cons a ms ih =>
    have p := law a List.mem_cons_self
    rw [expand,repeats,ih (fun m hm => law m (List.mem_cons_of_mem _ hm)),p,
      List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

theorem expanded_mem (ms : List Nat) (q : Nat → Int) (x : Int) :
    x ∈ expand q ms ↔ ∃ m ∈ ms, m ≠ 0 ∧ x=q m := by
  induction ms with
  | nil => simp [expand]
  | cons a ms ih =>
    rw [expand,List.mem_append,List.mem_replicate,ih]
    constructor
    · rintro (⟨p,e⟩|⟨m,h,p,e⟩)
      · exact ⟨a,List.mem_cons_self,p,e⟩
      · exact ⟨m,List.mem_cons_of_mem _ h,p,e⟩
    · rintro ⟨m,h,p,e⟩
      rcases List.mem_cons.mp h with f|f
      · subst m;exact .inl ⟨p,e⟩
      · exact .inr ⟨m,f,p,e⟩

/-- The positive eigenvalues are m/(d*k), counting multiplicity in ms.
t is chosen to clear all reciprocal denominators. The two distinct
answers occupy disjoint rooms of size at least the support rank. -/
structure Ledger (ms : List Nat) (q : Nat → Int) (d k t : Int) : Prop where
  base : 0 < k
  scale : 0 < t
  positive : ∀ m ∈ ms, 0 < m ∧ 0 < q m
  reciprocal : ∀ m ∈ ms, (m:Int)*q m = 2*k*t
  normalized : (ms.sum:Int) = d*k
  room : ∃ a b : Int, ms.length ≤ a ∧ ms.length ≤ b ∧ a+b ≤ d

def costAtMostOne (ms : List Nat) (q : Nat → Int) (t : Int) :=
  t ^ ms.sum ≤ product (expand q ms)

theorem spectral_bound {ms : List Nat} {q : Nat → Int} {d k t : Int}
    (e : Ledger ms q d k t) :
    product (expand q ms) ≤ t ^ ms.sum ∧
    (costAtMostOne ms q t → ∀ m ∈ ms, (m:Int)=2*k) := by
  obtain ⟨a,b,u,v,w⟩ := e.room
  have h := Int.mul_le_mul_of_nonneg_right
    (show 2*(ms.length:Int) ≤ d by omega) (Int.le_of_lt (Int.mul_pos e.base e.scale))
  have cap : (expand q ms).sum ≤ (ms.sum:Int)*t := by
    rw [expanded_total ms q _ e.reciprocal,e.normalized]
    rwa [show (ms.length:Int)*(2*k*t)=2*(ms.length:Int)*(k*t) by ac_rfl,
      Int.mul_assoc d k t]
  have p : ∀ x ∈ expand q ms, 0<x := by
    intro x hx
    obtain ⟨m,hm,_,rfl⟩ := (expanded_mem _ _ _).mp hx
    exact (e.positive _ hm).2
  obtain ⟨s,l⟩ := arithmetic t e.scale _ _ (expanded_size q ms) p cap
  refine ⟨s,?_⟩
  intro budget m hm
  have same := l budget (q m) ((expanded_mem _ _ _).mpr
    ⟨m,hm,Nat.ne_of_gt (e.positive m hm).1,rfl⟩)
  have eq := e.reciprocal m hm
  rw [same] at eq
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt e.scale) eq

def purity (ms : List Nat) := (ms.map (fun m : Nat => (m:Int)*m)).sum

theorem flat_purity (k : Int) (ms : List Nat) (flat : ∀ m ∈ ms, (m:Int)=2*k) :
    purity ms = 2*k*(ms.sum:Int) := by
  unfold purity
  induction ms with
  | nil => simp
  | cons m ms ih =>
    have e := flat m List.mem_cons_self
    rw [List.map_cons,List.sum_cons,List.sum_cons,Int.natCast_add,Int.mul_add,
      ih (fun i h => flat _ (List.mem_cons_of_mem _ h)),e]

end Spectrum


open Spectrum

theorem last_bit [DecidableEq (Cell n)] (a : Matrix n) (xs : List (Cell n))
    {ms : List Nat} {q : Nat → Int} {d k t : Int}
    (e : Ledger ms q d k t) (price : costAtMostOne ms q t)
    (listed : ∀ x, xs.count x=1)
    (units : norm xs (center k)=d*k*k)
    (trace : dot xs a (center k)=norm xs (center k))
    (eigen : norm xs a = purity ms)
    (orthogonal : ∀ i, dot xs a (a ∘ switch i)=0) :
    Perfect a (center k) ∧ ∀ hits i rest x,
      discard (hit a hits) (i::rest) x = 2^(rest.length+1)*center k x := by
  have b : norm xs a ≤ 2*norm xs (center k) := by
    rw [eigen,flat_purity k ms ((spectral_bound e).2 price),e.normalized,units]
    rw [show 2*k*(d*k)=2*(d*k*k) by ac_rfl]
    exact Int.le_refl _
  have h := rigidity a k xs listed trace b orthogonal
  exact ⟨h,erased h⟩


namespace Bell

/-- The witness states S are equipped with any specified convex
mixtures. mix x y z a b records (a+b)z=ax+by in common units. -/
abbrev Mix (S : Type) := S → S → S → Int → Int → Prop

variable {S : Type} {mix : Mix S} {d : Int}
def affine (m : Mix S) (f : S → Int) :=
  ∀ x y z a b, m x y z a b → (a+b)*f z = a*f x+b*f y

structure Guess (m : Mix S) (scale : Int) where
  yes : S → Int
  feasible : ∀ s, 0 ≤ yes s ∧ yes s ≤ scale
  consistent : affine m yes

/-- Re Λ_s(|i><j|) at output position (u,v). -/
abbrev Channel (S : Type) := S → Bool → Bool → Bool → Bool → Int

/-- Four times the numerator of Bell overlap. The first bit chooses
the flip. The second chooses the relative phase. -/
def overlap (f : Channel S) (s : S) (x z : Bool) :=
  f s x x false false + f s (!x) (!x) true true +
    (if z then -(f s x (!x) false true + f s (!x) x true false)
     else f s x (!x) false true + f s (!x) x true false)

structure Decoder (m : Mix S) (scale : Int) where
  out : Channel S
  trace : ∀ s i j, out s i j false false + out s i j true true =
    if i=j then scale else 0
  positive : ∀ s x z, 0≤overlap out s x z
  consistent : ∀ i j u v, affine m (fun s => out s i j u v)

theorem partition (r : Decoder mix d) (s : S) :
    overlap r.out s false false + overlap r.out s false true +
    overlap r.out s true false + overlap r.out s true true = 4*d := by
  have a := r.trace s false false
  have b := r.trace s true true
  simp [overlap] at *
  omega

def extract (r : Decoder mix d) : Guess mix (4*d) where
  yes s := overlap r.out s false false
  feasible s := by
    have h := partition r s
    have a := r.positive s false true
    have b := r.positive s true false
    have c := r.positive s true true
    exact ⟨r.positive _ _ _,by omega⟩
  consistent := by
    intro x y z a b e
    have h := r.consistent false false false false x y z a b e
    have j := r.consistent true true true true x y z a b e
    have k := r.consistent false true false true x y z a b e
    have l := r.consistent true false true false x y z a b e
    simp only [overlap,Bool.not_false,Bool.false_eq_true,ite_false,Int.mul_add] at *
    omega

def fidelity (r : Decoder mix d) (x y : S) (p q : Int) :=
  p*overlap r.out x false false + q*overlap r.out y true false

def correct (g : Guess mix d) (x y : S) (p q : Int) :=
  p*g.yes x + q*(d-g.yes y)

theorem upper (r : Decoder mix d) (x y : S) (p q : Int) (hq : 0≤q) :
    fidelity r x y p q ≤ correct (extract r) x y p q := by
  have h := partition r y
  have a := r.positive y false true
  have b := r.positive y true true
  exact Int.add_le_add (Int.le_refl _) (Int.mul_le_mul_of_nonneg_left
    (show overlap r.out y true false ≤ 4*d-overlap r.out y false false by omega) hq)

/-- A measurement followed by a classically controlled flip. -/
def guessed (g : Guess mix d) : Channel S := fun s i j u v =>
  (if i=u ∧ j=v then g.yes s else 0) +
  (if i=(!u) ∧ j=(!v) then d-g.yes s else 0)

def recover (g : Guess mix d) : Decoder mix d where
  out := guessed g
  trace _ i j := by cases i <;> cases j <;> simp [guessed] <;> omega
  positive s x z := by
    have h := g.feasible s
    cases x <;> cases z <;> simp [overlap,guessed] <;> omega
  consistent i j u v := by
    intro x y z a b e
    have h := g.consistent x y z a b e
    unfold guessed
    split <;> split <;> simp only [Int.add_zero,Int.zero_add,Int.mul_sub,
      Int.mul_zero,Int.mul_add,Int.add_mul a b d] <;> omega

theorem attain (g : Guess mix d) (x y : S) (p q : Int) :
    fidelity (recover g) x y p q = 4 * correct g x y p q := by
  simp only [fidelity,recover,overlap,guessed,correct]
  simp
  simp only [Int.mul_add,Int.mul_sub]
  omega


theorem blind (r : Decoder mix d) (x : S) (p q : Int) (hq : 0 ≤ q) :
    fidelity r x x p q ≤ max p q * (4*d) := by
  apply Int.le_trans (upper r x x p q hq)
  let g := extract r
  have h := g.feasible x
  have a := Int.mul_le_mul_of_nonneg_right (show p ≤ max p q by omega) h.1
  have b := Int.mul_le_mul_of_nonneg_right (show q ≤ max p q by omega)
    (show 0 ≤ 4*d-g.yes x by omega)
  change p*g.yes x+q*(4*d-g.yes x) ≤ _
  rw [Int.mul_sub (max p q)] at b
  omega

def constant (m : Mix S) (hd : 0≤d) (u : Bool) : Guess m d where
  yes _ := if u then d else 0
  feasible _ := by split <;> omega
  consistent := by intro x y z a b _;rw [Int.add_mul]

theorem best_blind (m : Mix S) (hd : 0≤d) (x : S) (p q : Int) :
    ∃ r : Decoder m d, fidelity r x x p q = max p q * (4*d) := by
  by_cases h : p≤q
  · refine ⟨recover (constant m hd false),?_⟩
    rw [attain,correct,Int.max_eq_right h]
    simp [constant]; ac_rfl
  · refine ⟨recover (constant m hd true),?_⟩
    rw [attain,correct,Int.max_eq_left (by omega)]
    simp [constant]; ac_rfl

theorem full_access (g : Guess mix d) (x y : S) (p q : Int)
    (idle : g.yes x=d) (flip : g.yes y=0) :
    fidelity (recover g) x y p q = (p+q)*(4*d) := by
  rw [attain,correct,idle,flip,Int.sub_zero,Int.add_mul,Int.mul_add]
  ac_rfl

theorem ceiling (r : Decoder mix d) (x y : S) (p q : Int) (hp : 0≤p) (hq : 0≤q) :
    fidelity r x y p q ≤ (p+q)*(4*d) := by
  apply Int.le_trans (upper r x y p q hq)
  rw [Int.add_mul]
  exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left ((extract r).feasible x).2 hp)
    (Int.mul_le_mul_of_nonneg_left (by have := ((extract r).feasible y).1; omega) hq)

theorem proper (m : Mix (Matrix n)) (r : Decoder m d)
    {a : Matrix n} {k : Int} (h : Perfect a (center k))
    (i : Fin n) (rest left right : List (Fin n)) (p q : Int) (hq : 0≤q) :
    let x := discard (hit a left) (i::rest)
    let y := discard (hit a right) (i::rest)
    fidelity r x y p q ≤ max p q*(4*d) := by
  have e : discard (hit a left) (i::rest) = discard (hit a right) (i::rest) := by
    funext x
    rw [erased h,erased h]
  dsimp only
  rw [e]
  exact blind r _ p q hq

end Bell


/-- The observation pattern is reported to the reader. At each site
the left branch keeps access and the right branch loses that site.
Weights are unnormalized integers, so rational losses are exact. -/
def tree (keep lose all someLost : Int) : Nat → Int
  | 0 => all
  | k+1 => keep * tree keep lose all someLost k +
           lose * tree keep lose someLost someLost k

theorem independent_access (keep lose all someLost : Int) (sites : Nat) :
    tree keep lose all someLost sites =
      (keep+lose)^sites * someLost + keep^sites*(all-someLost) := by
  induction sites generalizing all with
  | zero => simp [tree];omega
  | succ k ih =>
    rw [tree,ih,ih,Int.pow_succ,Int.pow_succ,Int.sub_self,Int.mul_zero,Int.add_zero,
      Int.mul_add keep,Int.mul_add _ keep,Int.add_mul]
    have a : (keep+lose)^k*keep*someLost=keep*((keep+lose)^k*someLost) := by ac_rfl
    have b : (keep+lose)^k*lose*someLost=lose*((keep+lose)^k*someLost) := by ac_rfl
    have c : keep^k*keep*(all-someLost)=keep*(keep^k*(all-someLost)) := by ac_rfl
    rw [a,b,c];omega

theorem balanced (keep lose : Int) (sites : Nat) :
    tree keep lose 2 1 sites = (keep+lose)^sites + keep^sites := by
  rw [independent_access]
  simp

/-- A coordinate identity for the separable mixture at balance.
Both sides are eight times the density-matrix entry at row (i,j)
and column (k,l). The right side comes from the product signs. -/
theorem separable (i j k l : Bool) :
    (if (i ^^ j) = (k ^^ l) then (2:Int) else 0) =
    1 + (if i ^^ j then (-1:Int) else 1) * (if k ^^ l then (-1:Int) else 1) := by
  cases i <;> cases j <;> cases k <;> cases l <;> decide

/-- Entropy accounting in common integer units. The supplied
inequalities here are the information-theoretic inputs. -/
theorem two_sided (whole sub cost subCost average bit noise localNoise : Int)
    (fano : bit-noise ≤ average-(whole-cost))
    (discarded : average ≤ (sub-subCost)+(whole-sub))
    (reader : bit-localNoise ≤ subCost) :
    bit-localNoise ≤ subCost ∧ subCost ≤ cost-bit+noise ∧
    2*bit ≤ cost+noise+localNoise := by omega

/-- The controlled prediction changes the Bell label by the guessed
flip. Different phases are kept in the test, including both signs. -/
theorem correction (flip predict : Bool) :
    (flip ^^ predict) = false ↔ flip = predict := by
  cases flip <;> cases predict <;> decide



theorem norm_parts {I : Type} (a : I → Int) (xs ys : List I) :
    norm (xs++ys) a=norm xs a + norm ys a := by
  unfold norm
  induction xs with
  | nil => simp [dot,total]
  | cons i xs ih => rw [List.cons_append,head_dot,head_dot,ih];omega

/-- A stability bound for any one lost site. The list kept uses
coordinates with row and column both zero at that site. The corresponding
coordinates with both indices one give a second copy in the full norm.
Off-diagonal blocks contribute a nonnegative remainder. -/
theorem one_loss_stability [DecidableEq (Cell n)] (a : Matrix n) (k : Int)
    (i : Fin n) (xs kept other : List (Cell n))
    (listed : ∀ x, xs.count x=1)
    (trace : dot xs a (center k)=norm xs (center k))
    (blocks : xs.Perm (kept ++ kept.map (switch i) ++ other)) :
    norm kept (fun x => discard a [i] x - 2*center k x) ≤
      norm xs a - 2*norm xs (center k) + dot xs a (a ∘ switch i) := by
  let f := fun x => a x + a (switch i x) - 2*center k x
  have eq : f ∘ switch i = f := by
    funext x
    have c : center k (switch i x)=center k x := congrFun (center_fixed k i) x
    simp only [Function.comp_apply,f,cancel_switch,c]
    omega
  have u : norm (kept.map (switch i)) f = norm kept f := by
    have g : norm (kept.map (switch i)) f = norm kept (f ∘ switch i) := by
      simp [norm,dot,total,Function.comp_def]
    rw [g,eq]
  have t := defect_identity xs a _ _ (reorder xs listed (switch i) (cancel_switch i))
    (center_fixed k i) trace
  have v : norm xs f=norm (kept ++ kept.map (switch i) ++ other) f :=
    sum_reorder blocks (fun x => f x*f x)
  rw [norm_parts,norm_parts,u] at v
  have o := norm_nonneg other f
  change norm xs f = _ at t
  change norm kept f ≤ _
  omega

theorem anti_sign {a : Matrix n} {k : Int} (h : Perfect a (center k))
    (i : Fin n) (x : Cell n) :
    a (switch i x)-center k (switch i x) = -(a x-center k x) := by
  have e : center k (switch i x)=center k x := congrFun (center_fixed k i) x
  have p := h i x
  omega

end WitnessBit
