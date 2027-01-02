module

public import Std

@[expose] public section

namespace Distinctions.C24
variable {V : Type}

def total : List V → (V → Rat) → Rat
  | [], _ => 0
  | i::is, f => f i + total is f

theorem total_constant (is : List V) (c : Rat) :
    total is (fun _ => c) = (is.length : Rat) * c := by
  induction is with
  | nil => simp [total]
  | cons i is ih => rw [total,ih,List.length_cons]; grind

theorem total_add (is : List V) (f g : V → Rat) :
    total is (fun i => f i + g i) = total is f + total is g := by
  induction is with
  | nil => simp [total]; grind
  | cons i is ih => simp only [total,ih]; grind

theorem total_sub (is : List V) (f g : V → Rat) :
    total is (fun i => f i - g i) = total is f - total is g := by
  induction is with
  | nil => simp [total]; grind
  | cons i is ih => simp only [total,ih]; grind

theorem total_mul (is : List V) (f : V → Rat) (c : Rat) :
    total is (fun i => c * f i) = c * total is f := by
  induction is with
  | nil => simp [total]
  | cons i is ih => simp only [total,ih]; grind

theorem total_mono (is : List V) (f g : V → Rat)
    (h : ∀ i ∈ is, f i ≤ g i) : total is f ≤ total is g := by
  induction is with
  | nil => exact Rat.le_refl
  | cons i is ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    simp only [total]
    grind

theorem square_nonneg (x : Rat) : 0 ≤ x^2 := by
  rw [show x^2 = x*x by grind]
  rcases Rat.nonneg_total x with h|h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg h h
    grind


theorem cross_square (is : List V) (x y : V → Rat) (a b : Rat) :
    2*a*b*total is (fun i => x i*y i) ≤
    a^2*total is (fun i => (y i)^2) + b^2*total is (fun i => (x i)^2) := by
  have h := total_mono is (fun i => 2*a*b*(x i*y i))
    (fun i => a^2*(y i)^2 + b^2*(x i)^2) (by
      intro i _
      have e := square_nonneg (a*y i-b*x i)
      grind)
  rw [total_mul,total_add,total_mul,total_mul] at h
  exact h

theorem cauchy (is : List V) (x y : V → Rat) :
    (total is (fun i => x i*y i))^2 ≤
      total is (fun i => (x i)^2) * total is (fun i => (y i)^2) := by
  induction is with
  | nil => simp only [total]; grind
  | cons i is ih =>
    have h := cross_square is x y (x i) (y i)
    simp only [total]
    grind


variable {W I J : Type}

theorem exchange (xs : List V) (ys : List W) (f : V → W → Rat) :
    total xs (fun i => total ys (f i)) =
      total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    simp only [total]
    rw [total_constant]
    grind
  | cons x xs ih =>
    simp only [total]
    rw [total_add,ih]

theorem total_nonnegative (xs : List V) (f : V → Rat) :
    0 ≤ total xs (fun i => (f i)^2) := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have := square_nonneg (f x)
    simp only [total]
    grind

theorem one_row (xs : List V) (f : V → Rat) (i : V) (hi : i ∈ xs) :
    (f i)^2 ≤ total xs (fun j => (f j)^2) := by
  induction xs with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [total]
    rcases List.mem_cons.mp hi with h|h
    · rw [h]
      have := total_nonnegative xs f
      grind
    · have := square_nonneg (f x)
      have := ih h
      grind

-- A finite rational form of the partial trace estimate.
def block (js : List J) (es : List V) (f : J → V → V → Rat) :=
  total js (fun j => total es (fun u => total es (fun v => f j u v)))

theorem partial_trace (js : List J) (es : List V) (f : J → V → V → Rat) :
    total js (fun j => (total es (fun u => f j u u))^2) ≤
       (es.length : Rat) * block js es (fun j u v => (f j u v)^2) := by
  unfold block
  rw [← total_mul]
  apply total_mono
  intro j _
  have h := cauchy es (fun _ => (1 : Rat)) (fun u => f j u u)
  simp only [Rat.one_mul,show (1:Rat)^2=1 by grind,total_constant,Rat.mul_one] at h
  have p := total_mono es (fun u => (f j u u)^2)
    (fun u => total es (fun v => (f j u v)^2))
    (fun u hu => one_row es (f j u) u hu)
  have hn : 0 ≤ (es.length : Rat) := by exact_mod_cast Nat.zero_le es.length
  have q := Rat.mul_le_mul_of_nonneg_left p hn
  grind

theorem block_add (js : List J) (es : List V) (f g : J → V → V → Rat) :
    block js es (fun j u v => f j u v + g j u v) =
      block js es f + block js es g := by
  simp only [block,total_add]

theorem block_mul (js : List J) (es : List V) (f : J → V → V → Rat) (c : Rat) :
    block js es (fun j u v => c * f j u v) = c * block js es f := by
  simp only [block,total_mul]

theorem block_total (js : List J) (es : List V) (xs : List I) (f : I → J → V → V → Rat) :
    block js es (fun j u v => total xs (fun i => f i j u v)) =
      total xs (fun i => block js es (f i)) := by
  induction xs with
  | nil => simp only [block,total,total_constant]; grind
  | cons x xs ih => simp only [total]; rw [block_add,ih]


def col (xs : List I) (f : I → J → V → V → Rat) (j : J) (u v : V) :=
  total xs (fun i => f i j u v)

def ortho (js : List J) (es : List V) (xs : List I) (f : I → J → V → V → Rat) :=
  xs.Pairwise fun i k => block js es (fun j u v => f i j u v * f k j u v) = 0

-- Orthogonal alternatives stay orthogonal after taking out the reader overlap.
theorem pythagoras (js : List J) (es : List V) (xs : List I)
    (f : I → J → V → V → Rat) (h : ortho js es xs f) :
    block js es (fun j u v => (col xs f j u v)^2) =
      total xs (fun i => block js es (fun j u v => (f i j u v)^2)) := by
  induction xs with
  | nil =>
    simp only [block,col,total,show (0:Rat)^2=0 by grind,total_constant]
    grind
  | cons x xs ih =>
    obtain ⟨p,h'⟩ := List.pairwise_cons.mp h
    have z : block js es (fun j u v => f x j u v * col xs f j u v) = 0 := by
      have a := block_total js es xs (fun i j u v => f x j u v * f i j u v)
      simp only [total_mul] at a
      unfold col
      rw [a]
      clear a h h' ih
      induction xs with
      | nil => rfl
      | cons y ys hy =>
        have e := p y (by simp)
        have k := hy (fun i hi => p i (by simp [hi]))
        rw [total,e,k]
        grind
    have e : (fun j u v => (col (x::xs) f j u v)^2) =
        (fun j u v => (f x j u v)^2 + (col xs f j u v)^2 +
          2 * (f x j u v * col xs f j u v)) := by
      funext j u v
      simp only [col,total]
      grind
    rw [e,block_add,block_add,block_mul,z,ih h',total]
    grind

-- With the normalization of section 13, the left side is L times
-- the squared norm after the second reader. The right side is K² times
-- the initial squared norm. The two hypotheses are orthogonality of the
-- first alternatives and completeness after tracing out the shared support.
theorem reader_overlap {Z : Type} (zs : List Z) (js : List J) (es : List V)
    (xs : List I) (f : Z → I → J → V → V → Rat) (wt : I → Rat)
    (h : ∀ z, ortho js es xs (f z))
    (hc : ∀ i, total zs (fun z => block js es (fun j u v => (f z i j u v)^2)) =
           (es.length : Rat) * wt i) :
    total zs (fun z => total js (fun j => (total es (fun u => col xs (f z) j u u))^2))
       ≤ (es.length : Rat)^2 * total xs wt := by
  have q := total_mono zs _ _ (fun z _ => partial_trace js es (col xs (f z)))
  simp only [pythagoras js es xs _ (h _),total_mul] at q
  rw [exchange zs xs] at q
  simp only [hc,total_mul] at q
  grind


-- Signed basis states. The second bit is the exponent of −1.
def cross (x : Bool) (s : Bool × Bool) := (s.1 ^^ x, s.2)
def delay (y : Bool) (s : Bool × Bool) := (s.1, s.2 ^^ (s.1 && y))

theorem crossed (x y : Bool) (s : Bool × Bool) :
    delay y (cross x (delay y (cross x s))) = (s.1, s.2 ^^ (x && y)) := by
  rcases s with ⟨a,b⟩
  cases x <;> cases y <;> cases a <;> cases b <;> decide

theorem nested (x y : Bool) (s : Bool × Bool) :
    cross x (delay y (delay y (cross x s))) = s := by
  rcases s with ⟨a,b⟩
  cases x <;> cases y <;> cases a <;> cases b <;> decide

-- The intersection parity is the xor of the open indicators at the two ends.
theorem contact_parity (u v a b : Bool) :
    ((a && u && b) ^^ (a && v && b)) = (a && (u ^^ v) && b) := by
  cases u <;> cases v <;> cases a <;> cases b <;> decide

-- Exponent of the remote implementation, including both local corrections.
theorem remote (a b m n : Bool) :
    ((((m ^^ a) && (b ^^ n)) ^^ (a && n)) ^^ (m && b)) =
       ((a && b) ^^ (m && n)) := by
  cases a <;> cases b <;> cases m <;> cases n <;> decide

-- Real Pauli actions on the two sign-bearing halves of a borrowed pair.
def pa (x z : Bool) (s : Bool × Bool) := cross x (delay z s)
def pb (z x : Bool) (s : Bool × Bool) := delay z (cross x s)

theorem borrowed (a₁ a₂ b₁ b₂ t : Bool) :
    let L := pa a₁ a₂ (pb b₁ b₂ (t,false))
    let R := pb b₁ b₂ (pa a₁ a₂ (t,false))
    L.1 = R.1 ∧ L.1 = ((t ^^ b₂) ^^ a₁) ∧
     (L.2 ^^ R.2) = ((a₁ && b₁) ^^ (a₂ && b₂)) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases t <;> decide

theorem borrowed_bijection (a b t : Bool) : ((((t ^^ b) ^^ a) ^^ b) ^^ a) = t := by
  cases a <;> cases b <;> cases t <;> decide

-- Extra score from a limited-accuracy copy. The underlying amplitudes
-- p and p' and the tradeoff coefficients satisfy the indicated identities.
theorem frontier (p p' c s : Rat) (hp : p^2 + p'^2 = 1)
    (hc : c^2 + s^2 = 1) :
    (p*c+p'*s)^2 + (p*s-p'*c)^2 = 1 ∧
    p*(p*c+p'*s)-p'*(p*s-p'*c)=c := by
  constructor
  · rw [show (p*c+p'*s)^2 + (p*s-p'*c)^2 = (p^2+p'^2)*(c^2+s^2) by grind,
         hc,hp]
    grind
  · rw [show p*(p*c+p'*s)-p'*(p*s-p'*c) = c*(p^2+p'^2) by grind,hp]
    grind



-- Sequential program interrogation. a is the norm of the error on the
-- original state and b is the norm removed from the running state.
theorem sequential_error (xs : List V) (a b : V → Rat)
    (delta : Rat) (h : ∀ i ∈ xs, (a i)^2 ≤ delta)
    (t : total xs (fun i => (b i)^2) ≤ 2*total xs (fun i => a i*b i)) :
    total xs (fun i => (b i)^2) ≤ 4*(xs.length : Rat)*delta := by
  have h0 := total_nonnegative xs a
  have l := total_nonnegative xs b
  have u := total_mono xs (fun i => (a i)^2) (fun _ => delta) h
  rw [total_constant] at u
  have w := Rat.mul_le_mul_of_nonneg_right u l
  have v := cauchy xs a b
  generalize total xs (fun i => (b i)^2) = y at *
  generalize total xs (fun i => (a i)^2) = x at *
  generalize total xs (fun i => a i*b i) = z at *
  have k := Rat.mul_nonneg (show 0 ≤ 2*z-y by grind) (show 0 ≤ 2*z+y by grind)
  apply Classical.byContradiction
  intro hn
  have hy : 0 < y := by
    by_cases hn' : y = 0
    · grind
    · grind
  have p := Rat.mul_pos hy (show 0 < y-4*(xs.length : Rat)*delta by grind)
  grind

-- Measurement effects on a common dominating operator give a dimension
-- or dense-tag bound by summing their diagonal success terms.
theorem program_bound (xs : List V) (p t : V → Rat) (delta dim : Rat)
    (err : ∀ i ∈ xs, 1-delta ≤ p i) (dom : ∀ i ∈ xs, p i ≤ t i)
    (complete : total xs t = dim) : (xs.length : Rat)*(1-delta) ≤ dim := by
  have x := total_mono xs (fun _ => 1-delta) p err
  have y := total_mono xs p t dom
  rw [total_constant] at x
  grind


#print axioms total_constant
#print axioms total_add
#print axioms total_sub
#print axioms total_mul
#print axioms total_mono
#print axioms square_nonneg
#print axioms cross_square
#print axioms cauchy
#print axioms exchange
#print axioms total_nonnegative
#print axioms one_row
#print axioms partial_trace
#print axioms block_add
#print axioms block_mul
#print axioms block_total
#print axioms pythagoras
#print axioms reader_overlap
#print axioms crossed
#print axioms nested
#print axioms contact_parity
#print axioms remote
#print axioms borrowed
#print axioms borrowed_bijection
#print axioms frontier
#print axioms sequential_error
#print axioms program_bound
end Distinctions.C24
