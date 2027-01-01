module

public import Std

@[expose] public section

/-!
# Finite ambiguity of repeated loop tests

Recursion LVIII, the four-geometry control (pp. 34–36). A histogram h(l)
counts length-l cycles of the job permutation. The jth test counts the
fixed words of its jth power. For two permutations on D words matching
the first r tests, the time-average formula in the paper assigns a
difference (O₁ − E₁ − O₂ + E₂)/(8D), using odd/even cycle counts.

We prove the discrete optimization, including attainment, conditional on
that spectral formula. All denominators are cleared. The continuum spectral
statement and time average are outside this finite formalization.
-/

namespace JobLoops

abbrev Hist := Nat → Nat

/-- Sum f on indices start+1 through start+n. -/
def block (start : Nat) (f : Hist) : Nat → Nat
  | 0 => 0
  | n+1 => block start f n + f (start + (n+1))

theorem block_eq {r n : Nat} {f g : Hist}
    (h : ∀ i, r < i → i ≤ r+n → f i = g i) : block r f n = block r g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [block,block,ih (fun i a b => h i a (by omega)),h _ (by omega) (by omega)]

theorem split_block (f : Hist) (r n : Nat) :
    block 0 f (r+n) = block 0 f r + block r f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc,block,ih,block,Nat.zero_add,Nat.add_assoc,Nat.add_assoc r]

def answers (h : Hist) (j : Nat) :=
  block 0 (fun i => if i ∣ j then i*h i else 0) j

def sameTests (a b : Hist) (r : Nat) :=
  ∀ j, 0 < j → j ≤ r → answers a j = answers b j

def agree (a b : Hist) (r : Nat) :=
  ∀ j, 0 < j → j ≤ r → a j = b j

theorem triangular {a b : Hist} {r : Nat} : sameTests a b r ↔ agree a b r := by
  constructor
  · intro h j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro lo hi
      have eq := h j lo hi
      cases j with
      | zero => omega
      | succ i =>
        let f (u : Hist) (k : Nat) := if k ∣ i+1 then k*u k else 0
        have prev : block 0 (f a) i = block 0 (f b) i := by
          apply block_eq
          intro k x y
          simp only [f,ih k (by omega) x (by omega)]
        change block 0 (f a) (i+1) = block 0 (f b) (i+1) at eq
        rw [block,block,prev,Nat.zero_add] at eq
        have z := Nat.add_left_cancel eq
        exact Nat.mul_left_cancel lo (by simpa only [f,ite_eq_left (Nat.dvd_refl _)] using z)
  · intro h j _ hi
    apply block_eq
    intro i x y
    simp only [h i x (by omega)]

def mass (a : Hist) (r n : Nat) := block r (fun i => i*a i) n
def count (a : Hist) (p r n : Nat) := block r (fun i => if i % 2 = p then a i else 0) n

theorem split_mass (a : Hist) (r n : Nat) :
    mass a 0 (r+n) = mass a 0 r + mass a r n := split_block _ _ _

theorem split_count (a : Hist) (p r n : Nat) :
    count a p 0 (r+n) = count a p 0 r + count a p r n := split_block _ _ _

theorem residual {a b : Hist} {r n : Nat} (h : sameTests a b r)
    (size : mass a 0 (r+n) = mass b 0 (r+n)) : mass a r n = mass b r n := by
  have eq : mass a 0 r = mass b 0 r := by
    apply block_eq
    intro i u v
    rw [triangular.mp h i u (by omega)]
  rw [split_mass,split_mass,eq] at size
  exact Nat.add_left_cancel size

def width (r p : Nat) : Nat := if (r+1)%2 = p then r+1 else r+2

theorem next (r p : Nat) (hp : p ≤ 1) :
    r < width r p ∧ width r p ≤ r+2 ∧ width r p % 2 = p := by
  unfold width
  split <;> omega

theorem price (a : Hist) (p r n : Nat) :
    width r p * count a p r n ≤ mass a r n := by
  induction n with
  | zero => simp [count,mass,block]
  | succ n ih =>
    unfold count mass at *
    rw [block,block,Nat.mul_add]
    apply Nat.add_le_add ih
    split
    · apply Nat.mul_le_mul_right
      unfold width
      split <;> omega
    · simp

/-- Positive part of the difference of the odd-minus-even counts.
Swap arguments for the reverse comparison. -/
def gap (a b : Hist) (r n : Nat) :=
  (count a 1 r n + count b 0 r n) - (count a 0 r n + count b 1 r n)

theorem remove_known {a b : Hist} {r : Nat} (h : sameTests a b r) (n : Nat) :
    gap a b 0 (r+n) = gap a b r n := by
  have eq (p) : count a p 0 r = count b p 0 r := by
    apply block_eq
    intro i u v
    rw [triangular.mp h i u (by omega)]
  unfold gap
  rw [split_count,split_count,split_count,split_count,eq,eq]
  omega

/-- With o,e the next odd and even lengths and M residual words,
the bound on the difference of spectral means is M(1/o+1/e)/(8D). -/
theorem envelope {a b : Hist} {r n : Nat} (h : sameTests a b r)
    (size : mass a 0 (r+n) = mass b 0 (r+n)) :
    (width r 1 * width r 0) * gap a b 0 (r+n) ≤
      (width r 1 + width r 0) * mass a r n := by
  have lo := Nat.mul_le_mul_left (width r 0) (price a 1 r n)
  have hi := Nat.mul_le_mul_left (width r 1) (price b 0 r n)
  rw [← residual h size] at hi
  rw [remove_known h]
  unfold gap
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  rw [Nat.mul_add,Nat.add_mul,Nat.add_comm (_ * mass a r n) (_ * mass a r n)]
  rw [Nat.mul_comm (width r 0) (width r 1 * _),Nat.mul_assoc,
      Nat.mul_comm (count a 1 r n),← Nat.mul_assoc] at lo
  rw [← Nat.mul_assoc] at hi
  exact Nat.add_le_add lo hi


/-- Keep any desired low histogram through r, then put every remaining
cycle at the first length of parity p after r. -/
def pack (base : Hist) (r p k : Nat) : Hist :=
  fun i => if i ≤ r then base i else if i = width r p then k else 0

theorem same_pack (base : Hist) (r i j : Nat) :
    sameTests (pack base r 1 i) (pack base r 0 j) r := by
  apply triangular.mpr
  intro k _ h
  simp [pack,h]

theorem pack_mass (base : Hist) (r p k : Nat) :
    mass (pack base r p k) r 2 = width r p * k := by
  have t : width r p = r+1 ∨ width r p = r+2 := by unfold width; split <;> simp
  rcases t with e | e <;> simp [mass,block,pack,show ¬ r+1 ≤ r by omega,show ¬ r+2 ≤ r by omega,e]

theorem pack_count (base : Hist) (r p k q : Nat) (hp : p ≤ 1) :
    count (pack base r p k) q r 2 = if p = q then k else 0 := by
  obtain ⟨a,b,c⟩ := next r p hp
  have t : width r p = r+1 ∨ width r p = r+2 := by omega
  rcases t with e | e
  · rw [e] at c
    simp [count,block,pack,show ¬ r+1 ≤ r by omega,show ¬ r+2 ≤ r by omega,e,c]
  · rw [e] at c
    simp [count,block,pack,show ¬ r+1 ≤ r by omega,show ¬ r+2 ≤ r by omega,e,c]

theorem pack_total (base : Hist) (r p k : Nat) :
    mass (pack base r p k) 0 (r+2) = mass base 0 r + width r p * k := by
  rw [split_mass,pack_mass]
  apply congrArg (· + width r p * k)
  apply block_eq
  intro i _ v
  simp only [pack,ite_eq_left (show i ≤ r by omega)]

/-- Arbitrary shared short cycles. For every multiple of o e residual
words the two packs attain the bound exactly. -/
theorem sharp (r t : Nat) (base : Hist) :
    let o := width r 1
    let e := width r 0
    let a := pack base r 1 (e*t)
    let b := pack base r 0 (o*t)
    sameTests a b r ∧
    mass a 0 (r+2) = mass b 0 (r+2) ∧
    mass a r 2 = (o*e)*t ∧
    gap a b 0 (r+2) = (o+e)*t ∧
    (o*e)*gap a b 0 (r+2) = (o+e) * mass a r 2 := by
  dsimp only
  have h := same_pack base r (width r 0 * t) (width r 1 * t)
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · rw [pack_total,pack_total,← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm (width r 1)]
  · rw [pack_mass,Nat.mul_assoc]
  · rw [remove_known h]
    simp [gap,pack_count,Nat.add_mul,Nat.add_comm]
  · rw [remove_known h,pack_mass]
    simp [gap,pack_count,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
      Nat.add_comm]

def sixFixed : Hist := fun i => if i = 1 then 6 else 0

/-- Twelve words with a fixed fraction of one half. The gap in the
numerator is 5, giving 5/96 in the time-mean formula. -/
theorem first_order :
    let a := pack sixFixed 1 1 2
    let b := pack sixFixed 1 0 3
    mass a 0 3 = 12 ∧ mass b 0 3 = 12 ∧
    answers a 1 = 6 ∧ answers b 1 = 6 ∧ answers a 2 = 6 ∧ answers b 2 = 12 ∧
    gap a b 0 3 = 5 := by decide


/-! ### Explicit job permutations giving the two possible periods

The first coordinate x is an external Boolean parameter conserved by
both jobs. The other three registers are residues modulo N. -/

variable {N : Nat}

def plus (a : Fin N) (k : Nat) : Fin N :=
  ⟨(a.val + k) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

def minus (a : Fin N) (k : Nat) := plus a (N - k%N)

theorem plus_plus (a : Fin N) (k j : Nat) :
    plus (plus a k) j = plus a (k+j) := by
  apply Fin.ext
  simp [plus,Nat.mod_add_mod,Nat.add_assoc]

theorem plus_zero (a : Fin N) : plus a 0 = a := by
  apply Fin.ext
  simp [plus, Nat.mod_eq_of_lt a.isLt]

theorem minus_plus (a : Fin N) (k : Nat) : minus (plus a k) k = a := by
  have l := Nat.mod_lt k (Nat.zero_lt_of_lt a.isLt)
  apply Fin.ext
  change (((a.val+k)%N + (N - k%N)) % N) = _
  rw [← Nat.add_mod_mod a.val k N,Nat.mod_add_mod,Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_lt l)]
  simp [Nat.mod_eq_of_lt a.isLt]

theorem plus_minus (a : Fin N) (k : Nat) : plus (minus a k) k = a := by
  rw [minus,plus_plus,Nat.add_comm,← plus_plus]
  exact minus_plus a k

theorem plus_return (a : Fin N) (k : Nat) : plus a k = a ↔ N ∣ k := by
  constructor
  · intro e
    have q := congrArg (fun y => (y.val + (N - a.val)) % N) e
    change ((a.val+k)%N + (N - a.val)) % N = (a.val + (N - a.val)) % N at q
    rw [Nat.mod_add_mod,Nat.add_comm a.val k,Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_lt a.isLt),
      Nat.add_mod_right,Nat.mod_self] at q
    exact Nat.dvd_of_mod_eq_zero q
  · intro h
    apply Fin.ext
    change (a.val+k)%N = a.val
    rw [← Nat.add_mod_mod a.val k N,Nat.mod_eq_zero_of_dvd h,Nat.add_zero,
      Nat.mod_eq_of_lt a.isLt]

abbrev Job (n : Nat) := Fin n × Fin n × Fin n

def first (x : Bool) (s : Job N) : Job N :=
  (plus s.1 x.toNat,s.2)
def unfirst (x : Bool) (s : Job N) : Job N :=
  (minus s.1 x.toNat,s.2)
def second (k : Nat) (s : Job N) : Job N :=
  (s.1,plus s.2.1 (s.2.2.val + k*s.1.val),s.2.2)
def unsecond (k : Nat) (s : Job N) : Job N :=
  (s.1,minus s.2.1 (s.2.2.val + k*s.1.val),s.2.2)

theorem reversible (x : Bool) (k : Nat) (s : Job N) :
    unfirst x (first x s) = s ∧ first x (unfirst x s) = s ∧
    unsecond k (second k s) = s ∧ second k (unsecond k s) = s := by
  simp [first,unfirst,second,unsecond,minus_plus,plus_minus]

def loop (x : Bool) (k : Nat) (s : Job N) :=
  unsecond k (unfirst x (second k (first x s)))

def shift (j : Nat) (s : Job N) : Job N := (s.1,plus s.2.1 j,s.2.2)

theorem two_orders (x : Bool) (k : Nat) (s : Job N) :
    second k (first x s) = first x (second k (shift (k*x.toNat) s)) := by
  rcases s with ⟨y,z,w⟩
  simp only [first,second,shift,plus_plus,Prod.mk.injEq,true_and,and_true]
  apply Fin.ext
  change (z.val + (w.val + k*((y.val+x.toNat)%N)))%N =
    (z.val + (k*x.toNat + (w.val + k*y.val)))%N
  rw [← Nat.add_assoc,← Nat.add_mod_mod (z.val+w.val),Nat.mul_mod_mod,Nat.add_mod_mod,
      Nat.mul_add]
  congr 1
  omega

theorem loop_eq (x : Bool) (k : Nat) (s : Job N) :
    loop x k s = shift (k*x.toNat) s := by
  rw [loop,two_orders]
  simp [first,second,unfirst,unsecond,minus_plus]

def repeatLoop (x : Bool) (k : Nat) (s : Job N) : Nat → Job N
  | 0 => s
  | j+1 => loop x k (repeatLoop x k s j)

theorem displacement (x : Bool) (k : Nat) (s : Job N) (j : Nat) :
    repeatLoop x k s j = shift ((k*x.toNat)*j) s := by
  induction j with
  | zero => simp [repeatLoop, shift, plus_zero]
  | succ j ih =>
    rw [repeatLoop,loop_eq,ih]
    simp [shift,plus_plus,Nat.mul_succ]

theorem general_return (x : Bool) (k : Nat) (s : Job N) (j : Nat) :
    repeatLoop x k s j = s ↔ N ∣ (k*x.toNat)*j := by
  rcases s with ⟨y,z,w⟩
  simp [displacement,shift,plus_return]

/-- For modulus k*d, the zero sector consists of fixed words while the
one sector has exact period d. No search bound on j is needed. -/
theorem period {k d : Nat} (hk : 0 < k) (s : Job (k*d)) (j : Nat) :
    repeatLoop false k s j = s ∧ (repeatLoop true k s j = s ↔ d ∣ j) := by
  rw [general_return,general_return]
  simp only [Bool.toNat_false,Bool.toNat_true,Nat.mul_zero,Nat.zero_mul,Nat.mul_one,
    Nat.dvd_zero,true_and]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,Nat.mul_left_cancel hk (by rw [hz,Nat.mul_assoc])⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,by rw [hz,Nat.mul_assoc]⟩



theorem period_eq {k d : Nat} (hk : 0 < k) (hN : N = k*d) (s : Job N) (j : Nat) :
    repeatLoop false k s j = s ∧ (repeatLoop true k s j = s ↔ d ∣ j) := by
  subst N
  exact period hk s j

/-- At every positive depth the two explicit reversible laws agree on
the fixed-point test for each individual word, through r traversals.
At traversal r+1 every word in the one sector separates them. -/
theorem first_difference (r : Nat) (s : Job (width r 1 * width r 0)) :
    (∀ j, 1 ≤ j → j ≤ r → ∀ x,
      repeatLoop x (width r 0) s j = s ↔ repeatLoop x (width r 1) s j = s) ∧
    ¬(repeatLoop true (width r 0) s (r+1) = s ↔
      repeatLoop true (width r 1) s (r+1) = s) := by
  obtain ⟨a,b,c⟩ := next r 1 (by decide)
  obtain ⟨d,e,f⟩ := next r 0 (by decide)
  have odd (j) := period_eq (k := width r 0) (d := width r 1)
    (by omega) (Nat.mul_comm _ _) s j
  have even (j) := period_eq (k := width r 1) (d := width r 0)
    (by omega) rfl s j
  constructor
  · intro j lo hi x
    cases x with
    | false => exact iff_of_true (odd j).1 (even j).1
    | true =>
      rw [(odd j).2,(even j).2]
      constructor <;> intro dv <;> have := Nat.le_of_dvd lo dv <;> omega
  · rw [(odd _).2,(even _).2]
    intro same
    by_cases eq : width r 1 = r+1
    · have dv := same.mp (by rw [eq]; exact Nat.dvd_refl _)
      have := Nat.le_of_dvd (Nat.succ_pos r) dv
      omega
    · have z : width r 0 = r+1 := by omega
      have dv := same.mpr (by rw [z]; exact Nat.dvd_refl _)
      have := Nat.le_of_dvd (Nat.succ_pos r) dv
      omega

end JobLoops
