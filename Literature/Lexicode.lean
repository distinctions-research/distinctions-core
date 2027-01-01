import Std

/-!
# A proof of Jørgensen's Conjecture 4.15 on the greedy lexicode

See S. F. Jørgensen, On the clique covering numbers of Johnson graphs,
arXiv:2502.15019v1, Conjecture 4.15, and Distinctions, Identifying
collective exchange costs, §§6–6.1. The conclusion is `jorgensen_4_15`.
The proof includes the descent to a zero of Welter's function. No
game-theoretic fact is assumed.

* `earlier_iff` expresses adjacency and precedence in the usual labels.
* `greedy_rule` and `greedy_unique` justify the first-fit definition.
* `greedy_iff` identifies the greedy code with the zero class.
* `intersect` and `classSize_catalan` hold for every correction mask.


Positions are labelled by words in least significant bit first order.
A subset is its binary decision tree, branching first on bit zero.
Thus the leaves below a node at depth d are one residue class modulo 2^d.

The proofs below use the bit form of the pair correction. In bit d it counts
the pairs in the same residue class modulo 2^d. This is the d-th bit of
the XOR of the masks 2^(1 + v₂(x-y)) - 1 over the unordered pairs.
-/

namespace Lexicode

inductive Word : Nat → Type
  | nil : Word 0
  | cons {p} : Bool → Word p → Word (p+1)
  deriving DecidableEq, Repr

inductive Board : Nat → Type
  | leaf : Bool → Board 0
  | node {p} : Board p → Board p → Board (p+1)
  deriving DecidableEq, Repr

variable {p : Nat}

def bit (n : Nat) : Bool := decide (n % 2 = 1)

theorem bit_add (n m : Nat) : bit (n + m) = (bit n ^^ bit m) := by
  unfold bit
  by_cases h : n % 2 = 1 <;> by_cases h' : m % 2 = 1 <;> simp [h,h'] <;> omega

def Word.const : (p : Nat) → Bool → Word p
  | 0, _ => .nil
  | n+1, b => .cons b (const n b)

def Word.xor : {p : Nat} → Word p → Word p → Word p
  | 0, .nil, .nil => .nil
  | _+1, .cons a x, .cons b y => .cons (a ^^ b) (xor x y)

theorem Word.xor_assoc (x y z : Word p) :
    (x.xor y).xor z = x.xor (y.xor z) := by
  induction x with
  | nil => cases y; cases z; rfl
  | cons a x ih => cases y; cases z; simp [xor, Bool.xor_assoc, ih]

theorem Word.xor_comm (x y : Word p) : x.xor y = y.xor x := by
  induction x with
  | nil => cases y; rfl
  | cons a x ih => cases y; simp [xor, Bool.xor_comm, ih]

theorem Word.xor_right_cancel (x y : Word p) : (x.xor y).xor y = x := by
  induction x with
  | nil => cases y; rfl
  | cons a x ih => cases y; simp [xor, Bool.xor_assoc, ih]

theorem Word.xor_inj (x y z : Word p) : x.xor z = y.xor z ↔ x = y := by
  constructor
  · intro h
    simpa only [Word.xor_right_cancel] using congrArg (fun w => w.xor z) h
  · rintro rfl; rfl

def Board.size : {p : Nat} → Board p → Nat
  | 0, .leaf b => if b then 1 else 0
  | _+1, .node s t => s.size + t.size

def Board.atWord : {p : Nat} → Board p → Word p → Bool
  | 0, .leaf b, .nil => b
  | _+1, .node s t, .cons b x => if b then t.atWord x else s.atWord x

def Board.Disjoint (s t : Board p) : Prop :=
  ∀ w, ¬ (s.atWord w = true ∧ t.atWord w = true)

theorem Board.disjoint_node {s t u v : Board p} :
    (node s t).Disjoint (node u v) ↔ s.Disjoint u ∧ t.Disjoint v := by
  constructor
  · exact fun h => ⟨fun w => h (.cons false w), fun w => h (.cons true w)⟩
  · rintro ⟨h,g⟩ w
    cases w with
    | cons b x => cases b; exact h x; exact g x

theorem Board.size_add_le {s t : Board p} (hd : s.Disjoint t) :
    s.size + t.size ≤ 2^p := by
  induction s with
  | leaf a =>
    cases t with
    | leaf b =>
      have h := hd .nil
      cases a <;> cases b <;> simp_all [size, atWord]
  | @node n s r ih jh =>
    cases t with
    | node u v =>
      obtain ⟨h,g⟩ := disjoint_node.mp hd
      have := ih h
      have := jh g
      simp only [size, Nat.pow_succ]
      omega

/-- Parity of the number of unordered pairs on n labels. -/
def pairs (n : Nat) : Bool := bit (n / 2)

theorem pairs_formula (n : Nat) : pairs n = bit (n * (n - 1) / 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (n+1)*n = n*(n-1)+2*n := by
      cases n with
      | zero => rfl
      | succ n =>
        simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.mul_one,
          Nat.one_mul, Nat.two_mul]
        omega
    rw [Nat.add_sub_cancel, h, Nat.add_comm _ (2*n), Nat.mul_add_div (by decide : 0 < 2),
      bit_add, ← ih]
    unfold pairs bit
    by_cases hn : n % 2 = 1 <;> by_cases hh : n / 2 % 2 = 1 <;>
      simp [hn,hh] <;> omega

/-- The optional correction at a bit counts all pairs below the current node. -/
def color : {p : Nat} → Word p → Board p → Word p
  | 0, .nil, _ => .nil
  | _+1, .cons b m, .node s t =>
    .cons (bit t.size ^^ (b && pairs (s.size + t.size))) ((color m s).xor (color m t))

def welter (s : Board p) : Word p := color (.const p true) s

/-! ## Complement pairs and pairs with two vacant labels -/

private theorem pair_split {s t q : Nat} (h : s + t = q * 2) :
    (pairs s ^^ pairs t) = (bit q ^^ bit s) := by
  unfold pairs
  rw [← bit_add, ← bit_add]
  have hq : q + s = s / 2 + t / 2 + 2 * (s / 2 + s%2) := by
    by_cases hs : s%2 = 0 <;> by_cases ht : t%2 = 0 <;> omega
  rw [hq, bit_add _ (2 * (s / 2 + s%2))]
  have he : bit (2 * (s / 2 + s%2)) = false := by unfold bit; simp
  rw [he, Bool.xor_false]

private def maskBit : {p : Nat} → Word p → Bool → Word p
  | 0, .nil, _ => .nil
  | _+1, .cons b m, d => .cons (b && d) (maskBit m d)

/-- Full subtrees contribute the parity of half the leaves to the raw bit
and to the pair correction. Below the first bit, identical terms cancel. -/
private def baseline : {p : Nat} → Word p → Bool → Word p
  | 0, .nil, _ => .nil
  | n+1, .cons b m, d =>
    .cons (bit (2^n) ^^ (b && (bit (2^n) ^^ d))) (maskBit m d)

private theorem maskBit_xor (m : Word p) (d e : Bool) :
    (maskBit m d).xor (maskBit m e) = maskBit m (d ^^ e) := by
  induction m with
  | nil => rfl
  | cons b m ih => simp [maskBit, Word.xor, Bool.and_xor_distrib_left, ih]

private theorem baseline_xor (m : Word p) (d e : Bool) :
    (baseline m d).xor (baseline m e) = maskBit m (d ^^ e) := by
  cases m with
  | nil => rfl
  | @cons n b m =>
    simp only [baseline, Word.xor, maskBit, maskBit_xor, Word.cons.injEq, and_true]
    cases bit (2^n) <;> cases b <;> cases d <;> cases e <;> decide

private theorem combine_bits (a b c d e : Bool) :
    (a ^^ (e && c) ^^ (b ^^ (e && d))) = (a ^^ b ^^ (e && (c ^^ d))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

private theorem full {s t : Board p} (m : Word p) (hd : s.Disjoint t)
    (h : s.size + t.size = 2^p) :
    (color m s).xor (color m t) = baseline m (bit s.size) := by
  induction m with
  | nil => cases s; cases t; rfl
  | @cons n b m ih =>
    cases s with
    | node a c =>
      cases t with
      | node u v =>
        obtain ⟨hl,hr⟩ := Board.disjoint_node.mp hd
        have h₁ := Board.size_add_le hl
        have h₂ := Board.size_add_le hr
        simp only [Board.size, Nat.pow_succ] at h
        have h₃ : a.size + u.size = 2^n := by omega
        have h₄ : c.size + v.size = 2^n := by omega
        have hh := pair_split (s := a.size+c.size) (t := u.size+v.size) h
        simp only [color, Word.xor, baseline, Board.size, Word.cons.injEq]
        constructor
        · rw [combine_bits, ← bit_add, h₄, hh]
        · rw [Word.xor_assoc, ← Word.xor_assoc (color m c), Word.xor_comm (color m c),
              Word.xor_assoc (color m u), ← Word.xor_assoc, ih hl h₃, ih hr h₄,
              baseline_xor, bit_add]

private theorem missing_two {s t : Board p} (m : Word p) (hd : s.Disjoint t)
    (h : s.size + t.size + 2 = 2^p) :
    (color m s).xor (color m t) ≠ baseline m (bit s.size ^^ true) := by
  induction m with
  | nil => simp only [Nat.pow_zero] at h; omega
  | @cons n b m ih =>
    cases s with
    | node a c =>
      cases t with
      | node u v =>
        obtain ⟨hl,hr⟩ := Board.disjoint_node.mp hd
        have h₁ := Board.size_add_le hl
        have h₂ := Board.size_add_le hr
        simp only [Board.size, Nat.pow_succ] at h
        have hh := pair_split (s := a.size+c.size) (t := u.size+v.size)
          (q := 2^n - 1) (by omega)
        have hq : bit (2^n - 1) = (bit (2^n) ^^ true) := by
          have he : 2^n = (2^n - 1) + 1 := by omega
          conv => rhs; lhs; rw [he, bit_add]
          cases bit (2^n-1) <;> rfl
        rw [hq, Bool.xor_right_comm, Bool.xor_assoc] at hh
        intro heq
        simp only [color, Word.xor, baseline, Board.size, Word.cons.injEq] at heq
        obtain ⟨hbit,htail⟩ := heq
        rw [combine_bits, ← bit_add, hh, Bool.xor_left_inj] at hbit
        rw [Word.xor_assoc, ← Word.xor_assoc (color m c), Word.xor_comm (color m c),
            Word.xor_assoc (color m u), ← Word.xor_assoc, bit_add] at htail
        unfold bit at hbit
        simp only [decide_eq_decide] at hbit
        by_cases hright : c.size + v.size = 2^n
        · have hleft : a.size + u.size + 2 = 2^n := by omega
          rw [full m hr hright, Bool.xor_right_comm, ← baseline_xor, Word.xor_inj] at htail
          exact ih hl hleft htail
        · have hleft : a.size + u.size = 2^n := by omega
          have hright' : c.size + v.size + 2 = 2^n := by omega
          rw [full m hl hleft, Bool.xor_assoc, ← baseline_xor,
              Word.xor_comm (baseline m (bit a.size)),
              Word.xor_comm (baseline m (bit a.size)), Word.xor_inj] at htail
          exact ih hr hright' htail

private theorem maskBit_false (m : Word p) : maskBit m false = .const p false := by
  induction m with
  | nil => rfl
  | cons b m ih => simp [maskBit, Word.const, ih]

theorem Word.xor_self (x : Word p) : x.xor x = .const p false := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [xor, const, ih]

/-- The middle-layer parameter k, ranging over all powers of two above one. -/
def k (n : Nat) := 2^(n+1)

theorem k_pos (n : Nat) : 1 < k n := by
  unfold k
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos n
  omega

theorem k_even (n : Nat) : bit (k n) = false := by
  simp [k, Nat.pow_succ, bit]

theorem width_odd (n : Nat) : bit (k n - 1) = true := by
  have h := k_pos n
  have g := k_even n
  unfold bit at *
  simp at *
  omega

/-- Any two members of a color class on the (k-1)-layer share a label. -/
theorem intersect (n : Nat) (m : Word (n+2)) {s t : Board (n+2)}
    (hs : s.size = k n - 1) (ht : t.size = k n - 1)
    (he : color m s = color m t) :
    ∃ w, s.atWord w = true ∧ t.atWord w = true := by
  apply Classical.byContradiction
  intro h
  have hd : s.Disjoint t := fun w hw => h ⟨w,hw⟩
  have hsize : s.size + t.size + 2 = 2^(n+2) := by
    rw [hs, ht, Nat.pow_succ]
    have := k_pos n
    unfold k at *
    omega
  apply missing_two m hd hsize
  rw [he, Word.xor_self, hs, width_odd]
  cases m with
  | cons b m =>
    have h₀ : bit (2^(n+1)) = false := k_even n
    simp only [baseline, h₀, Bool.xor_self, Bool.xor_false, Bool.and_false,
      maskBit_false, Word.const]

/-! ## Translation by XOR -/

def Board.translate : {p : Nat} → Board p → Word p → Board p
  | 0, s, .nil => s
  | _+1, .node s t, .cons b x =>
    if b then .node (t.translate x) (s.translate x)
    else .node (s.translate x) (t.translate x)

theorem Board.atWord_translate (s : Board p) (x w : Word p) :
    (s.translate x).atWord w = s.atWord (w.xor x) := by
  induction s with
  | leaf a => cases w; cases x; rfl
  | node s t ih jh =>
    cases x with
    | cons b x =>
      cases w with
      | cons d w =>
        cases b <;> cases d <;> simp [translate, Word.xor, atWord, ih, jh]

theorem Board.size_translate (s : Board p) (x : Word p) :
    (s.translate x).size = s.size := by
  induction s with
  | leaf a => cases x; rfl
  | node s t ih jh =>
    cases x with
    | cons b x =>
      cases b <;> simp [translate, size, ih, jh, Nat.add_comm]

private theorem translate_helper (u v x : Word p) (a b : Bool) :
    (if a then u.xor x else u).xor (if b then v.xor x else v) =
      (if a ^^ b then (u.xor v).xor x else u.xor v) := by
  cases a <;> cases b <;> simp
  · rw [Word.xor_assoc]
  · rw [Word.xor_assoc, Word.xor_comm x, ← Word.xor_assoc]
  · rw [← Word.xor_assoc, Word.xor_assoc u x, Word.xor_comm x,
        ← Word.xor_assoc, Word.xor_right_cancel]

theorem color_translate (m x : Word p) (s : Board p) :
    color m (s.translate x) =
      if bit s.size then (color m s).xor x else color m s := by
  induction s with
  | leaf a => cases x; cases m; simp [color, Board.translate, Word.xor]
  | node s t ih jh =>
    cases m with
    | cons e m =>
      cases x with
      | cons b x =>
        cases b
        · simp only [Board.translate, Bool.false_eq_true, ↓reduceIte, color, Board.size,
            Board.size_translate, ih, jh, translate_helper, bit_add]
          cases bit s.size <;> cases bit t.size <;> simp [Word.xor]
        · simp only [Board.translate, ↓reduceIte, color, Board.size, Board.size_translate,
            Nat.add_comm t.size s.size, Word.xor_comm (color m (t.translate x)),
            ih, jh, translate_helper, bit_add]
          cases bit s.size <;> cases bit t.size <;> simp [Word.xor, Word.xor_comm (color m t)]

/-! ## Exact enumeration

The two finite sums below use the canonical product decompositions, so
they visit every board and every word once. The singleton identities
record this multiplicity explicitly. -/

def boards : (p : Nat) → (Board p → Nat) → Nat
  | 0, f => f (.leaf false) + f (.leaf true)
  | n+1, f => boards n (fun s => boards n (fun t => f (.node s t)))

def words : (p : Nat) → (Word p → Nat) → Nat
  | 0, f => f .nil
  | n+1, f => words n (fun x => f (.cons false x)) +
                words n (fun x => f (.cons true x))

theorem boards_add (f g : Board p → Nat) :
    boards p (fun s => f s + g s) = boards p f + boards p g := by
  induction p with
  | zero => simp only [boards]; omega
  | succ n ih => simp only [boards, ih]

theorem boards_zero (p : Nat) : boards p (fun _ => 0) = 0 := by
  induction p with
  | zero => rfl
  | succ n ih => simp only [boards, ih]

theorem boards_singleton (s : Board p) :
    boards p (fun t => if t = s then 1 else 0) = 1 := by
  induction s with
  | leaf b => cases b <;> rfl
  | @node n a b ih jh =>
    rw [boards]
    have h (t : Board n) :
        boards n (fun u => if Board.node t u = Board.node a b then 1 else 0) =
          if t = a then 1 else 0 := by
      by_cases h : t = a
      · simpa [h]
      · simp [h, boards_zero]
    simp only [h, ih]

private theorem boards_comm {n m : Nat} (f : Board n → Board m → Nat) :
    boards n (fun s => boards m (f s)) =
    boards m (fun t => boards n (fun s => f s t)) := by
  induction n with
  | zero => simp only [boards, boards_add]
  | succ n ih =>
    rw [boards]
    have h (a : Board n) :
        boards n (fun b => boards m (f (.node a b))) =
        boards m (fun t => boards n (fun b => f (.node a b) t)) :=
      ih (fun b t => f (.node a b) t)
    simp only [h]
    exact ih (fun a t => boards n (fun b => f (.node a b) t))

theorem boards_translate (x : Word p) (f : Board p → Nat) :
    boards p (fun s => f (s.translate x)) = boards p f := by
  induction x with
  | nil => rfl
  | @cons n b x ih =>
    cases b
    · simp only [boards, Board.translate, Bool.false_eq_true, ↓reduceIte]
      have h (s : Board n) :
          boards n (fun t => f (.node (s.translate x) (t.translate x))) =
          boards n (fun t => f (.node (s.translate x) t)) :=
        ih (fun t => f (.node (s.translate x) t))
      simp only [h]
      exact ih (fun s => boards n (fun t => f (.node s t)))
    · simp only [boards, Board.translate, ↓reduceIte]
      have h (s : Board n) :
          boards n (fun t => f (.node (t.translate x) (s.translate x))) =
          boards n (fun t => f (.node t (s.translate x))) :=
        ih (fun t => f (.node t (s.translate x)))
      simp only [h]
      exact (ih (fun s => boards n (fun t => f (.node t s)))).trans
        (boards_comm (fun s t => f (.node t s)))

theorem words_const (p z : Nat) : words p (fun _ => z) = 2^p * z := by
  induction p with
  | zero => simp [words]
  | succ n ih =>
    rw [words, ih, Nat.pow_succ, Nat.mul_assoc, Nat.two_mul, Nat.mul_add]

theorem words_singleton (x : Word p) :
    words p (fun y => if x = y then 1 else 0) = 1 := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp [words, ih, words_const]

private theorem sum_comm {n m : Nat} (f : Word n → Board m → Nat) :
    words n (fun w => boards m (f w)) =
      boards m (fun s => words n (fun w => f w s)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [words, boards_add]
    rw [ih (fun w => f (.cons false w)), ih (fun w => f (.cons true w))]

/-- The number of boards of size r in one prescribed color class. -/
def classSize (r : Nat) (m x : Word p) : Nat :=
  boards p (fun s => if s.size = r then if color m s = x then 1 else 0 else 0)

/-- Translation acts transitively on colors in any odd layer. -/
theorem balanced {r : Nat} (h : bit r = true) (m x y : Word p) :
    classSize r m x = classSize r m y := by
  unfold classSize
  rw [← boards_translate (y.xor x) (fun s => if s.size = r then
    if color m s = x then 1 else 0 else 0)]
  apply congrArg (boards p)
  funext s
  by_cases hs : s.size = r
  · have hiff : (color m s).xor (y.xor x) = x ↔ color m s = y := by
      rw [← Word.xor_assoc]
      have e : (y.xor y).xor x = x := by
        rw [Word.xor_comm (y.xor y), ← Word.xor_assoc, Word.xor_right_cancel]
      constructor
      · intro h'
        exact (Word.xor_inj _ _ y).mp ((Word.xor_inj _ _ x).mp (h'.trans e.symm))
      · intro h'
        rw [h', e]
    simp [Board.size_translate, hs, color_translate, h, hiff]
  · simp [Board.size_translate, hs]

private theorem total_classSize {r : Nat} (h : bit r = true) (m x : Word p) :
    2^p * classSize r m x =
      boards p (fun s => if s.size = r then 1 else 0) := by
  rw [← words_const]
  have he : (fun _ : Word p => classSize r m x) = (fun y => classSize r m y) :=
    funext (fun y => balanced h m x y)
  rw [he]
  unfold classSize
  rw [sum_comm (fun (y : Word p) (s : Board p) =>
    if s.size = r then if color m s = y then 1 else 0 else 0)]
  apply congrArg (boards p)
  funext s
  by_cases hs : s.size = r
  · simp [hs, words_singleton]
  · simp [hs, words_const]

/-! ## The binomial and Catalan counts -/

/-- Sum a function of the number of selected positions in an n-bit choice. -/
private def subsets : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | n+1, f => subsets n f + subsets n (fun i => f (i+1))

private theorem subsets_add (n m : Nat) (f : Nat → Nat) :
    subsets (n+m) f = subsets n (fun i => subsets m (fun j => f (j + i))) := by
  induction n generalizing f with
  | zero => simp [subsets]
  | succ n ih =>
    rw [Nat.succ_add, subsets, subsets, ih, ih]
    simp only [Nat.add_assoc]

private theorem size_sum (p : Nat) (f : Nat → Nat) :
    boards p (fun s => f s.size) = subsets (2^p) f := by
  induction p generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [boards, Nat.pow_succ, Nat.mul_two, subsets_add]
    have he (s : Board n) : boards n (fun t => f (s.size + t.size)) =
        subsets (2^n) (fun j => f (j + s.size)) := by
      rw [ih (fun j => f (s.size + j))]
      simp only [Nat.add_comm s.size]
    simp only [Board.size, he]
    exact ih (fun i => subsets (2^n) (fun j => f (j + i)))

/-- Binomial coefficients defined by Pascal's triangle. -/
def choose : Nat → Nat → Nat
  | 0, r => if r = 0 then 1 else 0
  | n+1, 0 => choose n 0
  | n+1, r+1 => choose n (r+1) + choose n r

private theorem subsets_zero (n : Nat) : subsets n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [subsets, ih]

private theorem subsets_choose (n r : Nat) :
    subsets n (fun i => if i = r then 1 else 0) = choose n r := by
  induction n generalizing r with
  | zero => simp [subsets, choose, eq_comm]
  | succ n ih =>
    cases r with
    | zero => simp [subsets, choose, ih, subsets_zero]
    | succ r => simp only [subsets, choose, Nat.succ.injEq, ih]

theorem classSize_mul {r : Nat} (h : bit r = true) (m x : Word p) :
    2^p * classSize r m x = choose (2^p) r := by
  rw [total_classSize h, size_sum p (fun i => if i = r then 1 else 0), subsets_choose]

theorem choose_adjacent (n r : Nat) :
    (r+1) * choose n (r+1) + r * choose n r = n * choose n r := by
  induction n generalizing r with
  | zero =>
    cases r <;> simp [choose]
  | succ n ih =>
    cases r with
    | zero =>
      have h := ih 0
      simp only [choose, Nat.add_mul, Nat.zero_mul, Nat.one_mul] at *
      omega
    | succ r =>
      have h := ih (r+1)
      have g := ih r
      simp only [choose, Nat.add_mul, Nat.mul_add, Nat.one_mul] at *
      omega

/-- The k-th Catalan number. -/
def catalan (k : Nat) := choose (2*k) k / (k+1)

/-- Twice the size of each color class is C_k. No divisibility premise. -/
theorem classSize_catalan (n : Nat) (m x : Word (n+2)) :
    2 * classSize (k n - 1) m x = catalan (k n) := by
  have h := classSize_mul (width_odd n) m x
  have hw : 2^(n+2) = 2*k n := by rw [Nat.pow_succ, Nat.mul_comm]; rfl
  rw [hw] at h
  have hk := k_pos n
  have hc := choose_adjacent (2*k n) (k n - 1)
  have hs : k n - 1 + 1 = k n := by omega
  rw [hs] at hc
  have he : k n * choose (2*k n) (k n) =
      (k n + 1) * choose (2*k n) (k n - 1) := by
    have heq : 2*k n = (k n - 1) + (k n + 1) := by omega
    have g := congrArg (fun i => i * choose (2*k n) (k n - 1)) heq
    dsimp at g
    rw [Nat.add_mul] at g
    omega
  rw [← h, Nat.mul_comm 2 (k n), Nat.mul_assoc,
    Nat.mul_left_comm (k n + 1) (k n)] at he
  have hfinal := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k n) he
  unfold catalan
  rw [Nat.mul_comm 2 (k n), hfinal, Nat.mul_div_cancel_left _ (by omega)]

/-! ## Downward moves and the greedy scan

Inserting label i in a blank leaf turns it on. At a node the low bit
selects the child and the other bits index the leaf of that child.
Two sets are earlier and later neighbors exactly when they are obtained
from the same board by inserting a smaller and a larger label.
-/

inductive Insert : {p : Nat} → Board p → Nat → Board p → Prop
  | here : Insert (.leaf false) 0 (.leaf true)
  | left {n : Nat} {s t : Board n} {i : Nat} (u : Board n) :
      Insert s i t → Insert (.node s u) (2*i) (.node t u)
  | right {n : Nat} {s t : Board n} {i : Nat} (u : Board n) :
      Insert s i t → Insert (.node u s) (2*i+1) (.node u t)

def Earlier (s t : Board p) : Prop :=
  ∃ (base : Board p) (i j : Nat), Insert base i s ∧ Insert base j t ∧ i < j

theorem Insert.size {s t : Board p} {i : Nat} (h : Insert s i t) :
    t.size = s.size + 1 := by
  induction h with
  | here => rfl
  | left _ _ ih => simp only [Board.size]; omega
  | right _ _ ih => simp only [Board.size]; omega

def Board.weight : {p : Nat} → Board p → Nat
  | 0, _ => 0
  | _+1, .node s t => 2 * (s.weight + t.weight) + t.size

theorem Insert.weight {s t : Board p} {i : Nat} (h : Insert s i t) :
    t.weight = s.weight + i := by
  induction h with
  | here => rfl
  | left _ _ ih => simp only [Board.weight]; omega
  | right _ h ih =>
    have := h.size
    simp only [Board.weight]
    omega

theorem Earlier.size {s t : Board p} (h : Earlier s t) : s.size = t.size := by
  obtain ⟨_,_,_,a,b,_⟩ := h
  rw [a.size, b.size]

theorem Earlier.weight {s t : Board p} (h : Earlier s t) : s.weight < t.weight := by
  obtain ⟨_,_,_,a,b,_⟩ := h
  rw [a.weight, b.weight]
  omega

theorem welter_node (s t : Board p) :
    welter (.node s t) = Word.cons (bit t.size ^^ pairs (s.size + t.size))
      ((welter s).xor (welter t)) := by
  simp [welter, color, Word.const]

private def change (s t : Board p) := (welter s).xor (welter t)

private theorem pair_step (n : Nat) : (pairs n ^^ pairs (n+1)) = bit n := by
  unfold pairs bit
  by_cases h : n % 2 = 1 <;> by_cases h' : n / 2 % 2 = 1 <;>
    by_cases h'' : (n+1) / 2 % 2 = 1 <;> simp [h,h',h''] <;> omega

private theorem xor_four (a b c d : Word p) :
    (a.xor b).xor (c.xor d) = (a.xor c).xor (b.xor d) := by
  rw [Word.xor_assoc, ← Word.xor_assoc b, Word.xor_comm b, Word.xor_assoc c,
    ← Word.xor_assoc]

private theorem xor_drop (a b t : Word p) : (a.xor t).xor (b.xor t) = a.xor b := by
  rw [← Word.xor_assoc, Word.xor_assoc a, Word.xor_comm t, ← Word.xor_assoc,
    Word.xor_right_cancel]

private theorem mix (a b c d : Bool) : (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private def graft (b : Bool) (s u : Board p) : Board (p+1) :=
  if b then .node u s else .node s u

private theorem insert_graft {s t : Board p} {i : Nat} (b : Bool) (u : Board p)
    (h : Insert s i t) :
    Insert (graft b s u) (2*i+b.toNat) (graft b t u) := by
  cases b
  · exact Insert.left u h
  · exact Insert.right u h

private theorem change_graft {s t : Board p} {i : Nat} (b : Bool) (u : Board p)
    (h : Insert s i t) :
    change (graft b s u) (graft b t u) =
      .cons (b ^^ bit (graft b s u).size) (change s t) := by
  cases b
  · simp only [graft, Bool.false_eq_true, ↓reduceIte, change, welter_node, Word.xor,
      Board.size, h.size, Nat.add_right_comm s.size 1, xor_drop]
    rw [mix, Bool.xor_self, Bool.false_xor, Bool.false_xor, pair_step]
  · simp only [graft, ↓reduceIte, change, welter_node, Word.xor, Board.size, h.size,
      ← Nat.add_assoc]
    rw [mix, bit_add s.size 1, ← Bool.xor_assoc (bit s.size), Bool.xor_self,
      Bool.false_xor, pair_step, Word.xor_comm (welter u), Word.xor_comm (welter u),
      xor_drop]
    rfl

/-- A single replacement always changes the Welter color. -/
theorem insert_unique {base s t : Board p} {i j : Nat}
    (h : Insert base i s) (g : Insert base j t) (e : welter s = welter t) : i = j := by
  induction h generalizing j with
  | here => cases g; rfl
  | left u f ih =>
    cases g with
    | left _ d =>
      rw [welter_node, welter_node] at e
      have he := (Word.cons.inj e).2
      rw [Word.xor_inj] at he
      rw [ih d he]
    | right _ d =>
      rw [welter_node, welter_node] at e
      have h := (Word.cons.inj e).1
      rw [f.size, d.size, Nat.add_right_comm _ 1, ← Nat.add_assoc, Bool.xor_left_inj] at h
      unfold bit at h
      simp only [decide_eq_decide] at h
      omega
  | right u f ih =>
    cases g with
    | right _ d =>
      rw [welter_node, welter_node] at e
      have he := (Word.cons.inj e).2
      rw [Word.xor_comm (welter u), Word.xor_comm (welter u), Word.xor_inj] at he
      rw [ih d he]
    | left _ d =>
      rw [welter_node, welter_node] at e
      have h := (Word.cons.inj e).1
      rw [f.size, d.size, Nat.add_right_comm _ 1, ← Nat.add_assoc, Bool.xor_left_inj] at h
      unfold bit at h
      simp only [decide_eq_decide] at h
      omega

/-! ## Which changes can be realized by a downward move?

Pairing two subboards is useful when the lowest bit that changes is
their branching bit. For a transfer between them, the parity of the
total population decides how to pair their children. The direction
of the transfer is compared in the original numeric order.
-/

private def blocked (s t : Board p) (l r : Nat) (d : Word p) : Prop :=
  ∀ {s' t' : Board p} {i j : Nat}, Insert s' i s → Insert t j t' →
    (change s' s).xor (change t t') = d → 2*i+l ≤ 2*j+r

private def stuck (s t : Board p) (d : Word p) : Prop :=
  blocked s t 0 1 d ∧ blocked t s 1 0 d

private def cross (s t : Board p) := bit (s.size + t.size) ^^ true

private theorem cross_comm (s t : Board p) : cross s t = cross t s := by
  simp [cross, Nat.add_comm]

private theorem descend {s t u v : Board p} {a b e : Bool} {d : Word p}
    {l r i j : Nat}
    (h : blocked (graft a s u) (graft b t v) l r (.cons e d))
    (he : e = (a ^^ b ^^ cross (graft a s u) (graft b t v)))
    (hord : ∀ x y : Nat, 2*(2*x+a.toNat)+l ≤ 2*(2*y+b.toNat)+r → 2*x+i ≤ 2*y+j) :
    blocked s t i j d := by
  intro s' t' x y f g hd
  apply hord
  apply h (insert_graft a u f) (insert_graft b v g)
  rw [change_graft a u f, change_graft b v g, Word.xor, hd, mix, he]
  have hm : cross (graft a s u) (graft b t v) =
      (bit (graft a s' u).size ^^ bit (graft b t v).size) := by
    unfold cross
    rw [(insert_graft a u f).size, Nat.add_right_comm _ 1, bit_add _ 1,
      bit_add, Bool.xor_assoc]
    rw [show bit 1 = true by rfl, Bool.xor_self, Bool.xor_false]
  rw [hm]

private theorem straight {a c u v : Board p} {e : Bool} {d : Word p}
    (h : stuck (.node a c) (.node u v) (.cons e d))
    (he : e = cross (.node a c) (.node u v)) :
    stuck a u d ∧ stuck c v d := by
  have he' := he.trans (cross_comm _ _)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · apply descend (a:=false) (b:=false) (u:=c) (v:=v) h.1
    · rw [Bool.xor_self, Bool.false_xor]; exact he
    · intro x y; simp; omega
  · apply descend (a:=false) (b:=false) (u:=v) (v:=c) h.2
    · rw [Bool.xor_self, Bool.false_xor]; exact he'
    · intro x y; simp; omega
  · apply descend (a:=true) (b:=true) (u:=a) (v:=u) h.1
    · rw [Bool.xor_self, Bool.false_xor]; exact he
    · intro x y; simp; omega
  · apply descend (a:=true) (b:=true) (u:=u) (v:=a) h.2
    · rw [Bool.xor_self, Bool.false_xor]; exact he'
    · intro x y; simp; omega

private theorem crossed {a c u v : Board p} {e : Bool} {d : Word p}
    (h : stuck (.node a c) (.node u v) (.cons e d))
    (he : e ≠ cross (.node a c) (.node u v)) :
    stuck a v d ∧ stuck u c d := by
  have he₁ : e = (true ^^ cross (.node a c) (.node u v)) := by
    cases e <;> cases eq : cross (.node a c) (.node u v) <;> simp_all
  have he₂ := he₁
  rw [cross_comm] at he₂
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · apply descend (a:=false) (b:=true) (u:=c) (v:=u) h.1
    · exact he₁
    · intro x y; simp; omega
  · apply descend (a:=true) (b:=false) (u:=u) (v:=c) h.2
    · exact he₂
    · intro x y; simp; omega
  · apply descend (a:=false) (b:=true) (u:=v) (v:=a) h.2
    · exact he₂
    · intro x y; simp; omega
  · apply descend (a:=true) (b:=false) (u:=a) (v:=v) h.1
    · exact he₁
    · intro x y; simp; omega

private theorem pair_add (a b : Nat) :
    pairs (a+b) = (pairs a ^^ pairs b ^^ (bit a && bit b)) := by
  unfold pairs
  have h : (a+b)/2 = (a/2+b/2) + (a%2)*(b%2) := by
    by_cases ha : a%2 = 0 <;> by_cases hb : b%2 = 0
    · rw [ha, Nat.zero_mul]; omega
    · rw [ha, Nat.zero_mul]; omega
    · rw [hb, Nat.mul_zero]; omega
    · rw [show a%2 = 1 by omega, show b%2 = 1 by omega]; omega
  rw [h, bit_add, bit_add]
  have he : bit ((a%2)*(b%2)) = (bit a && bit b) := by
    unfold bit
    have ha : a%2 = 0 ∨ a%2 = 1 := by omega
    have hb : b%2 = 0 ∨ b%2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha,hb] <;> decide
  rw [he]

private def low (s t : Board p) : Bool := bit t.size ^^ pairs (s.size+t.size)

/- With no further changed bit, the child conditions involve only the
two low bits of the four population counts. These constant-size Boolean
identities are reduced by the kernel. They are independent of board size. -/
private theorem bits_straight (a c u v a' c' u' v' : Bool) :
    (u ^^ (a' ^^ u' ^^ (a && u))) = false →
    (v ^^ (c' ^^ v' ^^ (c && v))) = false →
    (if (a ^^ c ^^ (u ^^ v) ^^ true) then
      (c ^^ (a' ^^ c' ^^ (a && c)) ^^ (v ^^ (u' ^^ v' ^^ (u && v))))
    else ((u ^^ v) ^^ ((a' ^^ c' ^^ (a && c)) ^^
      (u' ^^ v' ^^ (u && v)) ^^ ((a ^^ c) && (u ^^ v))))) = false := by
  revert a c u v a' c' u' v'
  decide +kernel

private theorem bits_crossed (a c u v a' c' u' v' : Bool) :
    (v ^^ (a' ^^ v' ^^ (a && v))) = false →
    (c ^^ (u' ^^ c' ^^ (u && c))) = false →
    (if (a ^^ c ^^ (u ^^ v)) then
      (c ^^ (a' ^^ c' ^^ (a && c)) ^^ (v ^^ (u' ^^ v' ^^ (u && v))))
    else ((u ^^ v) ^^ ((a' ^^ c' ^^ (a && c)) ^^
      (u' ^^ v' ^^ (u && v)) ^^ ((a ^^ c) && (u ^^ v))))) = false := by
  revert a c u v a' c' u' v'
  decide +kernel

private theorem final_bit {a c u v : Board p} {e : Bool}
    (h : stuck (.node a c) (.node u v) (.cons e (.const p false)))
    (ih : ∀ {s t : Board p}, stuck s t (.const p false) → low s t = false) :
    (if e then low a c ^^ low u v else low (.node a c) (.node u v)) = false := by
  by_cases he : e = cross (.node a c) (.node u v)
  · obtain ⟨h₁,h₂⟩ := straight h he
    have h₃ := ih h₁
    have h₄ := ih h₂
    rw [he]
    simp only [low, cross, Board.size, pair_add, bit_add] at h₃ h₄ ⊢
    exact bits_straight _ _ _ _ _ _ _ _ h₃ h₄
  · obtain ⟨h₁,h₂⟩ := crossed h he
    have h₃ := ih h₁
    have h₄ := ih h₂
    unfold cross at he
    have he' : e = bit ((a.node c).size + (u.node v).size) := by
      cases e <;> cases hm : bit ((a.node c).size + (u.node v).size) <;> simp_all
    rw [he']
    simp only [low, Board.size, pair_add, bit_add] at h₃ h₄ ⊢
    exact bits_crossed _ _ _ _ _ _ _ _ h₃ h₄

/-- The bit of w selected by the highest nonzero bit of d. -/
private def leading : {p : Nat} → Word p → Word p → Bool
  | 0, .nil, .nil => false
  | n+1, .cons a d, .cons b w =>
    if d = .const n false then a && b else leading d w

private theorem leading_xor (d s t : Word p) :
    leading d (s.xor t) = (leading d s ^^ leading d t) := by
  induction d with
  | nil => cases s; cases t; rfl
  | cons a d ih =>
    cases s; cases t
    simp only [Word.xor, leading]
    split
    · rw [Bool.and_xor_distrib_left]
    · exact ih _ _

private theorem leading_self (d : Word p) (h : d ≠ .const p false) :
    leading d d = true := by
  induction d with
  | nil => exact (h rfl).elim
  | cons a d ih =>
    simp only [leading]
    split
    · rename_i he
      cases a <;> simp_all [Word.const]
    · rename_i he; exact ih he

private theorem stuck_zero {s t : Board p} (h : stuck s t (.const p false)) :
    low s t = false := by
  induction p with
  | zero =>
    cases s with
    | leaf a =>
      cases t with
      | leaf b =>
        cases a <;> cases b
        · rfl
        · have he := h.2 Insert.here Insert.here rfl
          omega
        · rfl
        · rfl
  | succ n ih =>
    cases s with
    | node a c =>
      cases t with
      | node u v =>
        exact final_bit (e:=false) h (fun g => ih g)

private theorem stuck_nonzero {s t : Board p} {d : Word p}
    (h : stuck s t d) (hd : d ≠ .const p false) :
    leading d (change s t) = false := by
  induction d with
  | nil => exact (hd rfl).elim
  | @cons n e d ih =>
    cases s with
    | node a c =>
      cases t with
      | node u v =>
        unfold change
        rw [welter_node, welter_node, Word.xor, leading]
        split
        · rename_i he
          subst d
          cases e
          · rfl
          · exact final_bit h (fun g => stuck_zero g)
        · rename_i he
          by_cases hpair : e = cross (.node a c) (.node u v)
          · obtain ⟨h₁,h₂⟩ := straight h hpair
            erw [xor_four, leading_xor, ih h₁ he, ih h₂ he]; rfl
          · obtain ⟨h₁,h₂⟩ := crossed h hpair
            erw [Word.xor_comm (welter u), xor_four, Word.xor_comm (welter c),
              leading_xor, ih h₁ he, ih h₂ he]; rfl

private def stable (s : Board p) (d : Word p) : Prop :=
  ∀ {base t : Board p} {i j : Nat}, Insert base i s → Insert base j t →
    change s t = d → i ≤ j

private theorem same_half {s t : Board p} {d : Word p}
    (h : stable (.node s t) (.cons false d)) : stable s d ∧ stable t d := by
  constructor
  · intro z y i j f g he
    have h₂ : change (.node s t) (.node y t) = .cons false d := by
      unfold change at *
      rw [welter_node, welter_node, Word.xor, f.size, g.size,
          Bool.xor_self, xor_drop, he]
    have := h (Insert.left t f) (Insert.left t g) h₂
    omega
  · intro z y i j f g he
    have h₂ : change (.node s t) (.node s y) = .cons false d := by
      unfold change at *
      rw [welter_node, welter_node, Word.xor, f.size, g.size, Bool.xor_self,
          Word.xor_comm (welter s), Word.xor_comm (welter s), xor_drop, he]
    have := h (Insert.right s f) (Insert.right s g) h₂
    omega

private theorem transfer {s t a b : Board p} {i j : Nat}
    (f : Insert a i s) (g : Insert t j b) :
    change (.node s t) (.node a b) = .cons true ((change a s).xor (change t b)) := by
  unfold change
  rw [welter_node, welter_node, Word.xor, f.size, g.size, Nat.add_right_comm a.size 1,
      ← Nat.add_assoc, xor_four, Word.xor_comm (welter s), mix, Bool.xor_self,
      Bool.xor_false, bit_add t.size 1, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  rfl

private theorem other_half {s t : Board p} {d : Word p}
    (h : stable (.node s t) (.cons true d)) : stuck s t d := by
  constructor
  · intro a b i j f g he
    apply h (Insert.left t f) (Insert.right a g)
    rw [transfer f g, he]
  · intro a b i j f g he
    apply h (Insert.right s f) (Insert.left a g)
    have hf := transfer g f
    unfold change at hf he ⊢
    rw [Word.xor_comm, hf, Word.xor_comm ((welter s).xor (welter b)), he]

/- If no downward move changes the color by d, then the highest set
bit of d is absent from the current color. When the bottom bit changes,
use the transfer lemma. Otherwise a move within either half suffices. -/
private theorem stable_leading {s : Board p} {d : Word p} (h : stable s d)
    (hd : d ≠ .const p false) : leading d (welter s) = false := by
  induction d with
  | nil => exact (hd rfl).elim
  | @cons n b d ih =>
    cases s with
    | node s t =>
      rw [welter_node, leading]
      cases b
      · have hn : d ≠ .const n false := fun he => hd (by rw [he]; rfl)
        have h₁ := same_half h
        rw [if_neg hn, leading_xor, ih h₁.1 hn, ih h₁.2 hn]
        rfl
      · have h₁ := other_half h
        split
        · rename_i he
          subst d
          exact stuck_zero h₁
        · rename_i he
          exact stuck_nonzero h₁ he

/-- Every nonzero Welter position has a legal move to a zero.
The proof uses no external Sprague–Grundy theorem. -/
theorem earlier_zero {s : Board p} (h : welter s ≠ .const p false) :
    ∃ t, Earlier t s ∧ welter t = .const p false := by
  apply Classical.byContradiction
  intro hn
  have hstable : stable s (welter s) := by
    intro base t i j f g e
    apply Nat.le_of_not_lt
    intro hij
    apply hn
    refine ⟨t, ⟨base,j,i,g,f,hij⟩, ?_⟩
    unfold change at e
    rw [Word.xor_comm] at e
    have hh := congrArg (fun x => x.xor (welter s)) e
    simpa only [Word.xor_right_cancel, Word.xor_self] using hh
  have he := stable_leading hstable h
  rw [leading_self _ h] at he
  contradiction

theorem earlier_different {s t : Board p} (h : Earlier s t) : welter s ≠ welter t := by
  obtain ⟨_,_,_,a,b,lt⟩ := h
  exact fun e => (Nat.ne_of_lt lt) (insert_unique a b e)

/-! ## Greedy acceptance

Each board is accepted iff no earlier neighbor has been accepted.
Earlier lowers the sum of labels strictly, so the finite recursion
below never needs more than weight + 1 levels. -/

def scan : Nat → Board p → Prop
  | 0, _ => False
  | fuel+1, s => ¬ ∃ t, Earlier t s ∧ scan fuel t

def greedy (s : Board p) : Prop := scan (s.weight+1) s

theorem scan_iff {fuel : Nat} (s : Board p) (h : s.weight < fuel) :
    scan fuel s ↔ welter s = .const p false := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    rw [scan]
    constructor
    · intro hs
      apply Classical.byContradiction
      intro he
      obtain ⟨t, ht, heq⟩ := earlier_zero he
      have hw := ht.weight
      exact hs ⟨t, ht, (ih t (by omega)).mpr heq⟩
    · rintro he ⟨t, ht, hscan⟩
      have hw := ht.weight
      exact earlier_different ht (((ih t (by omega)).mp hscan).trans he.symm)

theorem greedy_iff (s : Board p) : greedy s ↔ welter s = .const p false :=
  scan_iff s (Nat.lt_succ_self _)

theorem greedy_rule (s : Board p) :
    greedy s ↔ ¬ ∃ t, Earlier t s ∧ greedy t := by
  simp only [greedy_iff]
  constructor
  · rintro h ⟨t, ht, he⟩
    exact earlier_different ht (he.trans h.symm)
  · intro h
    exact Classical.byContradiction (fun hn => h (earlier_zero hn))

/-- Any implementation following the first-fit rule selects the same boards. -/
theorem greedy_unique (keep : Board p → Prop)
    (rule : ∀ s, keep s ↔ ¬ ∃ t, Earlier t s ∧ keep t) (s : Board p) :
    keep s ↔ greedy s := by
  suffices ∀ fuel, ∀ t : Board p, t.weight < fuel → (keep t ↔ greedy t) from
    this _ s (Nat.lt_succ_self _)
  intro fuel
  induction fuel with
  | zero => intro t h; omega
  | succ n ih =>
    intro t h
    rw [rule, greedy_rule]
    apply not_congr
    apply exists_congr
    intro u
    exact and_congr_right (fun e => ih u (Nat.lt_of_lt_of_le e.weight (Nat.le_of_lt_succ h)))

/-! ## The board representation agrees with ordinary numbered positions -/

def Word.label : {p : Nat} → Word p → Nat
  | 0, .nil => 0
  | _+1, .cons b x => 2*x.label + b.toNat

theorem Word.label_lt (w : Word p) : w.label < 2^p := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [label, Nat.pow_succ]
    cases b <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega

theorem Word.label_injective {x y : Word p} (h : x.label = y.label) : x = y := by
  induction x with
  | nil => cases y; rfl
  | cons b x ih =>
    cases y with
    | cons c y =>
      cases b <;> cases c <;> simp only [label, Bool.toNat_false, Bool.toNat_true] at h
      · rw [ih (y:=y) (by omega)]
      · omega
      · omega
      · rw [ih (y:=y) (by omega)]

theorem Word.label_surjective (i : Nat) (hi : i < 2^p) :
    ∃ w : Word p, w.label = i := by
  induction p generalizing i with
  | zero =>
    refine ⟨.nil, ?_⟩
    simp only [Nat.pow_zero] at hi
    rw [label]
    omega
  | succ n ih =>
    rw [Nat.pow_succ] at hi
    obtain ⟨x,hx⟩ := ih (i/2) (by omega)
    refine ⟨.cons (bit i) x, ?_⟩
    rw [label, hx]
    unfold bit
    by_cases h : i%2 = 1 <;> simp [h] <;> omega

def Board.ofFn : (p : Nat) → (Word p → Bool) → Board p
  | 0, f => .leaf (f .nil)
  | n+1, f => .node (ofFn n (fun x => f (.cons false x)))
      (ofFn n (fun x => f (.cons true x)))

theorem Board.atWord_ofFn (f : Word p → Bool) (x : Word p) :
    (ofFn p f).atWord x = f x := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp [ofFn, atWord, ih]

theorem Board.ext {s t : Board p} (h : ∀ w, s.atWord w = t.atWord w) : s = t := by
  induction s with
  | leaf b =>
    cases t
    exact congrArg Board.leaf (h .nil)
  | node s u ih jh =>
    cases t with
    | node a b =>
      have he : s = a := ih (fun w => h (.cons false w))
      have hf : u = b := jh (fun w => h (.cons true w))
      rw [he, hf]

def Added (s t : Board p) (x : Word p) : Prop :=
  s.atWord x = false ∧ t.atWord x = true ∧ ∀ y, y ≠ x → s.atWord y = t.atWord y

theorem Insert.added {s t : Board p} {i : Nat} (h : Insert s i t) :
    ∃ x : Word p, x.label = i ∧ Added s t x := by
  induction h with
  | here =>
    refine ⟨.nil,rfl,rfl,rfl,?_⟩
    intro y h
    cases y
    exact False.elim (h rfl)
  | left u f ih =>
    obtain ⟨x,rfl,a,b,c⟩ := ih
    refine ⟨.cons false x, rfl, a,b,?_⟩
    intro w hy; cases w; rename_i d y
    cases d
    · exact c y (fun he => hy (by rw [he]))
    · rfl
  | right u f ih =>
    obtain ⟨x,rfl,a,b,c⟩ := ih
    refine ⟨.cons true x, rfl, a,b,?_⟩
    intro w hy; cases w; rename_i d y
    cases d
    · rfl
    · exact c y (fun he => hy (by rw [he]))

theorem Added.insert {s t : Board p} {x : Word p} (h : Added s t x) :
    Insert s x.label t := by
  induction x with
  | nil =>
    cases s; cases t
    simp only [Added, Board.atWord] at h
    rw [h.1, h.2.1]
    exact Insert.here
  | cons b x ih =>
    cases s with
    | node s u =>
      cases t with
      | node t v =>
        obtain ⟨h₁,h₂,h₃⟩ := h
        cases b
        · have he : u = v := Board.ext (fun y => h₃ (.cons true y) (by simp))
          subst v
          exact Insert.left u (ih ⟨h₁,h₂,fun y hy => h₃ (.cons false y) (by simp [hy])⟩)
        · have he : s = t := Board.ext (fun y => h₃ (.cons false y) (by simp))
          subst t
          exact Insert.right s (ih ⟨h₁,h₂,fun y hy => h₃ (.cons true y) (by simp [hy])⟩)

/-- Earlier neighbors are precisely ordinary one-label replacements
in which the smaller label belongs only to the earlier set. -/
theorem earlier_iff {s t : Board p} :
    Earlier s t ↔ ∃ x y : Word p, x.label < y.label ∧
      s.atWord x = true ∧ t.atWord x = false ∧
      s.atWord y = false ∧ t.atWord y = true ∧
      ∀ z, z ≠ x → z ≠ y → s.atWord z = t.atWord z := by
  constructor
  · rintro ⟨base,i,j,h,g,lt⟩
    obtain ⟨x,rfl,a,b,c⟩ := h.added
    obtain ⟨y,rfl,d,e,f⟩ := g.added
    have hxy : x ≠ y := fun he => (Nat.ne_of_lt lt) (congrArg Word.label he)
    exact ⟨x,y,lt,b,(f x hxy).symm.trans a,(c y hxy.symm).symm.trans d,e,
      fun z hz hw => (c z hz).symm.trans (f z hw)⟩
  · rintro ⟨x,y,lt,a,b,c,d,e⟩
    have hxy : x ≠ y := fun he => (Nat.ne_of_lt lt) (congrArg Word.label he)
    let base := Board.ofFn p (fun z => if z = x then false else s.atWord z)
    refine ⟨base,x.label,y.label,Added.insert ?_,Added.insert ?_,lt⟩
    · exact ⟨by simp [base, Board.atWord_ofFn], a,
        fun z hz => by simp [base, Board.atWord_ofFn, hz]⟩
    · refine ⟨by simp [base, Board.atWord_ofFn, hxy.symm, c], d, ?_⟩
      intro z hz
      by_cases he : z = x
      · simp [he,base,Board.atWord_ofFn,b]
      · simp [he,base,Board.atWord_ofFn,e z he hz]

theorem size_eq_selected (s : Board p) :
    s.size = words p (fun x => if s.atWord x then 1 else 0) := by
  induction s with
  | leaf b => rfl
  | node s t ih jh =>
    simp only [Board.size, words, Board.atWord, Bool.false_eq_true, ↓reduceIte]
    rw [ih, jh]

/-! ## The Catalan lexicode -/

open Classical in
noncomputable def greedyCount (p r : Nat) : Nat :=
  boards p (fun s => if s.size = r then if greedy s then 1 else 0 else 0)

theorem greedyCount_eq (p r : Nat) :
    greedyCount p r = classSize r (.const p true) (.const p false) := by
  unfold greedyCount classSize
  apply congrArg (boards p)
  funext s
  simp [greedy_iff, welter]

/-- The greedy code on (k-1)-sets of 2k labels has half the Catalan number
of members and is intersecting, for every k = 2^(n+1), n ≥ 0. -/
theorem jorgensen_4_15 (n : Nat) :
    2 * greedyCount (n+2) (k n - 1) = catalan (k n) ∧
      ∀ s t : Board (n+2), s.size = k n - 1 → t.size = k n - 1 →
        greedy s → greedy t → ∃ w, s.atWord w = true ∧ t.atWord w = true := by
  constructor
  · rw [greedyCount_eq]
    exact classSize_catalan n _ _
  · intro s t hs ht gs gt
    exact intersect n (.const _ true) hs ht
      (((greedy_iff s).mp gs).trans ((greedy_iff t).mp gt).symm)

end Lexicode
