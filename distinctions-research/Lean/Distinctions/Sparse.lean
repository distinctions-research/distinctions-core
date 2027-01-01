module

public import Std

@[expose] public section

/-!
# Sparse Error Thresholds, sections 3–5

Local extremal arguments in the proof at dimension two. The cube result
takes neighbor agreement and opposite disagreement as hypotheses.
The slice argument takes two marked pairs already relabeled to positions
zero and one. The remaining lemmas bound agreements on the uniform grid.
-/
namespace Distinctions.Sparse

abbrev Four := Fin 4

def bit (b : Bool) : Nat := if b then 1 else 0

theorem bit_le (b : Bool) : bit b ≤ 1 := by cases b <;> decide

def count (a : Four → Bool) := bit (a 0) + bit (a 1) + bit (a 2) + bit (a 3)

theorem four_cases (i : Four) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i
  decide

theorem count_le (a : Four → Bool) : count a ≤ 4 := by
  unfold count
  have := bit_le (a 0)
  have := bit_le (a 1)
  have := bit_le (a 2)
  have := bit_le (a 3)
  omega

theorem count_full {a : Four → Bool} (h : count a = 4) : ∀ i, a i = true := by
  have aux : ∀ b c d e : Bool, bit b + bit c + bit d + bit e = 4 →
      b = true ∧ c = true ∧ d = true ∧ e = true := by decide
  obtain ⟨u,v,w,z⟩ := aux (a 0) (a 1) (a 2) (a 3) h
  intro i
  rcases four_cases i with rfl|rfl|rfl|rfl <;> assumption

/-- The cube is bipartite. Index each parity class by the four antipodal
pairs. The edge set is exactly the pairs with distinct indices. -/
def Star (e o : Four → Bool) :=
  (count e = 4 ∧ count o = 1) ∨ (count o = 4 ∧ count e = 1)

variable {A : Type}

/-- At least five survivors force exactly five, a star and its antipode.
The label alphabet can be arbitrary. -/
theorem cube (e o : Four → Bool) (v u : Four → A)
    (edge : ∀ i j, i ≠ j → e i = true → o j = true → v i = u j)
    (opp : ∀ i, e i = true → o i = true → v i ≠ u i)
    (many : 5 ≤ count e + count o) : count e + count o = 5 ∧ Star e o := by
  have common : ∃ i, e i = true ∧ o i = true := by
    apply Classical.byContradiction
    intro hn
    have b : ∀ i, bit (e i) + bit (o i) ≤ 1 := by
      intro i
      have h : ¬ (e i = true ∧ o i = true) := fun p => hn ⟨i,p⟩
      cases he : e i <;> cases ho : o i <;> simp_all [bit]
    have := b 0
    have := b 1
    have := b 2
    have := b 3
    unfold count at many
    omega
  obtain ⟨i,ei,oi⟩ := common
  have path (j k : Four) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (ej : e j = true) (ok : o k = true) : False :=
    opp i ei oi ((edge i k ik ei ok).trans
      ((edge j k jk ej ok).symm.trans (edge j i (Ne.symm ij) ej oi)))
  have aux : ∀ a b c d r s : Bool,
      ¬(a = true ∧ s = true) → ¬(a = true ∧ d = true) →
      ¬(b = true ∧ r = true) → ¬(b = true ∧ d = true) →
      ¬(c = true ∧ s = true) → ¬(c = true ∧ r = true) →
      3 ≤ bit a + bit b + bit c + bit r + bit s + bit d →
      (bit a + bit b + bit c = 3 ∧ bit r + bit s + bit d = 0) ∨
      (bit a + bit b + bit c = 0 ∧ bit r + bit s + bit d = 3) := by
    intro a b c d r s
    cases a <;> cases b <;> cases c <;> cases d <;> cases r <;> cases s <;> decide
  have run (j k l : Four) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
      (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
      (ce : count e = 1 + bit (e j) + bit (e k) + bit (e l))
      (co : count o = 1 + bit (o j) + bit (o k) + bit (o l)) :
      count e + count o = 5 ∧ Star e o := by
    have hv := aux (e j) (e k) (e l) (o l) (o j) (o k)
      (fun h => path j k ij ik jk h.1 h.2)
      (fun h => path j l ij il jl h.1 h.2)
      (fun h => path k j ik ij (Ne.symm jk) h.1 h.2)
      (fun h => path k l ik il kl h.1 h.2)
      (fun h => path l k il ik (Ne.symm kl) h.1 h.2)
      (fun h => path l j il ij (Ne.symm jl) h.1 h.2)
      (by omega)
    unfold Star
    omega
  have hb : bit true = 1 := rfl
  rcases four_cases i with rfl|rfl|rfl|rfl
  · apply run 1 2 3 <;> first | decide | simp only [count,ei,oi,hb] <;> omega
  · apply run 0 2 3 <;> first | decide | simp only [count,ei,oi,hb] <;> omega
  · apply run 0 1 3 <;> first | decide | simp only [count,ei,oi,hb] <;> omega
  · apply run 0 1 2 <;> first | decide | simp only [count,ei,oi,hb] <;> omega


theorem cube_bound (e o : Four → Bool) (v u : Four → A)
    (edge : ∀ i j, i ≠ j → e i = true → o j = true → v i = u j)
    (opp : ∀ i, e i = true → o i = true → v i ≠ u i) :
    count e + count o ≤ 5 ∧ (¬Star e o → count e + count o ≤ 4) := by
  by_cases h : 5 ≤ count e + count o
  · obtain ⟨eq,star⟩ := cube e o v u edge opp h
    exact ⟨Nat.le_of_eq eq,fun n => (n star).elim⟩
  · omega

/-- A square with equal labels across surviving edges and unequal
labels across surviving diagonals has at most two survivors. -/
theorem square (a b c d : Bool) (p q r s : A)
    (ab : a = true → b = true → p = q) (bc : b = true → c = true → q = r)
    (cd : c = true → d = true → r = s) (da : d = true → a = true → s = p)
    (ac : a = true → c = true → p ≠ r) (bd : b = true → d = true → q ≠ s) :
    bit a + bit b + bit c + bit d ≤ 2 := by
  have h₁ : ¬(a = true ∧ b = true ∧ c = true) :=
    fun ⟨i,j,k⟩ => ac i k ((ab i j).trans (bc j k))
  have h₂ : ¬(b = true ∧ c = true ∧ d = true) :=
    fun ⟨i,j,k⟩ => bd i k ((bc i j).trans (cd j k))
  have h₃ : ¬(c = true ∧ d = true ∧ a = true) :=
    fun ⟨i,j,k⟩ => ac k i ((cd i j).trans (da j k)).symm
  have h₄ : ¬(d = true ∧ a = true ∧ b = true) :=
    fun ⟨i,j,k⟩ => bd k i ((da i j).trans (ab j k)).symm
  clear ab bc cd da ac bd
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [bit]

/-- On two-bit words, the parallelogram condition is completely determined
by the equality pattern of the four vertices. -/
theorem xor_pattern : ∀ x y z t : Four, x.val ^^^ y.val = z.val ^^^ t.val ↔
    ((x = y ↔ z = t) ∧ (x = z ↔ y = t) ∧ (x = t ↔ y = z)) := by
  decide +kernel

theorem perm_xor (π : Four → Four) (hp : Function.Injective π) (x y z t : Four) :
    (π x).val ^^^ (π y).val = (π z).val ^^^ (π t).val ↔ x.val ^^^ y.val = z.val ^^^ t.val := by
  have inj (i j : Four) : π i = π j ↔ i = j := ⟨fun eq => hp eq,congrArg π⟩
  simp only [xor_pattern,inj]

theorem rectangle (a b c d f : Nat) :
    (a ^^^ b ^^^ d) ^^^ (a ^^^ b ^^^ f) = (a ^^^ c ^^^ d) ^^^ (a ^^^ c ^^^ f) := by
  have h (u : Nat) : (u ^^^ d) ^^^ (u ^^^ f) = d ^^^ f := by
    rw [Nat.xor_comm u d,Nat.xor_assoc,← Nat.xor_assoc u u,Nat.xor_self,Nat.zero_xor]
  rw [h,h]

/-- The recovery equations on a four-point star force vanishing defect
in the two-bit case, even with an arbitrary output permutation. -/
theorem recovery (π : Four → Four) (hp : Function.Injective π) (x y z t : Four)
    (a b c d f : Nat) (hx : (π x).val = a ^^^ b ^^^ d) (hy : (π y).val = a ^^^ b ^^^ f)
    (hz : (π z).val = a ^^^ c ^^^ d) (ht : (π t).val = a ^^^ c ^^^ f) :
    x.val ^^^ y.val = z.val ^^^ t.val := by
  apply (perm_xor π hp x y z t).mp
  rw [hx,hy,hz,ht,rectangle]

/-- The composition obstruction only needs the two diagonal inputs to be
equal and the other two to differ. No dimension restriction is used. -/
theorem composition {X : Type} (π : X → Nat) (hp : Function.Injective π) (x y z : X)
    (a b c d f : Nat) (hx : π x = a ^^^ b ^^^ d) (hy : π y = a ^^^ b ^^^ f)
    (hz : π z = a ^^^ c ^^^ d) (ht : π x = a ^^^ c ^^^ f) : y = z := by
  have eq : π x ^^^ π y = π z ^^^ π x :=
    calc
      _ = (a ^^^ b ^^^ d) ^^^ (a ^^^ b ^^^ f) := by rw [hx,hy]
      _ = _ := rectangle a b c d f
      _ = _ := by rw [← hz,← ht]
  rw [Nat.xor_comm (π z)] at eq
  have h := congrArg (fun n => π x ^^^ n) eq
  simp only [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at h
  exact hp h


/-! ## Marked pairs, section 4 -/

def total (p : Four → Four → Bool) := count (p 0) + count (p 1) + count (p 2) + count (p 3)

theorem pair_bound (a b : Bool) (h : ¬(a = true ∧ b = true)) :
    bit a + bit b ≤ 1 := by
  cases a <;> cases b <;> simp_all [bit]

/-- Two marked roots, with marked positions zero and one on each,
permit at most ten survivors per slice. -/
theorem two_marks (p : Four → Four → Bool)
    (rows : ∀ j, ¬(p 0 j = true ∧ p 1 j = true))
    (cols : ∀ i, ¬(p i 0 = true ∧ p i 1 = true)) :
    total p ≤ 10 := by
  have hr : count (p 0) + count (p 1) ≤ 4 := by
    have := pair_bound _ _ (rows 0)
    have := pair_bound _ _ (rows 1)
    have := pair_bound _ _ (rows 2)
    have := pair_bound _ _ (rows 3)
    unfold count
    omega
  have hc (i) : count (p i) ≤ 3 := by
    have := pair_bound _ _ (cols i)
    have := bit_le (p i 2)
    have := bit_le (p i 3)
    unfold count
    omega
  have := hc 2
  have := hc 3
  unfold total
  omega

def volume (p : Four → Four → Four → Bool) :=
  total (p 0) + total (p 1) + total (p 2) + total (p 3)

theorem two_marks_volume (p : Four → Four → Four → Bool)
    (rows : ∀ k j, ¬(p k 0 j = true ∧ p k 1 j = true))
    (cols : ∀ k i, ¬(p k i 0 = true ∧ p k i 1 = true)) :
    volume p ≤ 40 := by
  have h (k) := two_marks (p k) (rows k) (cols k)
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  unfold volume
  omega

/-- Any nonempty, pairwise intersecting triangle-free graph is a star.
This step holds on alphabets of arbitrary size. -/
theorem marked_center (r : A → A → Prop)
    (symm : ∀ x y, r x y → r y x) (irr : ∀ x, ¬r x x)
    (inter : ∀ a b x y, r a b → r x y → a = x ∨ a = y ∨ b = x ∨ b = y)
    (tri : ∀ a b c, r a b → r b c → ¬r a c) (seed : ∃ a b, r a b) :
    ∃ z, ∀ x y, r x y → z = x ∨ z = y := by
  classical
  obtain ⟨a,b,ab⟩ := seed
  by_cases h : ∀ x y, r x y → a = x ∨ a = y
  · exact ⟨a,h⟩
  have extra (i j : A) (ij : r i j) (n : ¬∀ x y, r x y → i = x ∨ i = y) :
      ∃ k, i ≠ k ∧ r j k := by
    apply Classical.byContradiction
    intro no
    apply n
    intro x y xy
    rcases inter i j x y ij xy with e|e|e|e
    · exact Or.inl e
    · exact Or.inr e
    · subst x
      exact Or.inr (Classical.byContradiction (fun ne => no ⟨y,ne,xy⟩))
    · subst y
      exact Or.inl (Classical.byContradiction (fun ne => no ⟨x,ne,symm _ _ xy⟩))
  refine ⟨b,?_⟩
  apply Classical.byContradiction
  intro n
  obtain ⟨k,nk,bk⟩ := extra a b ab h
  obtain ⟨l,nl,al⟩ := extra b a (symm _ _ ab) n
  rcases inter b k a l bk al with e|e|e|e
  · exact irr a (e ▸ ab)
  · exact nl e
  · exact nk e.symm
  · exact tri a b l ab (e ▸ bk) al

theorem deletion_single (m x y : Nat) (big : m > 40) (total_bound : x+y ≤ 16)
    (choose : x ≤ y) : x ≤ 8 ∧ m-x > 32 := by omega

theorem deletion_multiple (m x : Nat) (big : m > 40) (budget : m+x ≤ 48) :
    x ≤ 7 ∧ m-x > 32 := by omega

/-! ## Agreement, section 5 -/

def Constant (f : Four → A) := ∀ i j, f i = f j

variable [DecidableEq A]

def freq (f : Four → A) (a : A) := count (fun i => decide (f i = a))

theorem freq_le (f : Four → A) (h : ¬Constant f) (a : A) : freq f a ≤ 3 := by
  have bound : freq f a ≤ 4 := count_le _
  have ne : freq f a ≠ 4 := by
    intro e
    have he (i : Four) : f i = a := of_decide_eq_true (count_full e i)
    exact h (fun i j => (he i).trans (he j).symm)
  omega

theorem freq_two (f : Four → A) (a b : A) (ne : a ≠ b) : freq f a + freq f b ≤ 4 := by
  have h (i : Four) : bit (decide (f i = a)) + bit (decide (f i = b)) ≤ 1 := by
    apply pair_bound
    intro e
    exact ne ((of_decide_eq_true e.1).symm.trans (of_decide_eq_true e.2))
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  simp only [freq,count]
  omega

def agreement (f g : Four → A) :=
  freq f (g 0) + freq f (g 1) + freq f (g 2) + freq f (g 3)

/-- Sharp 10/16 agreement bound, with arbitrary common output alphabet. -/
theorem agreement_bound (f g : Four → A) (nf : ¬Constant f) (ng : ¬Constant g) :
    agreement f g ≤ 10 := by
  unfold agreement
  have h1 := freq_le f nf (g 1)
  have h2 := freq_le f nf (g 2)
  have h3 := freq_le f nf (g 3)
  by_cases a : g 0 = g 1
  · by_cases b : g 0 = g 2
    · by_cases c : g 0 = g 3
      · have same (i : Four) : g 0 = g i := by
          rcases four_cases i with rfl|rfl|rfl|rfl <;> first | rfl | assumption
        exact (ng (fun i j => (same i).symm.trans (same j))).elim
      · have := freq_two f _ _ c
        omega
    · have := freq_two f _ _ b
      omega
  · have := freq_two f _ _ a
    omega

theorem agreement_sharp : ∃ f : Four → Bool, ¬Constant f ∧ agreement f f = 10 := by
  refine ⟨fun i => i == 0,fun h => ?_,by decide⟩
  have he := h 0 1
  contradiction

theorem conditioned (f : Four → A) (g : Four → Four → A)
    (nf : ¬Constant f) (ng : ∀ i, ¬Constant (g i)) :
    agreement f (g 0) + agreement f (g 1) + agreement f (g 2) + agreement f (g 3) ≤ 40 := by
  have h (i) := agreement_bound f (g i) nf (ng i)
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  omega


theorem count_mono (p q : Four → Bool) (h : ∀ i, p i = true → q i = true) :
    count p ≤ count q := by
  have b (i : Four) : bit (p i) ≤ bit (q i) := by
    have := h i
    cases a : p i <;> cases c : q i <;> simp_all [bit]
  have := b 0
  have := b 1
  have := b 2
  have := b 3
  unfold count
  omega

theorem volume_swap (p : Four → Four → Four → Bool) :
    volume p = volume (fun x y => p y x) := by
  simp only [volume,total]
  ac_rfl

theorem agreement_volume (p : Four → Four → Four → Bool) (f : Four → A)
    (g : Four → Four → A) (nf : ¬Constant f) (ng : ∀ i, ¬Constant (g i))
    (ok : ∀ i j k, p i j k = true → f k = g i j) : volume p ≤ 40 := by
  have b (i : Four) : total (p i) ≤ agreement f (g i) := by
    have c (j : Four) : count (p i j) ≤ freq f (g i j) := by
      apply count_mono
      intro k h
      exact decide_eq_true (ok i j k h)
    have := c 0
    have := c 1
    have := c 2
    have := c 3
    unfold total agreement
    omega
  have := b 0
  have := b 1
  have := b 2
  have := b 3
  have := conditioned f g nf ng
  unfold volume
  omega

/-- Common shift after the root permutation. With more than 40 surviving
triples, if f(k) = a(i) + b(j) on all survivors, f takes the same value
at every occurring k. The operation need only be cancellative on each side. -/
theorem common_shift (op : A → A → A)
    (left : ∀ u, Function.Injective (op u))
    (right : ∀ v, Function.Injective (fun u => op u v))
    (p : Four → Four → Four → Bool) (big : 40 < volume p) (f a b : Four → A)
    (ok : ∀ i j k, p i j k = true → f k = op (a i) (b j)) :
    ∀ i j k i' j' k', p i j k = true → p i' j' k' = true → f k = f k' := by
  intro i j k i' j' k' h h'
  by_cases cf : Constant f
  · exact cf k k'
  have cb : Constant b := by
    apply Classical.byContradiction
    intro nb
    apply Nat.not_le_of_gt big
    apply agreement_volume p f (fun x y => op (a x) (b y)) cf _ ok
    intro x cx
    exact nb (fun y z => left (a x) (cx y z))
  have ca : Constant a := by
    apply Classical.byContradiction
    intro na
    apply Nat.not_le_of_gt big
    rw [volume_swap]
    apply agreement_volume _ f (fun y x => op (a x) (b y)) cf _ (fun y x => ok x y)
    intro y cy
    exact na (fun x z => right (b y) (cy x z))
  rw [ok i j k h,ok i' j' k' h',ca i i',cb j j']



/-! ## Occurrence budgets for section 4 -/

def occ (p : Four → Four → Four → Bool) (k : Four) :=
  total (fun i j => p i j k)

theorem add_bound (p q : Four → Four → Nat) (m : Nat)
    (h : ∀ i j, p i j + q i j ≤ m) :
    let s := fun f : Four → Four → Nat =>
      let r := fun i => f i 0 + f i 1 + f i 2 + f i 3
      r 0 + r 1 + r 2 + r 3
    s p + s q ≤ 16*m := by
  have row (i) : p i 0 + p i 1 + p i 2 + p i 3 + (q i 0 + q i 1 + q i 2 + q i 3) ≤ 4*m := by
    have := h i 0
    have := h i 1
    have := h i 2
    have := h i 3
    omega
  have := row 0
  have := row 1
  have := row 2
  have := row 3
  dsimp
  omega

theorem one_edge (p : Four → Four → Four → Bool) (a b : Four)
    (forbidden : ∀ i j, ¬(p i j a = true ∧ p i j b = true)) :
    occ p a + occ p b ≤ 16 :=
  add_bound (fun i j => bit (p i j a)) (fun i j => bit (p i j b)) 1
    (fun i j => pair_bound _ _ (forbidden i j))

/-- Two different edges with center zero, after renaming the other
endpoints one and two. Losing the center leaves more than 32 points. -/
theorem two_edges (p : Four → Four → Four → Bool) (big : 40 < volume p)
    (first : ∀ i j, ¬(p i j 0 = true ∧ p i j 1 = true))
    (second : ∀ i j, ¬(p i j 0 = true ∧ p i j 2 = true)) :
    occ p 0 ≤ 7 ∧ volume p - occ p 0 > 32 := by
  apply deletion_multiple _ _ big
  refine add_bound (fun i j => count (p i j)) (fun i j => bit (p i j 0)) 3 ?_
  intro i j
  have := pair_bound _ _ (first i j)
  have := pair_bound _ _ (second i j)
  have := bit_le (p i j 3)
  simp only [count]
  omega

end Distinctions.Sparse
