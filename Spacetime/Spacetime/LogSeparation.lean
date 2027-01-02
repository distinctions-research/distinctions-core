module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Escape by a logarithmic number of positive tests

A contact is a Boolean column on finitely many states. A moment is the
total signed weight surviving a set of positive tests. If all short
moments vanish then each separating column splits a nonempty support
into two smaller supports with one fewer vanishing level. Recursing
gives an exponential lower bound on the original support.

Only the yes-projections occur in the conclusion. The complementary
branches are used to count support in the proof. No propagator, elapsed
time or commutation assumption enters the result.
-/

@[expose] public section
noncomputable section
namespace LogSeparation

variable {V T A : Type} [AddCommMonoid A]
variable (p : V → T → Bool) (w : V → A)

def mask (s : Finset T) (i : V) : A :=
  if ∀ t ∈ s, p i t = true then w i else 0

def moment (D : Finset V) (s : Finset T) : A :=
  ∑ i ∈ D, mask p w s i

theorem yes_eq [DecidableEq T] (D : Finset V) (t : T) (s : Finset T) :
    moment p w (D.filter fun i => p i t = true) s =
    moment p w D (insert t s) := by
  unfold moment
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i t = true <;> simp [mask,h]

theorem split (D : Finset V) (t : T) (s : Finset T) :
    moment p w (D.filter fun i => p i t = true) s +
    moment p w (D.filter fun i => ¬ p i t = true) s = moment p w D s :=
  Finset.sum_filter_add_sum_filter_not D (fun i => p i t = true) _

theorem separating (hp : Function.Injective p) {D : Finset V} (ne : D.Nonempty)
    (nz : ∀ i ∈ D, w i ≠ 0) (van : moment p w D ∅ = 0) :
    ∃ t, (D.filter fun i => p i t = true).Nonempty ∧
      (D.filter fun i => ¬ p i t = true).Nonempty := by
  classical
  obtain ⟨i,hi⟩ := ne
  have other : ∃ j ∈ D, j ≠ i := by
    by_contra h
    have eq : D = {i} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hi, fun j hj => by by_contra u; exact h ⟨j,hj,u⟩⟩
    exact nz i hi (by simpa [eq, moment, mask] using van)
  obtain ⟨j,hj,diff⟩ := other
  obtain ⟨t,ht⟩ := Function.ne_iff.mp (mt (@hp j i) diff)
  refine ⟨t, ?_⟩
  by_cases e : p i t = true
  · exact ⟨⟨i, Finset.mem_filter.mpr ⟨hi,e⟩⟩,
      ⟨j, Finset.mem_filter.mpr ⟨hj, fun h => ht (h.trans e.symm)⟩⟩⟩
  · have f : p j t = true := by cases a : p i t <;> cases b : p j t <;> simp_all
    exact ⟨⟨j, Finset.mem_filter.mpr ⟨hj,f⟩⟩, ⟨i, Finset.mem_filter.mpr ⟨hi,e⟩⟩⟩

/-- Vanishing through degree n requires at least 2^(n+1) nonzero weights. -/
theorem support_bound (hp : Function.Injective p) {D : Finset V} (ne : D.Nonempty)
    (nz : ∀ i ∈ D, w i ≠ 0) (n : ℕ)
    (van : ∀ s : Finset T, s.card ≤ n → moment p w D s = 0) :
    2^(n+1) ≤ D.card := by
  classical
  induction n generalizing D with
  | zero =>
    obtain ⟨t,a,b⟩ := separating p w hp ne nz (van ∅ (by simp))
    have x := Finset.card_pos.mpr a
    have y := Finset.card_pos.mpr b
    have add := Finset.card_filter_add_card_filter_not (s := D) (fun i => p i t = true)
    omega
  | succ n ih =>
    obtain ⟨t,a,b⟩ := separating p w hp ne nz (van ∅ (by simp))
    have yes (s : Finset T) (h : s.card ≤ n) :
        moment p w (D.filter fun i => p i t = true) s = 0 := by
      rw [yes_eq]
      exact van _ ((Finset.card_insert_le t s).trans (Nat.succ_le_succ h))
    have no (s : Finset T) (h : s.card ≤ n) :
        moment p w (D.filter fun i => ¬ p i t = true) s = 0 := by
      have e := split p w D t s
      rwa [yes s h, zero_add, van s (by omega)] at e
    have x := ih a (fun i hi => nz i (Finset.mem_filter.mp hi).1) yes
    have y := ih b (fun i hi => nz i (Finset.mem_filter.mp hi).1) no
    have add := Finset.card_filter_add_card_filter_not (s := D) (fun i => p i t = true)
    rw [pow_succ]
    omega

theorem short (hp : Function.Injective p) {D : Finset V} (ne : D.Nonempty)
    (nz : ∀ i ∈ D, w i ≠ 0) :
    ∃ s : Finset T, s.card ≤ Nat.log 2 D.card ∧ moment p w D s ≠ 0 := by
  by_contra bad
  have v : ∀ s : Finset T, s.card ≤ Nat.log 2 D.card → moment p w D s = 0 :=
    fun s h => by by_contra m; exact bad ⟨s,h,m⟩
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D.card).not_ge
    (support_bound p w hp ne nz _ v)

variable [Fintype V]

theorem logarithmic (hp : Function.Injective p) (hw : w ≠ 0) :
    ∃ s : Finset T, s.card ≤ Nat.log 2 (Fintype.card V) ∧ moment p w Finset.univ s ≠ 0 := by
  classical
  let D := Finset.univ.filter fun i => w i ≠ 0
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  have ne : D.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨s,len,h⟩ := short p w hp ne (fun _ a => (Finset.mem_filter.mp a).2)
  refine ⟨s, len.trans (Nat.log_mono_right (Finset.card_le_univ D)), ?_⟩
  have e : moment p w D s = moment p w Finset.univ s := by
    apply Finset.sum_subset (Finset.subset_univ D)
    intro j hj hnj
    have z : w j = 0 := by
      by_contra n
      exact hnj (Finset.mem_filter.mpr ⟨hj,n⟩)
    simp [mask,z]
  exact e ▸ h

/-- In coordinates, the readout is the overlap with g. -/
def overlap (g x : V → ℂ) : ℂ := ∑ i, star (g i) * x i

theorem detected (hp : Function.Injective p) (g x : V → ℂ)
    (hg : ∀ i, g i ≠ 0) (hx : x ≠ 0) :
    ∃ s : Finset T, s.card ≤ Nat.log 2 (Fintype.card V) ∧ overlap g (mask p x s) ≠ 0 := by
  let weight := fun i => star (g i) * x i
  have nz : weight ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact fun e => mul_ne_zero (star_ne_zero.mpr (hg i)) hi (congrFun e i)
  obtain ⟨s,len,m⟩ := logarithmic p weight hp nz
  refine ⟨s,len,?_⟩
  have e : overlap g (mask p x s) = moment p weight Finset.univ s := by
    apply Finset.sum_congr rfl
    intro i _
    simp [mask, weight, mul_ite]
  rwa [e]

omit [Fintype V] in
theorem mask_nested {u s : Finset T} (h : u ⊆ s) :
    mask p (mask p w u) s = mask p w s := by
  funext i
  by_cases hs : ∀ t ∈ s, p i t = true
  · have hu : ∀ t ∈ u, p i t = true := fun t ht => hs t (h ht)
    unfold mask
    rw [ite_eq_left hs, ite_eq_left hu, ite_eq_left hs]
  simp [mask, hs]

/-- W may be any set of blocked amplitudes containing zero and
orthogonal to a single full-support ground vector. Every proper subset
of the chosen contacts preserves a nonzero blocked state. Thus any
order gives a first escape at its last test. -/
theorem first_escape (hp : Function.Injective p) (g x : V → ℂ)
    (hg : ∀ i, g i ≠ 0) (hx : x ≠ 0) (W : (V → ℂ) → Prop) (zero : W 0)
    (blocked : W x) (orth : ∀ y, W y → overlap g y = 0) :
    ∃ s : Finset T, 0 < s.card ∧ s.card ≤ Nat.log 2 (Fintype.card V) ∧
      ¬ W (mask p x s) ∧ ∀ u : Finset T, u ⊆ s → mask p x u ≠ 0 ∧
        (u ≠ s → W (mask p x u)) := by
  classical
  obtain ⟨t,len,seen⟩ := detected p hp g x hg hx
  have someSize : ∃ n, ∃ s : Finset T, s.card = n ∧ ¬ W (mask p x s) :=
    ⟨_,t,rfl,fun a => seen (orth _ a)⟩
  obtain ⟨s,eq,esc⟩ := Nat.find_spec someSize
  have minimal (u : Finset T) (a : ¬ W (mask p x u)) : s.card ≤ u.card :=
    eq.trans_le (Nat.find_min' someSize ⟨u,rfl,a⟩)
  refine ⟨s,?_,(minimal t (fun h => seen (orth _ h))).trans len,esc,?_⟩
  · apply Finset.card_pos.mpr
    by_contra empty
    have e : mask p x s = x := by
      funext i
      simp [mask,Finset.not_nonempty_iff_eq_empty.mp empty]
    exact esc (e.symm ▸ blocked)
  intro u sub
  constructor
  · intro z
    have m := mask_nested p x sub
    have h : mask p x s = 0 := by
      rw [← m,z]
      ext i
      simp [mask]
    exact esc (h.symm ▸ zero)
  · intro ne
    by_contra h
    exact (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)).not_ge (minimal u h)

/-! ## Attainment on the Boolean cube -/

abbrev Cube (n : ℕ) := Fin n → Bool

def parity {n : ℕ} (x : Cube n) : ℂ :=
  ∏ i, if x i then (1 : ℂ) else -1

def toggle {n : ℕ} (t : Fin n) (x : Cube n) : Cube n :=
  fun i => if i = t then !(x i) else x i

theorem flip_parity {n : ℕ} (t : Fin n) (x : Cube n) :
    parity (toggle t x) = -parity x := by
  let f (y : Cube n) (i : Fin n) := if y i then (1 : ℂ) else -1
  have e : ∏ i ∈ Finset.univ.erase t, f (toggle t x) i =
      ∏ i ∈ Finset.univ.erase t, f x i := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [f,toggle,(Finset.mem_erase.mp hi).1]
  change ∏ i, f (toggle t x) i = -(∏ i, f x i)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ t),
    ← Finset.prod_erase_mul _ (f x) (Finset.mem_univ t), e]
  have d : f (toggle t x) t = -f x t := by cases h : x t <;> simp [f,toggle,h]
  rw [d, mul_neg]

theorem parity_vanish {n : ℕ} (s : Finset (Fin n)) (h : s.card < n) :
    moment id parity Finset.univ s = 0 := by
  obtain ⟨t,_,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card < (Finset.univ : Finset (Fin n)).card by simpa using h)
  unfold moment
  apply Finset.sum_involution (fun x _ => toggle t x)
  · intro x _
    have a : (∀ i ∈ s, toggle t x i = true) ↔ (∀ i ∈ s, x i = true) :=
      forall_congr' fun i => forall_congr' fun hi => by
        have ni : i ≠ t := fun e => ht (e ▸ hi)
        simp [toggle, ni]
    simp only [mask, id_eq, a,flip_parity]
    split <;> simp
  · intro x _ _ e
    have u := congrFun e t
    cases h : x t <;> simp [toggle,h] at u
  · exact fun _ _ => Finset.mem_univ _
  · intro x _
    funext i
    by_cases d : i = t <;> simp [toggle,d]

/-- On 2^n distinguishable profiles the shortest nonzero moment may
need exactly n tests. -/
theorem sharp (n : ℕ) :
    Fintype.card (Cube n) = 2^n ∧
    ∃ s : Finset (Fin n), s.card = n ∧ moment id parity Finset.univ s ≠ 0 ∧
      ∀ u : Finset (Fin n), u.card < n → moment id parity Finset.univ u = 0 := by
  have card : Fintype.card (Cube n) = 2^n := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  have nz : (parity : Cube n → ℂ) ≠ 0 := by
    intro e
    have h := congrFun e (fun _ => true)
    simp [parity] at h
  obtain ⟨s,l,m⟩ := logarithmic id parity Function.injective_id nz
  rw [card, Nat.log_pow (by decide)] at l
  exact ⟨card, s, le_antisymm l (le_of_not_gt (fun h => m (parity_vanish _ h))),
    m, fun u hu => parity_vanish u hu⟩

end LogSeparation
