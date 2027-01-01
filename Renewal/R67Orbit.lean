module

public import Std

@[expose] public section

/-! Finite orbit and integer chart for one vacancy. No quantum or probabilistic
    assumptions enter these arithmetic statements. Cells are indexed by Nat,
    with valid claimants 1 through N-1. -/

namespace R67

def matching (N s r i : Nat) : Nat := (i + s + if i + r ≥ N then 1 else 0) % N

def vacancy (N s r : Nat) : Nat := (s + N - r) % N

def orbitLength (N : Nat) : Nat := N * (N - 1)

def matchAt (N k i : Nat) : Nat :=
  matching N (k / (N - 1)) (k % (N - 1)) i

def holeAt (N k : Nat) : Nat :=
  vacancy N (k / (N - 1)) (k % (N - 1))

variable {N s r i j t q k l : Nat}

private theorem cancelOffset {a b c : Nat} :
    (c + a) % N = (c + b) % N ↔ a % N = b % N := by
  rw [← Int.ofNat_inj, ← Int.ofNat_inj (m := a % N)]
  simp only [Int.natCast_emod, Int.natCast_add]
  exact Int.emod_add_cancel_left

private theorem offsetInj {a b c : Nat} (ha : 1 ≤ a) (ha' : a ≤ N)
    (hb : 1 ≤ b) (hb' : b ≤ N) (h : (c + a) % N = (c + b) % N) : a = b := by
  have e := cancelOffset.mp h
  by_cases aN : a = N
  · subst a
    rw [Nat.mod_self] at e
    by_cases bN : b = N
    · omega
    rw [Nat.mod_eq_of_lt (by omega : b < N)] at e
    omega
  rw [Nat.mod_eq_of_lt (by omega : a < N)] at e
  by_cases bN : b = N
  · subst b
    rw [Nat.mod_self] at e
    omega
  rw [Nat.mod_eq_of_lt (by omega : b < N)] at e
  omega

private def rawIndex (N r i : Nat) : Nat := i + if i + r ≥ N then 1 else 0

private theorem matchIndex :
    matching N s r i = (s + rawIndex N r i) % N := by
  unfold matching rawIndex
  rw [Nat.add_comm i s, Nat.add_assoc]

private theorem vacancyIndex (hr : r < N - 1) :
    vacancy N s r = (s + (N - r)) % N := by
  unfold vacancy
  congr 1
  omega

theorem matching_injective (hi : 1 ≤ i) (hi' : i < N) (hj : 1 ≤ j) (hj' : j < N)
    (h : matching N s r i = matching N s r j) : i = j := by
  rw [matchIndex, matchIndex] at h
  have e := offsetInj (by unfold rawIndex; split <;> omega)
    (by unfold rawIndex; split <;> omega)
    (by unfold rawIndex; split <;> omega)
    (by unfold rawIndex; split <;> omega) h
  unfold rawIndex at e
  split at e <;> split at e <;> omega

theorem matching_misses_vacancy (hr : r < N - 1) (hi : 1 ≤ i) (hi' : i < N) :
    matching N s r i ≠ vacancy N s r := by
  rw [matchIndex, vacancyIndex hr]
  intro h
  have e := offsetInj (by unfold rawIndex; split <;> omega)
    (by unfold rawIndex; split <;> omega) (by omega) (by omega) h
  unfold rawIndex at e
  split at e <;> omega

/-- Every nonvacant cell has a claimant. -/
theorem matching_covers {w : Nat} (hN : 3 ≤ N) (hr : r < N - 1)
    (hw : w < N) (hne : w ≠ vacancy N s r) :
    ∃ i, 1 ≤ i ∧ i < N ∧ matching N s r i = w := by
  let b := s % N
  have hb : b < N := Nat.mod_lt s (by omega)
  obtain ⟨a, ha, ha', h⟩ : ∃ a, 1 ≤ a ∧ a ≤ N ∧ (s + a) % N = w := by
    by_cases hw' : b < w
    · refine ⟨w - b, by omega, by omega, ?_⟩
      rw [← Nat.mod_add_mod]
      change (b + (w - b)) % N = w
      rw [show b + (w - b) = w from by omega, Nat.mod_eq_of_lt hw]
    refine ⟨w + N - b, by omega, by omega, ?_⟩
    rw [← Nat.mod_add_mod]
    change (b + (w + N - b)) % N = w
    rw [show b + (w + N - b) = w + N from by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hw]
  have hgap : a ≠ N - r := by
    intro e
    apply hne
    rw [vacancyIndex hr, ← h, e]
  by_cases hleft : a < N - r
  · refine ⟨a, ha, by omega, ?_⟩
    rw [matchIndex, show rawIndex N r a = a from by unfold rawIndex; split <;> omega, h]
  refine ⟨a - 1, by omega, by omega, ?_⟩
  rw [matchIndex,
      show rawIndex N r (a - 1) = a from by unfold rawIndex; split <;> omega, h]

theorem matching_first (hr : r < N - 1) :
    matching N s r 1 = (1 + s) % N := by
  unfold matching
  rw [ite_eq_right (by omega), Nat.add_zero]

theorem matching_parameters (hN : 3 ≤ N) (hr : r < N - 1) (hq : q < N - 1)
    (h : ∀ i, 1 ≤ i → i < N → matching N s r i = matching N t q i) :
    s % N = t % N ∧ r = q := by
  have h1 := h 1 (by omega) (by omega)
  rw [matching_first hr, matching_first hq, cancelOffset] at h1
  refine ⟨h1, ?_⟩
  have e : ∀ i, 1 ≤ i → i < N → rawIndex N r i = rawIndex N q i := by
    intro i hi hi'
    have hiq := h i hi hi'
    rw [matchIndex, matchIndex, ← Nat.mod_add_mod s, ← Nat.mod_add_mod t, h1] at hiq
    exact offsetInj (by unfold rawIndex; split <;> omega)
      (by unfold rawIndex; split <;> omega)
      (by unfold rawIndex; split <;> omega)
      (by unfold rawIndex; split <;> omega) hiq
  rcases Nat.lt_trichotomy r q with hlt | heq | hgt
  · have bad := e (N - q) (by omega) (by omega)
    unfold rawIndex at bad
    split at bad <;> split at bad <;> omega
  · exact heq
  · have bad := e (N - r) (by omega) (by omega)
    unfold rawIndex at bad
    split at bad <;> split at bad <;> omega

theorem matching_pair_injective (hN : 3 ≤ N) (hs : s < N) (ht : t < N)
    (hr : r < N - 1) (hq : q < N - 1)
    (h : ∀ i, 1 ≤ i → i < N → matching N s r i = matching N t q i) :
    s = t ∧ r = q := by
  have e := matching_parameters hN hr hq h
  rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at e


theorem matchAt_zero (_hN : 3 ≤ N) (hi' : i < N) : matchAt N 0 i = i := by
  unfold matchAt matching
  rw [Nat.zero_div, Nat.zero_mod, Nat.add_zero, ite_eq_right (by omega),
      Nat.add_zero, Nat.mod_eq_of_lt hi']

theorem holeAt_zero (N : Nat) : holeAt N 0 = 0 := by
  simp [holeAt, vacancy]

theorem orbitLength_pos (hN : 3 ≤ N) : 0 < orbitLength N :=
  Nat.mul_pos (by omega) (by omega)

theorem orbit_digits (N k : Nat) :
    (N - 1) * (k / (N - 1) % N) + k % (N - 1) = k % orbitLength N := by
  have h := Nat.div_add_mod (k % orbitLength N) (N - 1)
  unfold orbitLength at *
  rwa [Nat.mod_mul_left_div_self, Nat.mod_mul_left_mod] at h

theorem matchAt_reduce (N k i : Nat) :
    matchAt N (k % orbitLength N) i = matchAt N k i := by
  unfold matchAt orbitLength
  rw [Nat.mod_mul_left_div_self, Nat.mod_mul_left_mod, matchIndex,
    matchIndex, Nat.mod_add_mod]

theorem holeAt_reduce (hN : 3 ≤ N) (k : Nat) :
    holeAt N (k % orbitLength N) = holeAt N k := by
  have hr := Nat.mod_lt k (by omega : 0 < N - 1)
  unfold holeAt orbitLength
  rw [Nat.mod_mul_left_div_self, Nat.mod_mul_left_mod, vacancyIndex hr,
    vacancyIndex hr, Nat.mod_add_mod]

/-- Equality of every claimant's actual endpoint detects the orbit residue. -/
theorem matchAt_eq_iff (hN : 3 ≤ N) :
    (∀ i, 1 ≤ i → i < N → matchAt N k i = matchAt N l i) ↔
      k % orbitLength N = l % orbitLength N := by
  constructor
  · intro h
    obtain ⟨hs, hr⟩ := matching_parameters hN
      (Nat.mod_lt k (by omega)) (Nat.mod_lt l (by omega)) h
    rw [← orbit_digits, ← orbit_digits N l, hs, hr]
  intro e i _ _
  rw [← matchAt_reduce N k, ← matchAt_reduce N l, e]

theorem matchAt_injective (hN : 3 ≤ N) (hk : k < orbitLength N)
    (hl : l < orbitLength N)
    (h : ∀ i, 1 ≤ i → i < N → matchAt N k i = matchAt N l i) : k = l := by
  have e := (matchAt_eq_iff hN).mp h
  rwa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at e

theorem matchAt_period (N k i : Nat) :
    matchAt N (k + orbitLength N) i = matchAt N k i := by
  rw [← matchAt_reduce N (k + orbitLength N), Nat.add_mod_right, matchAt_reduce]

theorem holeAt_period (hN : 3 ≤ N) (k : Nat) :
    holeAt N (k + orbitLength N) = holeAt N k := by
  rw [← holeAt_reduce hN (k + orbitLength N), Nat.add_mod_right, holeAt_reduce hN]

theorem first_exact_return (hN : 3 ≤ N) :
    (∀ i, 1 ≤ i → i < N → matchAt N k i = i) ↔ orbitLength N ∣ k := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have h := matchAt_eq_iff (k := k) (l := 0) hN
  rw [Nat.zero_mod] at h
  rw [← h]
  constructor <;> intro e i hi hi' <;> simpa [matchAt_zero hN hi'] using e i hi hi'

/-- At the carry the unreduced suffix includes all claimants, shifting the base. -/
theorem suffix_carry (hi : 1 ≤ i) (hi' : i < N) (s : Nat) :
    matching N s (N - 1) i = matching N (s + 1) 0 i := by
  unfold matching
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  simp only [Nat.add_zero, Nat.add_assoc]

theorem vacancy_carry (hN : 3 ≤ N) (s : Nat) :
    vacancy N s (N - 1) = vacancy N (s + 1) 0 := by
  unfold vacancy
  rw [Nat.sub_zero, Nat.add_mod_right, show s + N - (N - 1) = s + 1 by omega]

private theorem succ_digits (hN : 3 ≤ N) (k : Nat) :
    (((k + 1) / (N - 1) = k / (N - 1)) ∧
      ((k + 1) % (N - 1) = k % (N - 1) + 1)) ∨
    (((k + 1) / (N - 1) = k / (N - 1) + 1) ∧ ((k + 1) % (N - 1) = 0) ∧
      k % (N - 1) + 1 = N - 1) := by
  have hpos : 0 < N - 1 := by omega
  have hr := Nat.mod_lt k hpos
  have he : k + 1 = (k % (N - 1) + 1) + (N - 1) * (k / (N - 1)) := by
    have := Nat.mod_add_div k (N - 1)
    omega
  rw [he, Nat.add_mul_div_left _ _ hpos, Nat.add_mul_mod_self_left]
  by_cases hlt : k % (N - 1) + 1 < N - 1
  · left
    rw [Nat.div_eq_of_lt hlt, Nat.zero_add, Nat.mod_eq_of_lt hlt]
    exact ⟨rfl, rfl⟩
  right
  rw [show k % (N - 1) + 1 = N - 1 from by omega, Nat.div_self hpos, Nat.mod_self]
  omega

theorem matchAt_succ (hN : 3 ≤ N) (hi : 1 ≤ i) (hi' : i < N) (k : Nat) :
    matchAt N (k + 1) i = matching N (k / (N - 1)) (k % (N - 1) + 1) i := by
  unfold matchAt
  rcases succ_digits hN k with ⟨hs, hr⟩ | ⟨hs, hr, he⟩
  · rw [hs, hr]
  rw [hs, hr, he, suffix_carry hi hi']

theorem holeAt_succ (hN : 3 ≤ N) (k : Nat) :
    holeAt N (k + 1) = vacancy N (k / (N - 1)) (k % (N - 1) + 1) := by
  unfold holeAt
  rcases succ_digits hN k with ⟨hs, hr⟩ | ⟨hs, hr, he⟩
  · rw [hs, hr]
  rw [hs, hr, he, vacancy_carry hN]

theorem predecessor_step (hr : r < N - 1) (s : Nat) :
    let p := N - r - 1
    1 ≤ p ∧ p < N ∧
    (matching N s r p + 1) % N = vacancy N s r ∧
    matching N s (r + 1) p = vacancy N s r ∧
    vacancy N s (r + 1) = matching N s r p ∧
    ∀ j, j ≠ p → matching N s (r + 1) j = matching N s r j := by
  dsimp
  unfold matching vacancy
  rw [ite_eq_right (by omega : ¬ N - r - 1 + r ≥ N),
      ite_eq_left (by omega : N - r - 1 + (r + 1) ≥ N), Nat.mod_add_mod]
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · congr 1; omega
  · congr 1; omega
  · congr 1; omega
  intro j hj
  split <;> split <;> first | rfl | omega

/-- One allowed adjacent transfer, with the other destinations fixed. -/
theorem orbit_step (hN : 3 ≤ N) (k : Nat) :
    ∃ i, 1 ≤ i ∧ i < N ∧ (matchAt N k i + 1) % N = holeAt N k ∧
      matchAt N (k + 1) i = holeAt N k ∧ holeAt N (k + 1) = matchAt N k i ∧
      ∀ j, 1 ≤ j → j < N → j ≠ i → matchAt N (k + 1) j = matchAt N k j := by
  obtain ⟨hi, hi', hpred, hmove, hhole, hrest⟩ :=
    predecessor_step (Nat.mod_lt k (by omega : 0 < N - 1)) (k / (N - 1))
  refine ⟨_, hi, hi', hpred, ?_, ?_, ?_⟩
  · rw [matchAt_succ hN hi hi']
    exact hmove
  · rw [holeAt_succ hN]
    exact hhole
  intro j hj hj' hjne
  rw [matchAt_succ hN hj hj']
  exact hrest j hjne


/-- Chart coordinates use signed integers. Reduction occurs only at the image. -/
def chart (N : Nat) (o b u v : Int) : Int := (o + u + b * v) % (N : Int)

variable {o b u v u' v' a : Int} {R : Nat}

private theorem small_zero {x : Int} (h : x % (N : Int) = 0)
    (hs : x.natAbs < N) : x = 0 := by
  apply Classical.byContradiction
  intro hn
  have hd := Int.natAbs_dvd_natAbs.mpr (Int.dvd_of_emod_eq_zero h)
  rw [Int.natAbs_natCast] at hd
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd
  omega

/-- A small affine difference cannot wind or cancel across columns. -/
theorem chart_injective (hx : (u - u').natAbs < b.natAbs)
    (hspan : (u - u').natAbs + b.natAbs * (v - v').natAbs < N)
    (h : chart N o b u v = chart N o b u' v') : u = u' ∧ v = v' := by
  unfold chart at h
  have hz := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h
  rw [show o + u + b * v - (o + u' + b * v') = u - u' + b * (v - v') by
      rw [Int.mul_sub]; omega] at hz
  have hle := Int.natAbs_add_le (u - u') (b * (v - v'))
  rw [Int.natAbs_mul] at hle
  have he := small_zero hz (Nat.lt_of_le_of_lt hle hspan)
  have hmul : b * (v - v') = -(u - u') := by omega
  have hva := congrArg Int.natAbs hmul
  rw [Int.natAbs_mul, Int.natAbs_neg] at hva
  have hv : v = v' := by
    apply Classical.byContradiction
    intro hvne
    have h1 : 1 ≤ (v - v').natAbs := by omega
    have h2 := Nat.mul_le_mul_left b.natAbs h1
    rw [Nat.mul_one] at h2
    omega
  rw [hv, Int.sub_self, Int.mul_zero] at he
  exact ⟨by omega, hv⟩

/-- The LXVI bounds inject the entire square of radius R+1, one step of margin.
    The signed shift a is either the column offset b or b-1. -/
theorem chart_patch (hl : 2 * R + 4 ≤ a.natAbs)
    (hn : (2 * R + 4) * (a.natAbs + 2) < N)
    (hb : b = a ∨ b = a + 1)
    (hu : u.natAbs ≤ R + 1) (hu' : u'.natAbs ≤ R + 1)
    (hv : v.natAbs ≤ R + 1) (hv' : v'.natAbs ≤ R + 1)
    (h : chart N o b u v = chart N o b u' v') : u = u' ∧ v = v' := by
  have hx := Int.natAbs_sub_le u u'
  have hy := Int.natAbs_sub_le v v'
  have hb' : b.natAbs ≤ a.natAbs + 1 := by omega
  have hprod := Nat.mul_le_mul
    (by omega : (v - v').natAbs ≤ 2 * R + 4) hb'
  rw [Nat.mul_comm (v - v').natAbs, Nat.mul_add] at hprod
  rw [Nat.mul_add] at hn
  apply chart_injective _ _ h <;> omega

theorem chart_horizontal (N : Nat) (o b u v : Int) :
    chart N o b (u + 1) v = (chart N o b u v + 1) % (N : Int) := by
  unfold chart
  rw [Int.emod_add_emod, show o + (u + 1) + b * v = o + u + b * v + 1 by omega]

theorem chart_vertical (N : Nat) (o b u v : Int) :
    chart N o b u (v + 1) = (chart N o b u v + b) % (N : Int) := by
  unfold chart
  rw [Int.emod_add_emod, Int.mul_add, Int.mul_one]
  simp only [Int.add_assoc]

/-- At a chart cell with the indicated local column offset, the actual third
    destination agrees with the vertical edge, even for negative offsets. -/
theorem chart_matching (h : chart N o b u v = (i : Int))
    (hb : b % (N : Int) =
      ((s : Int) + if i + r ≥ N then 1 else 0) % (N : Int)) :
    chart N o b u (v + 1) = (matching N s r i : Int) := by
  rw [chart_vertical, h]
  unfold matching
  rw [Int.natCast_emod, Int.natCast_add, Int.natCast_add, Int.add_assoc,
      Int.emod_add_cancel_left]
  split at hb <;> split <;> first | omega | exact hb


/-! Completeness of the two adjacent moves, including candidate destinations
    outside the parameterized family. The edit relation makes no assumption
    that the candidate matching g lies on this orbit. -/

def forwardTransfer (N : Nat) (f : Nat → Nat) (x : Nat)
    (g : Nat → Nat) (y : Nat) : Prop :=
  ∃ i, 1 ≤ i ∧ i < N ∧ (f i + 1) % N = x ∧ g i = x ∧ y = f i ∧
    ∀ j, 1 ≤ j → j < N → j ≠ i → g j = f j

def adjacentTransfer (N : Nat) (f : Nat → Nat) (x : Nat)
    (g : Nat → Nat) (y : Nat) : Prop :=
  forwardTransfer N f x g y ∨ forwardTransfer N g y f x

def sameConfiguration (N : Nat) (f : Nat → Nat) (x : Nat)
    (g : Nat → Nat) (y : Nat) : Prop :=
  x = y ∧ ∀ i, 1 ≤ i → i < N → f i = g i

variable {g : Nat → Nat} {y : Nat}

theorem forwardTransfer_iff (hN : 3 ≤ N) :
    forwardTransfer N (matchAt N k) (holeAt N k) g y ↔
      sameConfiguration N g y (matchAt N (k + 1)) (holeAt N (k + 1)) := by
  obtain ⟨i, hi, hi', hiadj, hiw, hih, hirest⟩ := orbit_step hN k
  constructor
  · rintro ⟨j, hj, hj', hjadj, hjw, hjh, hjrest⟩
    have hEq := hiadj.trans hjadj.symm
    rw [Nat.add_comm _ 1, Nat.add_comm (matchAt N k j) 1, cancelOffset] at hEq
    unfold matchAt matching at hEq
    rw [Nat.mod_mod, Nat.mod_mod] at hEq
    have e := matching_injective (s := k / (N - 1)) (r := k % (N - 1))
      hi hi' hj hj' hEq
    subst j
    refine ⟨hjh.trans hih.symm, ?_⟩
    intro z hz hz'
    by_cases hzi : z = i
    · subst z; exact hjw.trans hiw.symm
    exact (hjrest z hz hz' hzi).trans (hirest z hz hz' hzi).symm
  rintro ⟨hy, he⟩
  refine ⟨i, hi, hi', hiadj, (he i hi hi').trans hiw, hy.trans hih, ?_⟩
  intro j hj hj' hjne
  exact (he j hj hj').trans (hirest j hj hj' hjne)

theorem backwardTransfer_iff (hN : 3 ≤ N) :
    forwardTransfer N g y (matchAt N (k + 1)) (holeAt N (k + 1)) ↔
      sameConfiguration N g y (matchAt N k) (holeAt N k) := by
  obtain ⟨i, hi, hi', hiadj, hiw, hih, hirest⟩ := orbit_step hN k
  constructor
  · rintro ⟨j, hj, hj', hjadj, hjw, hjh, hjrest⟩
    have hy : y = holeAt N k := by rw [← hjadj, ← hjh, hih, hiadj]
    have e := matching_injective (s := (k + 1) / (N - 1)) (r := (k + 1) % (N - 1))
      hi hi' hj hj' (hiw.trans (hjw.trans hy).symm)
    subst j
    refine ⟨hy, ?_⟩
    intro z hz hz'
    by_cases hzi : z = i
    · subst z; exact hjh.symm.trans hih
    exact (hjrest z hz hz' hzi).symm.trans (hirest z hz hz' hzi)
  rintro ⟨hy, he⟩
  refine ⟨i, hi, hi', ?_, hiw.trans hy.symm, hih.trans (he i hi hi').symm, ?_⟩
  · rw [hy, he i hi hi', hiadj]
  intro j hj hj' hjne
  exact (hirest j hj hj' hjne).trans (he j hj hj').symm

def previousIndex (N k : Nat) : Nat := k + orbitLength N - 1

theorem orbit_neighbours (hN : 3 ≤ N) :
    adjacentTransfer N (matchAt N k) (holeAt N k) g y ↔
    sameConfiguration N g y (matchAt N (k + 1)) (holeAt N (k + 1)) ∨
    sameConfiguration N g y (matchAt N (previousIndex N k)) (holeAt N (previousIndex N k)) := by
  have e : previousIndex N k + 1 = k + orbitLength N := by
    unfold previousIndex
    have := orbitLength_pos hN
    omega
  have h := backwardTransfer_iff (k := previousIndex N k) (g := g) (y := y) hN
  rw [e, show matchAt N (k + orbitLength N) = matchAt N k from
    funext (matchAt_period N k), holeAt_period hN] at h
  rw [adjacentTransfer, forwardTransfer_iff hN, h]

theorem orbit_neighbours_distinct (hN : 3 ≤ N) (k : Nat) :
    ¬ sameConfiguration N (matchAt N (k + 1)) (holeAt N (k + 1))
      (matchAt N (previousIndex N k)) (holeAt N (previousIndex N k)) := by
  have hL : 6 ≤ orbitLength N :=
    Nat.mul_le_mul hN (by omega : 2 ≤ N - 1)
  intro h
  have he := (matchAt_eq_iff hN).mp h.2
  unfold previousIndex at he
  rw [show k + orbitLength N - 1 = k + (orbitLength N - 1) from by omega,
      cancelOffset, Nat.mod_eq_of_lt (by omega : 1 < orbitLength N),
      Nat.mod_eq_of_lt (by omega : orbitLength N - 1 < orbitLength N)] at he
  omega

theorem sameConfiguration_iff (hN : 3 ≤ N) :
    sameConfiguration N (matchAt N k) (holeAt N k) (matchAt N l) (holeAt N l) ↔
    k % orbitLength N = l % orbitLength N := by
  constructor
  · intro h; exact (matchAt_eq_iff hN).mp h.2
  intro e
  refine ⟨?_, (matchAt_eq_iff hN).mpr e⟩
  rw [← holeAt_reduce hN k, ← holeAt_reduce hN l, e]

theorem cycle_adjacency (hN : 3 ≤ N) :
    adjacentTransfer N (matchAt N k) (holeAt N k) (matchAt N l) (holeAt N l) ↔
    (k + 1) % orbitLength N = l % orbitLength N ∨
    (l + 1) % orbitLength N = k % orbitLength N := by
  rw [adjacentTransfer, forwardTransfer_iff hN, forwardTransfer_iff hN,
      sameConfiguration_iff hN, sameConfiguration_iff hN]
  exact or_congr eq_comm eq_comm


/-! Signed coordinates use Euclidean division, so negative travel is covered
    by the same formula and the same adjacent edits. -/

def residue (D : Nat) (z : Int) : Nat := (z % (D : Int)).toNat

private theorem residue_cast {D : Nat} (hd : 0 < D) (z : Int) :
    (residue D z : Int) = z % (D : Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))

theorem residue_lt {D : Nat} (hd : 0 < D) (z : Int) : residue D z < D := by
  have := residue_cast hd z
  have := Int.emod_lt_of_pos z (by omega : 0 < (D : Int))
  omega

theorem signed_digits (hN : 3 ≤ N) (z : Int) :
    residue (orbitLength N) z / (N - 1) = residue N (z / ((N - 1 : Nat) : Int)) ∧
    residue (orbitLength N) z % (N - 1) = residue (N - 1) z := by
  let d := N - 1
  have hd : 0 < d := by unfold d; omega
  have hn : 0 < N := by omega
  let sh := z / (d : Int)
  let shN := residue N sh
  let rN := residue d z
  have hr : rN < d := residue_lt hd z
  have hs : shN < N := residue_lt hn sh
  have hlt : rN + d * shN < orbitLength N := by
    have hle := Nat.mul_le_mul_left d (by omega : shN + 1 ≤ N)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d N] at hle
    change rN + d * shN < N * d
    omega
  have hpack : residue (orbitLength N) z = rN + d * shN := by
    rw [← Int.ofNat_inj, residue_cast (orbitLength_pos hN),
        ← Int.emod_eq_of_lt (by omega : 0 ≤ ((rN + d * shN : Nat) : Int))
          (by omega : ((rN + d * shN : Nat) : Int) < (orbitLength N : Int))]
    rw [Int.natCast_add, Int.natCast_mul, show orbitLength N = d * N from Nat.mul_comm _ _,
        Int.natCast_mul]
    change z % ((d : Int) * N) =
      ((residue d z : Int) + (d : Int) * (residue N sh : Int)) % ((d : Int) * N)
    rw [residue_cast hd, residue_cast hn, ← Int.mul_emod_mul_of_pos sh (N : Int)
        (by omega : (0 : Int) < d), Int.add_emod_emod]
    unfold sh
    rw [Int.emod_add_mul_ediv]
  rw [hpack]
  change (rN + d * shN) / d = shN ∧ (rN + d * shN) % d = rN
  rw [Nat.add_mul_div_left _ _ hd, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hr,
      Nat.mod_eq_of_lt hr, Nat.zero_add]
  exact ⟨rfl, rfl⟩

theorem signed_matchAt (hN : 3 ≤ N) (z : Int) (i : Nat) :
    let s := z / ((N - 1 : Nat) : Int)
    let r := residue (N - 1) z
    (matchAt N (residue (orbitLength N) z) i : Int) =
      ((i : Int) + s + if i + r ≥ N then 1 else 0) % (N : Int) := by
  obtain ⟨hs, hr⟩ := signed_digits hN z
  dsimp
  unfold matchAt matching
  rw [hs, hr, Int.natCast_emod, Int.natCast_add, Int.natCast_add,
      residue_cast (by omega : 0 < N)]
  split <;> simp only [Int.natCast_one, Int.natCast_zero] <;>
    rw [← Int.emod_add_emod, Int.add_emod_emod, Int.emod_add_emod]

theorem signed_holeAt (hN : 3 ≤ N) (z : Int) :
    let s := z / ((N - 1 : Nat) : Int)
    let r := z % ((N - 1 : Nat) : Int)
    (holeAt N (residue (orbitLength N) z) : Int) = (s - r) % (N : Int) := by
  obtain ⟨hs, hr⟩ := signed_digits hN z
  have hd : 0 < N - 1 := by omega
  have hlt := residue_lt hd z
  dsimp
  unfold holeAt vacancy
  rw [hs, hr, Int.natCast_emod]
  let sh := z / ((N - 1 : Nat) : Int)
  have hcast : ((residue N sh + N - residue (N - 1) z : Nat) : Int) =
      sh % (N : Int) - z % ((N - 1 : Nat) : Int) + (N : Int) := by
    have := residue_cast hd z
    have := residue_cast (by omega : 0 < N) sh
    omega
  rw [hcast]
  have ha (x : Int) : (x + (N : Int)) % N = x % N := by
    simpa only [Int.mul_one] using Int.add_mul_emod_self_left x (N : Int) 1
  rw [ha, Int.emod_sub_cancel_right, Int.emod_emod]


theorem signed_orbit_step (hN : 3 ≤ N) (z : Int) :
    forwardTransfer N
      (matchAt N (residue (orbitLength N) z)) (holeAt N (residue (orbitLength N) z))
      (matchAt N (residue (orbitLength N) (z + 1)))
      (holeAt N (residue (orbitLength N) (z + 1))) := by
  have hl := orbitLength_pos hN
  rw [forwardTransfer_iff hN, sameConfiguration_iff hN, Nat.mod_eq_of_lt (residue_lt hl _),
      ← Int.ofNat_inj, Int.natCast_emod, Int.natCast_add, Int.natCast_one,
      residue_cast hl, residue_cast hl, Int.emod_add_emod]

theorem signed_orbit_equal (hN : 3 ≤ N) (z w : Int) :
    (∀ i, 1 ≤ i → i < N →
      matchAt N (residue (orbitLength N) z) i = matchAt N (residue (orbitLength N) w) i) ↔
      (orbitLength N : Int) ∣ z - w := by
  have hl := orbitLength_pos hN
  rw [matchAt_eq_iff hN, Nat.mod_eq_of_lt (residue_lt hl _),
    Nat.mod_eq_of_lt (residue_lt hl _), ← Int.ofNat_inj, residue_cast hl, residue_cast hl,
    Int.emod_eq_emod_iff_emod_sub_eq_zero]
  exact ⟨Int.dvd_of_emod_eq_zero, Int.emod_eq_zero_of_dvd⟩

end R67

