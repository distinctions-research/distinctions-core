module

public import Distinctions.Observer.RallyCodes
public import Distinctions.Observer.RallyOddWaveSharp

@[expose] public section

/-!
# Exact testing error with k private choices

Give the two worlds equal prior weight. Make one of k equally likely
choices independently of the fixed ring contents. Score all 2k trials.
The experiment may depend on the proposed size of the ring. The alphabet
is unrestricted. In the middle range the minimum worst-case number of
mistakes is one. One reversible scan per coordinate of an injective
binary code achieves that bound.
-/
namespace Distinctions.Observer.RallyTwin.Choices

variable {k w r n T : Nat}

def total : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k+1, h => h 0 + @total k (fun i => h i.succ)

theorem zero (h : Fin k → Nat) : total h = 0 ↔ ∀ i, h i = 0 := by
  induction k with
  | zero => exact ⟨fun _ i => Fin.elim0 i,fun _ => rfl⟩
  | succ k ih =>
    rw [total, Nat.add_eq_zero_iff, ih]
    exact ⟨fun p i => Fin.cases p.1 p.2 i,fun p => ⟨p 0,fun i => p i.succ⟩⟩

theorem one (h : Fin k → Nat) (all : ∀ i, h i = 1) : total h = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [total, all, ih _ (fun i => all i.succ)]
    omega

theorem isolated (h : Fin k → Nat) (small : ∀ i, h i ≤ 1)
    (single : ∀ i j, h i ≠ 0 → h j ≠ 0 → i = j) : total h ≤ 1 := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [total]
    by_cases first : h 0 = 0
    · rw [first,Nat.zero_add]
      exact ih _ (fun i => small i.succ) fun i j a b =>
        Fin.succ_inj.mp (single i.succ j.succ a b)
    · have rest : total (fun i : Fin k => h i.succ) = 0 := by
        apply (zero _).mpr
        intro i
        apply Classical.byContradiction
        intro bad
        exact Fin.succ_ne_zero i (single i.succ 0 bad first)
      rw [rest,Nat.add_zero]
      exact small _

structure Experiment (w r T k : Nat) where
  A : Type
  Q : Type
  p : Protocol A Q r w
  inv : LocalInverse p r
  f : Int → A
  seed : Fin k → Q
  guess : Fin k → Game.Record A Q w T → Bool

def Experiment.miss (e : Experiment w r T k) (pos : 0 < n) (m : Nat)
    (z : Fin n → e.A) (i : Fin k) : Nat :=
  let q := e.seed i
  (!(e.guess i (e.p.diary (q,e.f) T))).toNat +
    (e.guess i (e.p.ringDiary pos m (q,z) T)).toNat

theorem Experiment.coincide (e : Experiment w r T k) (pos : 0 < n) (m : Nat)
    (z : Fin n → e.A) (i : Fin k)
    (same : e.p.diary (e.seed i,e.f) T = e.p.ringDiary pos m (e.seed i,z) T) :
    e.miss pos m z i = 1 := by
  simp only [miss, same]
  cases e.guess i (e.p.ringDiary pos m (e.seed i,z) T) <;> rfl

def Guarantee (w r T k n b : Nat) : Prop :=
  ∃ e : Experiment w r T k, ∀ (pos : 0 < n) m z, total (e.miss pos m z) ≤ b

theorem coded {I : Type} (hw : 0 < w) (pos : 0 < n) (short : n < w + 2*(T*r))
    (code : Fin k → I → Bool) (inj : ∀ x y, code x = code y → x = y) :
    Guarantee w r T k n 1 := by
  classical
  obtain ⟨q,unique⟩ := Codes.unique hw pos short code inj
  let p := Codes.parallel I r w
  let f := Codes.launch I r T
  let e : Experiment w r T k := {
    A := I → Bool
    Q := I → Probe.Tape r
    p := p
    inv := Codes.inverse I r w
    f := f
    seed := q
    guess := fun i h => decide (p.diary (q i,f) T = h) }
  refine ⟨e,fun _ m z => ?_⟩
  have err (i : Fin k) : e.miss pos m z i =
      (decide (p.diary (q i,f) T = p.ringDiary pos m (q i,z) T)).toNat := by
    simp [Experiment.miss,e]
  apply isolated
  · intro i
    rw [err]
    cases decide (p.diary (q i,f) T = p.ringDiary pos m (q i,z) T) <;> decide
  · intro i j hi hj
    apply unique m z i j
    · rw [err] at hi
      apply Classical.byContradiction
      intro h
      simp [p,f,h] at hi
    · rw [err] at hj
      apply Classical.byContradiction
      intro h
      simp [p,f,h] at hj

theorem no_error (hw : 0 < w) (short : n < w + 2*(((T+1)/2)*r)) :
    Guarantee w r T k n 0 := by
  classical
  let p := Odd.Wave.experiment r w
  let f := Odd.Wave.pulse r
  let e : Experiment w r T k := {
    A := Odd.Wave.State r
    Q := Unit
    p := p
    inv := Odd.Wave.inverse r w
    f := f
    seed := fun _ => ()
    guess := fun _ h => decide (p.diary ((),f) T = h) }
  refine ⟨e,fun pos m z => Nat.le_of_eq ((zero _).mpr ?_)⟩
  intro i
  have miss : p.diary ((),f) T ≠ p.ringDiary pos m ((),z) T :=
    fun h => Nat.not_le_of_gt short (Odd.Wave.sharp hw r T pos m () z h)
  simp [Experiment.miss,e,miss]

theorem unavoidable (hw : 0 < w) (hk : 0 < k) (room : w + 2*(((T+1)/2)*r) ≤ n) :
    ¬Guarantee w r T k n 0 := by
  rintro ⟨e,bound⟩
  let i : Fin k := ⟨0,hk⟩
  obtain ⟨pos,m,z,h⟩ := (reversible hw).mpr room _ _ _ e.inv (e.seed i) e.f
  have cost := (zero _).mp (Nat.eq_zero_of_le_zero (bound pos m z)) i
  rw [e.coincide pos m z i h] at cost
  contradiction

theorem monotone {a b : Nat} (ab : a ≤ b) (h : Guarantee w r T k n a) :
    Guarantee w r T k n b := by
  obtain ⟨e,ok⟩ := h
  exact ⟨e,fun pos m z => Nat.le_trans (ok pos m z) ab⟩

/-- The exact error budget among the 2k equally weighted trials. -/
def errors (w r T k n : Nat) :=
  if n < w + 2*(((T+1)/2)*r) then 0 else if n < w + 2*(T*r) then 1 else k

theorem minimax (hw : 0 < w) (hk : 0 < k) (pos : 0 < n) (b : Nat) :
    Guarantee w r T k n b ↔ errors w r T k n ≤ b := by
  unfold errors
  split
  · rename_i short
    exact iff_of_true (monotone (Nat.zero_le _) (no_error hw short)) (Nat.zero_le _)
  rename_i room
  split
  · rename_i short
    constructor
    · intro ok
      by_cases h : b = 0
      · subst b
        exact False.elim (unavoidable hw hk (by omega) ok)
      · omega
    · intro h
      apply monotone h
      apply coded hw pos short (fun i j : Fin k => decide (i = j))
      intro i j eq
      have v := congrFun eq j
      simpa using v
  rename_i full
  constructor
  · rintro ⟨e,bound⟩
    obtain ⟨_,m,z,all⟩ := (blind hw).mpr (by omega : w+2*(T*r) ≤ n) _ _ _ e.inv e.f
    have h := one (e.miss pos m z) (fun i => e.coincide pos m z i (all _))
    exact h ▸ bound pos m z
  · intro budget
    let e : Experiment w r T k := {
      A := Odd.Wave.State r
      Q := Unit
      p := Odd.Wave.experiment r w
      inv := Odd.Wave.inverse r w
      f := Odd.Wave.pulse r
      seed := fun _ => ()
      guess := fun _ _ => true }
    refine ⟨e, fun _ m z => ?_⟩
    exact Nat.le_trans (Nat.le_of_eq (one _ (fun _ => rfl))) budget

end Distinctions.Observer.RallyTwin.Choices
