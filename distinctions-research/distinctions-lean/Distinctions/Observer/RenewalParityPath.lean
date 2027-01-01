module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Distinctions.Observer.RenewalParity

@[expose] public section

/-!
# What a single path can see

Even knowing every square parity gives no advantage in predicting
the sequence along a monotone crossing. Each possible sequence
occurs once among the fields with those parities. The start and
steps suffice. In 2n unit steps the path must visit every row and
every column of the array.
-/

noncomputable section
namespace Distinctions.Observer.RenewalParity

variable {n : ℕ}

def difference (x y : Grid n) : Grid n := fun i j => x i j ^^ y i j

private theorem regroup (a b c d : Bool) :
    (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem flat_difference {x y : Grid n} (h : parity x = parity y) (i j : Fin n) :
    parity (difference x y) i j = false := by
  have hh : parity (difference x y) i j = (parity x i j ^^ parity y i j) := by
    simp only [parity,difference]
    rw [regroup (x i.castSucc j.castSucc),regroup (x i.castSucc j.castSucc ^^ x i.castSucc j.succ),
      regroup (x i.castSucc j.castSucc ^^ x i.castSucc j.succ ^^ x i.succ j.castSucc)]
  rw [hh,h,Bool.xor_self]

private theorem cancel (a b c d : Bool) :
    (a ^^ b ^^ (a ^^ c) ^^ (d ^^ b)) = (d ^^ c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem rectangle (z : Grid n) (hz : z 0 0 = false)
    (hp : ∀ i j, parity z i j = false) (i j : Fin (n+1)) :
    z i j = (z i 0 ^^ z 0 j) := by
  induction i using Fin.induction generalizing j with
  | zero => rw [hz,Bool.false_xor]
  | succ i hi =>
    induction j using Fin.induction with
    | zero => rw [hz,Bool.xor_false]
    | succ j hj =>
      rw [predict z i j (hp i j),hi j.castSucc,hi j.succ,hj,cancel]

abbrev Time (n : ℕ) := Fin (2*n+1)
abbrev Axis (n : ℕ) := Fin (n+1)

/-- A step increments one coordinate while leaving the other fixed. -/
structure Path (n : ℕ) where
  row : Time n → Axis n
  col : Time n → Axis n
  top : row 0 = 0
  left : col 0 = 0
  step : ∀ t : Fin (2*n),
    ((row t.succ).val = (row t.castSucc).val + 1 ∧ col t.succ = col t.castSucc) ∨
    (row t.succ = row t.castSucc ∧ (col t.succ).val = (col t.castSucc).val + 1)

theorem clock (r : Path n) (t : Time n) : (r.row t).val + (r.col t).val = t.val := by
  induction t using Fin.induction with
  | zero => rw [r.top,r.left]; rfl
  | succ t ih =>
    change (r.row t.castSucc).val + (r.col t.castSucc).val = t.val at ih
    rcases r.step t with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b,Fin.val_succ] <;> omega

theorem visits (f : Time n → Axis n) (h0 : f 0 = 0)
    (hs : ∀ t : Fin (2*n), (f t.succ).val ≤ (f t.castSucc).val + 1)
    (hl : (f (Fin.last (2*n))).val = n) : Function.Surjective f := by
  intro i
  by_contra h
  have missing (t) : (f t).val ≠ i.val := fun he => h ⟨t,Fin.ext he⟩
  have below (t) : (f t).val < i.val := by
    induction t using Fin.induction with
    | zero => have he := missing 0; rw [h0,Fin.val_zero] at he ⊢; omega
    | succ t ih => have he := missing t.succ; have hlower := hs t; omega
  have := below (Fin.last (2*n))
  omega

theorem coverage (r : Path n) : Function.Surjective r.row ∧ Function.Surjective r.col := by
  have hc := clock r (Fin.last (2*n))
  rw [Fin.val_last] at hc
  refine ⟨visits _ r.top ?_ (by omega),visits _ r.left ?_ (by omega)⟩ <;>
    intro t <;> rcases r.step t with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a]
  · rw [a]; omega
  · rw [b]; omega
  · rw [b]

def read (r : Path n) (p : Squares n) (x : Field p) : Time n → Bool :=
  fun t => x.val (r.row t) (r.col t)

private theorem xor_zero (a b : Bool) : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

/-- For a flat field, knowing zero along a path forces zero everywhere. -/
theorem vanishing (r : Path n) (z : Grid n) (hp : ∀ i j, parity z i j = false)
    (h : ∀ t, z (r.row t) (r.col t) = false) : ∀ i j, z i j = false := by
  have h0 := h 0
  rw [r.top,r.left] at h0
  have same (t) : z (r.row t) 0 = z 0 (r.col t) := by
    rw [← xor_zero,← rectangle z h0 hp]
    exact h t
  have hz (t) : z (r.row t) 0 = false := by
    induction t using Fin.induction with
    | zero => rw [r.top,h0]
    | succ t ih =>
      rcases r.step t with ⟨_,hc⟩ | ⟨hr,_⟩
      · rw [same,hc,← same,ih]
      · rw [hr,ih]
  intro i j
  obtain ⟨t,rfl⟩ := (coverage r).1 i
  obtain ⟨u,rfl⟩ := (coverage r).2 j
  rw [rectangle z h0 hp,← same u,hz t,hz u,Bool.xor_self]

/-- Every complete path sequence occurs exactly once for each parity
pattern. In particular a uniform boundary makes the observations
independent fair bits, even conditional on the entire parity pattern. -/
theorem path_bijective (r : Path n) (p : Squares n) : Function.Bijective (read r p) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y h
    have hp := flat_difference (x.property.trans y.property.symm)
    have hh (t) : difference x.val y.val (r.row t) (r.col t) = false :=
      (xor_zero _ _).mpr (congrFun h t)
    apply Subtype.ext
    funext i j
    exact (xor_zero _ _).mp (vanishing r _ hp hh i j)
  · rw [field_card]
    simp only [Time,Fintype.card_pi_const,Fintype.card_bool]

def pathEquiv (r : Path n) (p : Squares n) : Field p ≃ (Time n → Bool) :=
  Equiv.ofBijective _ (path_bijective r p)

abbrev Compatible (r : Path n) (p : Squares n) (s : Finset (Time n)) (v : Time n → Bool) :=
  {x : Field p // ∀ t ∈ s, read r p x t = v t}

private def fill (s : Finset (Time n)) (v : Time n → Bool)
    (f : (sᶜ : Finset (Time n)) → Bool) (t : Time n) : Bool :=
  if h : t ∈ s then v t else f ⟨t,Finset.mem_compl.mpr h⟩

def unobserved (r : Path n) (p : Squares n) (s : Finset (Time n)) (v : Time n → Bool) :
    Compatible r p s v ≃ ((sᶜ : Finset (Time n)) → Bool) where
  toFun x := fun t => pathEquiv r p x.val t.val
  invFun f := ⟨(pathEquiv r p).symm (fill s v f),by
    intro t ht
    change pathEquiv r p ((pathEquiv r p).symm _) t = _
    rw [Equiv.apply_symm_apply,fill,dif_pos ht]⟩
  left_inv x := by
    apply Subtype.ext
    apply (pathEquiv r p).injective
    change pathEquiv r p ((pathEquiv r p).symm _) = _
    rw [Equiv.apply_symm_apply]
    funext t
    by_cases ht : t ∈ s
    · rw [fill,dif_pos ht]
      exact (x.property t ht).symm
    · rw [fill,dif_neg ht]
  right_inv f := by
    funext t
    change pathEquiv r p ((pathEquiv r p).symm _) t.val = _
    rw [Equiv.apply_symm_apply,fill,dif_neg (Finset.mem_compl.mp t.property)]

/-- Observing any k path signs leaves exactly 2n + 1 − k free bits.
The answer is independent of both the observed signs and the defects. -/
theorem observation_count (r : Path n) (p : Squares n) (s : Finset (Time n)) (v : Time n → Bool) :
    Fintype.card (Compatible r p s v) = 2 ^ (2*n+1 - s.card) := by
  rw [Fintype.card_congr (unobserved r p s v),Fintype.card_fun,Fintype.card_bool,
    Fintype.card_coe,Finset.card_compl,Fintype.card_fin]

theorem fair_count (r : Path n) (p : Squares n) (s : Finset (Time n)) (v : Time n → Bool) :
    Fintype.card (Compatible r p s v) * 2 ^ s.card = Fintype.card (Field p) := by
  have h : s.card ≤ 2*n+1 := by
    simpa only [Time,Fintype.card_fin] using s.card_le_univ
  rw [observation_count,field_card,← pow_add,Nat.sub_add_cancel h]

/-- Give each grid weight w(p) depending only on its square parities.
The selected signs have a common mass equal to total mass divided
by 2ᵏ. This covers arbitrary mixtures of the conditional laws. -/
theorem fair_mixture {R : Type*} [CommSemiring R] (w : Squares n → R)
    (r : Path n) (s : Finset (Time n)) (v : Time n → Bool) :
    (∑ p : Squares n, w p * (Fintype.card (Compatible r p s v) : R)) * 2 ^ s.card =
      ∑ p : Squares n, w p * (Fintype.card (Field p) : R) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro p _
  have h := congrArg (fun k : ℕ => (k : R)) (fair_count r p s v)
  rw [mul_assoc]
  exact congrArg (fun k => w p * k) (by simpa using h)

def mirror (x : Grid n) : Grid n := fun i j => x j i

theorem mirror_involutive (n : ℕ) : Function.Involutive (mirror (n := n)) := fun _ => rfl

theorem mirror_parity (x : Grid n) (i j : Fin n) :
    parity (mirror x) i j = parity x j i := by
  simp only [parity,mirror]
  rw [Bool.xor_assoc (x j.castSucc i.castSucc) (x j.succ i.castSucc),
    Bool.xor_comm (x j.succ i.castSucc) (x j.castSucc i.succ),← Bool.xor_assoc]

def oddCount (x : Grid n) : ℕ := ∑ i : Fin n, ∑ j : Fin n, (parity x i j).toNat

/-- Independent square defects of a common bias give each field a
weight depending only on its number of odd squares. Reflection in
the main diagonal preserves every such weight. -/
theorem mirror_weight {R : Type*} (w : ℕ → R) (x : Grid n) :
    w (oddCount (mirror x)) = w (oddCount x) := by
  simp only [oddCount,mirror_parity]
  rw [Finset.sum_comm]

end Distinctions.Observer.RenewalParity
