module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Exact five-reader price with arbitrary nonlinear local functions
What interactions reveal §1 and Finding a distinguishing experiment §1.
We use t=b+c+z as the coordinate instead of z. This is a bijection and the
z reader wants only its own input. The a and d readers can subtract their
own bits. Their normalized demands are (b₀,t₁+c₁) and t respectively.
-/
namespace Distinctions.FiveReaders

abbrev W (p : ℕ) := Fin p → Bool
abbrev V (p q : ℕ) := W p × W q
variable {p q : ℕ}

def plus (x y : W p) : W p := fun i => xor (x i) (y i)

theorem xor_cancel {x y z : W p} (h : plus x y = plus x z) : y = z := by
  funext i
  have e := congrFun h i
  simp only [plus] at e
  cases x i <;> simp_all

theorem normalize (b c z : W p) : plus (plus (plus b c) z) c = plus b z := by
  funext i
  simp only [plus]
  cases b i <;> cases c i <;> cases z i <;> rfl

theorem change_coordinate (b c z : W p) : plus (plus b c) (plus (plus b c) z) = z := by
  funext i
  simp only [plus]
  cases b i <;> cases c i <;> cases z i <;> rfl

structure Input (p q : ℕ) where
  a : V p q
  d : V p q
  b : V p q
  c : V p q
  t : V p q

/-- Compatibility on a message fiber is exactly local decodability.
The sender does not have to be linear. -/
structure Valid {M : Type} (E : Input p q → M) : Prop where
  a : ∀ x y, E x = E y → x.a = y.a →
    x.b.1 = y.b.1 ∧ plus x.t.2 x.c.2 = plus y.t.2 y.c.2
  d : ∀ x y, E x = E y → x.d = y.d → x.t = y.t
  b : ∀ x y, E x = E y → x.b = y.b → x.c = y.c
  c : ∀ x y, E x = E y → x.c = y.c → x.b = y.b

def pad (m : ℕ) (x : W p) : W m := fun i => if h : i.val < p then x ⟨i.val,h⟩ else false

theorem pad_injective (m : ℕ) (le : p ≤ m) : Function.Injective (pad (p:=p) m) := by
  intro x y h
  funext i
  have e := congrFun h ⟨i.val, lt_of_lt_of_le i.isLt le⟩
  simpa [pad,i.isLt] using e

def send (x : Input p q) : V p q × V p q × W (max p q) :=
  (x.t, (x.b.1,x.c.2), plus (pad _ x.c.1) (pad _ x.b.2))

theorem achievability : Valid (send (p:=p) (q:=q)) := by
  constructor
  · intro x y h _
    simp only [send,Prod.mk.injEq] at h
    exact ⟨h.2.1.1,by rw [h.1,h.2.1.2]⟩
  · intro x y h _
    exact congrArg Prod.fst h
  · intro x y h eq
    simp only [send,Prod.mk.injEq] at h
    have mix := h.2.2
    rw [eq] at mix
    refine Prod.ext (pad_injective _ (le_max_left p q) ?_) h.2.1.2
    funext i
    have e := congrFun mix i
    simp only [plus] at e
    cases he : pad (max p q) y.b.2 i <;> rw [he] at e <;> simpa using e
  · intro x y h eq
    simp only [send,Prod.mk.injEq] at h
    have mix := h.2.2
    rw [eq] at mix
    exact Prod.ext h.2.1.1 (pad_injective _ (le_max_right p q) (xor_cancel mix))

theorem word_count (n : ℕ) : Fintype.card (W n) = 2^n := by
  simp [W]

theorem alphabet_count (p q r : ℕ) :
    Fintype.card (V p q × V p q × W r) = 2^(p+q+(p+q+r)) := by
  simp only [V,Fintype.card_prod,word_count,pow_add]


def zeros (p q : ℕ) : V p q := (fun _ => false,fun _ => false)

def varyC (u : V p q × V p q × W p) : Input p q :=
  ⟨zeros p q,zeros p q,(u.2.1.1,fun _ => false),(u.2.2,u.2.1.2),u.1⟩

def varyB (u : V p q × V p q × W q) : Input p q :=
  ⟨zeros p q,zeros p q,(u.2.1.1,u.2.2),(fun _ => false,u.2.1.2),u.1⟩

theorem converse {M : Type} [Fintype M] (E : Input p q → M) (valid : Valid E) :
    2^(p+q+(p+q+max p q)) ≤ Fintype.card M := by
  have core (x y : Input p q) (h : E x = E y) (a : x.a = y.a) (d : x.d = y.d) :
      x.t = y.t ∧ x.b.1 = y.b.1 ∧ x.c.2 = y.c.2 := by
    have ht := valid.d x y h d
    obtain ⟨hb,he⟩ := valid.a x y h a
    rw [ht] at he
    exact ⟨ht,hb,xor_cancel he⟩
  rcases le_total p q with h|h
  · rw [max_eq_right h,← alphabet_count]
    apply Fintype.card_le_of_injective (fun u => E (varyB u))
    intro u v hm
    obtain ⟨ht,hb,hc⟩ := core (varyB u) (varyB v) hm rfl rfl
    have eq := valid.c _ _ hm (Prod.ext rfl hc)
    exact Prod.ext ht (Prod.ext (Prod.ext hb hc) (congrArg (fun z : V p q => z.2) eq))
  · rw [max_eq_left h,← alphabet_count]
    apply Fintype.card_le_of_injective (fun u => E (varyC u))
    intro u v hm
    obtain ⟨ht,hb,hc⟩ := core (varyC u) (varyC v) hm rfl rfl
    have eq := valid.b _ _ hm (Prod.ext hb rfl)
    exact Prod.ext ht (Prod.ext (Prod.ext hb hc) (congrArg (fun z : V p q => z.1) eq))

def targetPrice (p q : ℕ) := 3*(p+q)-min p q

theorem price_eq (p q : ℕ) : targetPrice p q = p+q+(p+q+max p q) := by
  unfold targetPrice
  omega

/-- A b-bit code exists exactly at and above the threshold. -/
theorem exact_price (p q b : ℕ) :
    (∃ E : Input p q → W b, Valid E) ↔ targetPrice p q ≤ b := by
  constructor
  · rintro ⟨E,he⟩
    have lb := converse E he
    rw [word_count,← price_eq] at lb
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp lb
  · intro h
    have le : Fintype.card (V p q × V p q × W (max p q)) ≤ Fintype.card (W b) := by
      rw [alphabet_count,word_count,← price_eq]
      exact Nat.pow_le_pow_right (by decide) h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
    have old := achievability (p:=p) (q:=q)
    exact ⟨fun x => f (send x), functorial old f⟩
where
  functorial {M N : Type} {E : Input p q → M} (v : Valid E) (f : M ↪ N) :
      Valid (fun x => f (E x)) :=
    ⟨fun x y h => v.a x y (f.injective h), fun x y h => v.d x y (f.injective h),
     fun x y h => v.b x y (f.injective h), fun x y h => v.c x y (f.injective h)⟩
end Distinctions.FiveReaders

namespace Distinctions.FiveReaders

/-- Two local inputs are allowed to share one message. The other blocks
are arbitrary and need not be held fixed. -/
structure Agree {p q : ℕ} (x y : Input p q) : Prop where
  a : x.a = y.a → x.b.1 = y.b.1 ∧ plus x.t.2 x.c.2 = plus y.t.2 y.c.2
  d : x.d = y.d → x.t = y.t
  b : x.b = y.b → x.c = y.c
  c : x.c = y.c → x.b = y.b

theorem separated (p q : ℕ) :
    ∃ F : W (targetPrice p q) → Input p q, ∀ u v, Agree (F u) (F v) → u = v := by
  classical
  have core (x y : Input p q) (h : Agree x y) (a : x.a = y.a) (d : x.d = y.d) :
      x.t = y.t ∧ x.b.1 = y.b.1 ∧ x.c.2 = y.c.2 := by
    have ht := h.d d
    obtain ⟨hb,he⟩ := h.a a
    rw [ht] at he
    exact ⟨ht,hb,xor_cancel he⟩
  rcases le_total p q with h|h
  · let e : W (targetPrice p q) ≃ V p q × V p q × W q :=
      Fintype.equivOfCardEq (by rw [word_count,alphabet_count,price_eq,max_eq_right h])
    refine ⟨fun u => varyB (e u), ?_⟩
    intro u v hm
    obtain ⟨ht,hb,hc⟩ := core (varyB (e u)) (varyB (e v)) hm rfl rfl
    have eq := hm.c (Prod.ext rfl hc)
    exact e.injective (Prod.ext ht (Prod.ext (Prod.ext hb hc) (congrArg (fun z : V p q => z.2) eq)))
  · let e : W (targetPrice p q) ≃ V p q × V p q × W p :=
      Fintype.equivOfCardEq (by rw [word_count,alphabet_count,price_eq,max_eq_left h])
    refine ⟨fun u => varyC (e u), ?_⟩
    intro u v hm
    obtain ⟨ht,hb,hc⟩ := core (varyC (e u)) (varyC (e v)) hm rfl rfl
    have eq := hm.b (Prod.ext hb rfl)
    exact e.injective (Prod.ext ht (Prod.ext (Prod.ext hb hc) (congrArg (fun z : V p q => z.1) eq)))

variable {I : Type} [Fintype I]

/-- Direct sum for an arbitrary family of blocks, even when a single
nonlinear encoder can mix every column. -/
theorem exact_columns (p q : I → ℕ) (b : ℕ) :
    (∃ E : (∀ i, Input (p i) (q i)) → W b, ∀ x y, E x = E y → ∀ i, Agree (x i) (y i))
    ↔ (∑ i, targetPrice (p i) (q i)) ≤ b := by
  classical
  let U := ∀ i, W (targetPrice (p i) (q i))
  have count : Fintype.card U = 2^(∑ i, targetPrice (p i) (q i)) := by
    unfold U
    rw [Fintype.card_pi]
    simp_rw [word_count]
    rw [Finset.prod_pow_eq_pow_sum]
  constructor
  · rintro ⟨E,he⟩
    choose F hf using fun i => separated (p i) (q i)
    have hinj : Function.Injective (fun x : U => E (fun i => F i (x i))) := by
      intro x y h
      funext i
      exact hf i _ _ (he _ _ h i)
    have le := Fintype.card_le_of_injective _ hinj
    rw [count, word_count] at le
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le
  · intro h
    have le : Fintype.card U ≤ Fintype.card (W b) := by
      rw [count,word_count]
      exact Nat.pow_le_pow_right (by decide) h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
    choose S hs using fun i => (exact_price (p i) (q i) _).mpr le_rfl
    refine ⟨fun x => f (fun i => S i (x i)), ?_⟩
    intro x y eq i
    have e : S i (x i) = S i (y i) := congrFun (f.injective eq) i
    exact ⟨(hs i).a _ _ e,(hs i).d _ _ e,(hs i).b _ _ e,(hs i).c _ _ e⟩

/-- The unnormalized sign formula. For column i the absolute signed
imbalance is |pᵢ − qᵢ|. This avoids division, including for an empty batch. -/
theorem sign_price (p q : I → ℕ) (n : ℕ) (h : ∀ i, p i + q i = n) :
    2 * (∑ i, targetPrice (p i) (q i)) =
    Fintype.card I * (5*n) + ∑ i, (p i - q i + (q i - p i)) := by
  rw [Finset.mul_sum]
  have hh : ∀ i, 2 * targetPrice (p i) (q i) = 5*n + (p i-q i + (q i-p i)) := by
    intro i
    have hi := h i
    unfold targetPrice
    omega
  simp_rw [hh]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]

end Distinctions.FiveReaders
