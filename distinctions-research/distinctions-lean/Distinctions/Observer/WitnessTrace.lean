module

public import Std

@[expose] public section

/-!
A three-index witness from a cyclic trace.  No algebra library beyond Std.
The two families may even have different index types.
-/
namespace Distinctions.Observer.Witness

def Third {ι : Type} (i a c : ι) : Prop :=
  i ≠ a ∧ i ≠ c ∧ a ≠ c ∧ ∀ t, t = i ∨ t = a ∨ t = c

def ExactlyThree (ι : Type) : Prop := ∃ i a c : ι, Third i a c

theorem Third.unique {ι : Type} {i a c d : ι} (h : Third i a c) (k : Third i a d) :
    c = d := by
  rcases h.2.2.2 d with hi | ha | he
  · exact False.elim (k.2.1 hi.symm)
  · exact False.elim (k.2.2.1 ha.symm)
  · exact he.symm

variable {ι κ A R : Type}
variable [Mul A] [Add A] [Sub A] [Neg A]
variable [Mul R] [Add R] [Sub R] [Neg R] [Zero R]

def Com (x y : A) : Prop := x * y = y * x
def Anti (x y : A) : Prop := x * y = -(y * x)

/-- The particular algebra, scalar, trace and generator laws needed below. -/
structure Model (ι κ A R : Type)
    [Mul A] [Add A] [Sub A] [Neg A]
    [Mul R] [Add R] [Sub R] [Neg R] [Zero R] where
  unit : A
  scale : R → A → A
  tr : A → R
  G : ι → A
  L : κ → A
  assoc : ∀ x y z : A, (x * y) * z = x * (y * z)
  unit_mul : ∀ x : A, unit * x = x
  mul_unit : ∀ x : A, x * unit = x
  neg_mul : ∀ x y : A, (-x) * y = -(x * y)
  mul_neg : ∀ x y : A, x * (-y) = -(x * y)
  neg_neg : ∀ x : A, -(-x) = x
  mul_add : ∀ x y z : A, x * (y + z) = x * y + x * z
  mul_sub : ∀ x y z : A, x * (y - z) = x * y - x * z
  mul_scale : ∀ (r : R) (x y : A), x * scale r y = scale r (x * y)
  cyclic : ∀ x y, tr (x * y) = tr (y * x)
  tr_add : ∀ x y, tr (x + y) = tr x + tr y
  tr_sub : ∀ x y, tr (x - y) = tr x - tr y
  tr_neg : ∀ x, tr (-x) = -tr x
  tr_scale : ∀ r x, tr (scale r x) = r * tr x
  zero_add_zero : (0 : R) + 0 = 0
  sub_self : ∀ x : R, x - x = 0
  scale_zero : ∀ r : R, r * 0 = 0
  neg_zero : -(0 : R) = 0
  neg_sub : ∀ x y : R, -(x - y) = y - x
  neg_fix_zero : ∀ x : R, x = -x → x = 0
  G_sq : ∀ t, G t * G t = unit
  L_sq : ∀ t, L t * L t = unit
  GG : ∀ {t c}, t ≠ c → Anti (G t) (G c)
  LL : ∀ {t c}, t ≠ c → Anti (L t) (L c)
  GL : ∀ t c, Com (G t) (L c)

namespace Model
variable (M : Model ι κ A R)

def U (a : ι) (b : κ) : A := M.G a * M.L b
def W (i a : ι) (b j : κ) : A := (M.G i * M.G a) * (M.L b * M.L j)
def D (K x : A) : A := x * K - K * x

/-- Finite expressions in the indicated span, including arbitrary scalar multiples. -/
inductive Span : A → Prop where
  | one : Span M.unit
  | g (c : ι) : Span (M.G c)
  | l (d : κ) : Span (M.L d)
  | gl (c : ι) (d : κ) : Span (M.G c * M.L d)
  | add {x y} : Span x → Span y → Span (x + y)
  | scale (r : R) {x} : Span x → Span (M.scale r x)

section Signs
include M

theorem com_com {x y z : A} (hy : Com x y) (hz : Com x z) : Com x (y * z) := by
  unfold Com at *
  rw [← M.assoc, hy, M.assoc, hz, ← M.assoc]

theorem anti_com {x y z : A} (hy : Anti x y) (hz : Com x z) : Anti x (y * z) := by
  unfold Anti Com at *
  rw [← M.assoc, hy, M.neg_mul, M.assoc, hz, ← M.assoc]

theorem com_anti {x y z : A} (hy : Com x y) (hz : Anti x z) : Anti x (y * z) := by
  unfold Anti Com at *
  rw [← M.assoc, hy, M.assoc, hz, M.mul_neg, ← M.assoc]

theorem anti_anti {x y z : A} (hy : Anti x y) (hz : Anti x z) : Com x (y * z) := by
  unfold Anti Com at *
  rw [← M.assoc, hy, M.neg_mul, M.assoc, hz, M.mul_neg, M.neg_neg, ← M.assoc]

end Signs

theorem anti_trace {t x : A} (ht : t * t = M.unit) (ha : Anti t x) : M.tr x = 0 := by
  apply M.neg_fix_zero
  unfold Anti at ha
  calc
    M.tr x = M.tr ((t * t) * x) := by rw [ht, M.unit_mul]
    _ = M.tr ((t * x) * t) := by rw [M.assoc, M.cyclic t]
    _ = -M.tr x := by rw [ha, M.neg_mul, M.assoc, ht, M.mul_unit, M.tr_neg]

/-- Move the generator to the right in the trace pairing. -/
theorem rotate (K X Y : A) :
    M.tr (Y * D K X) = M.tr ((Y * X) * K) - M.tr ((X * Y) * K) := by
  unfold D
  rw [M.mul_sub, M.tr_sub, ← M.assoc Y X K, ← M.assoc Y K X,
      M.cyclic (Y * K) X, ← M.assoc X Y K]

theorem witness_relation {i a : ι} {b j : κ} (hia : i ≠ a) (hbj : b ≠ j) (K : A) :
    M.tr (M.U a b * D K (M.G i)) = -M.tr (M.W i a b j * D K (M.L j)) := by
  have h₁ : Anti (M.G i) (M.U a b) := M.anti_com (M.GG hia) (M.GL i b)
  have h₂ : Anti (M.L j) (M.W i a b j) :=
    M.com_anti (M.com_com (M.GL i j).symm (M.GL a j).symm)
      (M.anti_com (M.LL (Ne.symm hbj)) rfl)
  have h₃ : M.W i a b j * M.L j = M.G i * M.U a b := by
    unfold W U
    rw [M.assoc (M.G i * M.G a), M.assoc (M.L b), M.L_sq, M.mul_unit, M.assoc]
  have h₄ : M.U a b * M.G i = -(M.G i * M.U a b) := by
    unfold Anti at h₁
    rw [h₁, M.neg_neg]
  unfold Anti at h₂
  rw [M.rotate, M.rotate, M.neg_sub, h₂, h₃, h₄]

/-- Every first-family sign test commutes with a second-family pair. -/
theorem GL_pair (t : ι) (b j : κ) : Com (M.G t) (M.L b * M.L j) :=
  M.com_com (M.GL t b) (M.GL t j)

theorem first_minus {i a : ι} (hia : i ≠ a) (b j : κ) :
    Anti (M.G i) (M.W i a b j) :=
  M.anti_com (M.com_anti rfl (M.GG hia)) (M.GL_pair i b j)

theorem second_minus {i a : ι} (hia : i ≠ a) (b j : κ) :
    Anti (M.G a) (M.W i a b j) :=
  M.anti_com (M.anti_com (M.GG (Ne.symm hia)) rfl) (M.GL_pair a b j)

theorem others_plus {i a t : ι} (hti : t ≠ i) (hta : t ≠ a) (b j : κ) :
    Com (M.G t) (M.W i a b j) :=
  M.com_com (M.anti_anti (M.GG hti) (M.GG hta)) (M.GL_pair t b j)

/-- Empty sign support cannot pair with the witness. -/
theorem empty_zero {i a : ι} (hia : i ≠ a) (b j : κ)
    {Y : A} (hY : Com (M.G i) Y) :
    M.tr (M.W i a b j * Y) = 0 :=
  M.anti_trace (M.G_sq i) (M.anti_com (M.first_minus hia b j) hY)

/-- A nonzero pairing with a singleton monomial forces precisely three indices. -/
theorem singleton_forces_third {i a : ι} (hia : i ≠ a) (b j : κ)
    (c : ι) {Y : A} (hc : Com (M.G c) Y)
    (ht : ∀ t, t ≠ c → Anti (M.G t) Y)
    (hne : M.tr (M.W i a b j * Y) ≠ 0) :
    Third i a c := by
  have hic : i ≠ c := by
    intro h
    subst c
    exact hne (M.empty_zero hia b j hc)
  have hac : a ≠ c := by
    intro h
    subst c
    exact hne (M.anti_trace (M.G_sq a) (M.anti_com (M.second_minus hia b j) hc))
  refine ⟨hia,hic,hac,?_⟩
  intro t
  by_cases hi : t = i
  · exact Or.inl hi
  by_cases ha : t = a
  · exact Or.inr (Or.inl ha)
  by_cases he : t = c
  · exact Or.inr (Or.inr he)
  exact False.elim (hne (M.anti_trace (M.G_sq t)
    (M.com_anti (M.others_plus hi ha b j) (ht t he))))

theorem singleton_forces_three {i a : ι} (hia : i ≠ a) (b j : κ)
    (c : ι) {Y : A} (hc : Com (M.G c) Y)
    (ht : ∀ t, t ≠ c → Anti (M.G t) Y)
    (hne : M.tr (M.W i a b j * Y) ≠ 0) :
    ExactlyThree ι :=
  ⟨i, a, c, M.singleton_forces_third hia b j c hc ht hne⟩

theorem singleton_zero {i a : ι} (hia : i ≠ a) (b j : κ)
    (c : ι) {Y : A} (hc : Com (M.G c) Y)
    (ht : ∀ t, t ≠ c → Anti (M.G t) Y)
    (h3 : ¬ ExactlyThree ι) : M.tr (M.W i a b j * Y) = 0 :=
  Classical.byContradiction fun h => h3 (M.singleton_forces_three hia b j c hc ht h)

/-- Trace pairing against the entire assumed span vanishes outside dimension 3. -/
theorem span_zero {i a : ι} (hia : i ≠ a) (b j : κ)
    (h3 : ¬ ExactlyThree ι) {Y : A} (hY : M.Span Y) :
    M.tr (M.W i a b j * Y) = 0 := by
  induction hY with
  | one =>
    apply M.empty_zero hia b j
    unfold Com
    rw [M.mul_unit, M.unit_mul]
  | g c =>
    exact M.singleton_zero hia b j c rfl (fun _ h => M.GG h) h3
  | l d =>
    exact M.empty_zero hia b j (M.GL i d)
  | gl c d =>
    exact M.singleton_zero hia b j c (M.com_com rfl (M.GL c d))
      (fun t h => M.anti_com (M.GG h) (M.GL t d)) h3
  | add _ _ hx hy => rw [M.mul_add, M.tr_add, hx, hy, M.zero_add_zero]
  | scale r _ hx => rw [M.mul_scale, M.tr_scale, hx, M.scale_zero]

theorem forces_three {i a : ι} {b j : κ} (hia : i ≠ a) (hbj : b ≠ j) (K : A)
    (hspan : M.Span (D K (M.L j))) (hne : M.tr (M.U a b * D K (M.G i)) ≠ 0) :
    ExactlyThree ι := by
  apply Classical.byContradiction
  intro h3
  apply hne
  rw [M.witness_relation hia hbj, M.span_zero hia b j h3 hspan, M.neg_zero]

/-- Exchange which generators are called G and L. -/
def swap : Model κ ι A R where
  unit := M.unit
  scale := M.scale
  tr := M.tr
  G := M.L
  L := M.G
  assoc := M.assoc
  unit_mul := M.unit_mul
  mul_unit := M.mul_unit
  neg_mul := M.neg_mul
  mul_neg := M.mul_neg
  neg_neg := M.neg_neg
  mul_add := M.mul_add
  mul_sub := M.mul_sub
  mul_scale := M.mul_scale
  cyclic := M.cyclic
  tr_add := M.tr_add
  tr_sub := M.tr_sub
  tr_neg := M.tr_neg
  tr_scale := M.tr_scale
  zero_add_zero := M.zero_add_zero
  sub_self := M.sub_self
  scale_zero := M.scale_zero
  neg_zero := M.neg_zero
  neg_sub := M.neg_sub
  neg_fix_zero := M.neg_fix_zero
  G_sq := M.L_sq
  L_sq := M.G_sq
  GG := M.LL
  LL := M.GG
  GL t c := (M.GL c t).symm

theorem swap_W (i a : ι) (b j : κ) : M.swap.W b j i a = M.W i a b j :=
  M.com_com (M.GL_pair i b j).symm (M.GL_pair a b j).symm

/-- A linear combination with a nonzero pairing needs a mixed monomial. -/
theorem mixed_term {i a : ι} {b j : κ} (hia : i ≠ a) (hbj : b ≠ j)
    {Y : A} (hY : M.Span Y) (hne : M.tr (M.W i a b j * Y) ≠ 0) :
    ∃ c d, M.tr (M.W i a b j * (M.G c * M.L d)) ≠ 0 := by
  induction hY with
  | one =>
    exfalso
    apply hne
    apply M.empty_zero hia b j
    unfold Com
    rw [M.mul_unit, M.unit_mul]
  | g c =>
    exfalso
    apply hne
    rw [← M.swap_W i a b j]
    exact M.swap.empty_zero hbj i a (M.swap.GL b c)
  | l d => exact False.elim (hne (M.empty_zero hia b j (M.GL i d)))
  | gl c d => exact ⟨c,d,hne⟩
  | @add x y _ _ hx hy =>
    by_cases h : M.tr (M.W i a b j * x) = 0
    · apply hy
      intro hy0
      apply hne
      rw [M.mul_add, M.tr_add, h, hy0, M.zero_add_zero]
    · exact hx h
  | scale r _ hx =>
    apply hx
    intro h
    apply hne
    rw [M.mul_scale, M.tr_scale, h, M.scale_zero]

theorem mixed_axes {i a c : ι} {b j d : κ} (hia : i ≠ a) (hbj : b ≠ j)
    (hne : M.tr (M.W i a b j * (M.G c * M.L d)) ≠ 0) :
    Third i a c ∧ Third b j d := by
  constructor
  · exact M.singleton_forces_third hia b j c (M.com_com rfl (M.GL c d))
      (fun t h => M.anti_com (M.GG h) (M.GL t d)) hne
  · have hs : M.swap.tr (M.swap.W b j i a * (M.swap.G d * M.swap.L c)) ≠ 0 := by
      change M.tr (M.swap.W b j i a * (M.L d * M.G c)) ≠ 0
      rw [M.swap_W, (M.GL c d).symm]
      exact hne
    exact M.swap.singleton_forces_third hbj i a d (M.swap.com_com rfl (M.swap.GL d c))
      (fun t h => M.swap.anti_com (M.swap.GG h) (M.swap.GL t c)) hs

/-- The surviving axes are forced in both families. -/
theorem surviving_axes {i a : ι} {b j : κ} (hia : i ≠ a) (hbj : b ≠ j) (K : A)
    (hspan : M.Span (D K (M.L j))) (hne : M.tr (M.U a b * D K (M.G i)) ≠ 0) :
    ∃ c d, Third i a c ∧ Third b j d ∧ M.tr (M.W i a b j * (M.G c * M.L d)) ≠ 0 := by
  have h : M.tr (M.W i a b j * D K (M.L j)) ≠ 0 := by
    intro h0
    apply hne
    rw [M.witness_relation hia hbj, h0, M.neg_zero]
  obtain ⟨c,d,hcd⟩ := M.mixed_term hia hbj hspan h
  have haxes := M.mixed_axes hia hbj hcd
  exact ⟨c,d,haxes.1,haxes.2,hcd⟩

theorem both_three {i a : ι} {b j : κ} (hia : i ≠ a) (hbj : b ≠ j) (K : A)
    (hspan : M.Span (D K (M.L j))) (hne : M.tr (M.U a b * D K (M.G i)) ≠ 0) :
    ExactlyThree ι ∧ ExactlyThree κ := by
  obtain ⟨c,d,hc,hd,_⟩ := M.surviving_axes hia hbj K hspan hne
  exact ⟨⟨i,a,c,hc⟩,⟨b,j,d,hd⟩⟩

theorem nonparallel {i a : ι} {b : κ} (K : A)
    (hne : M.tr (M.U a b * D K (M.G i)) ≠ 0) : i ≠ a := by
  intro hi
  subst a
  have h : Com (M.G i) (M.U i b) := M.com_com rfl (M.GL i b)
  unfold Com at h
  apply hne
  rw [M.rotate, h, M.sub_self]

theorem regroup (i a c : ι) (b j d : κ) :
    M.W i a b j * (M.G c * M.L d) =
    ((M.G i * M.G a) * M.G c) * ((M.L b * M.L j) * M.L d) := by
  rw [← M.assoc (M.W i a b j) (M.G c) (M.L d)]
  unfold W
  rw [M.assoc (M.G i * M.G a) (M.L b * M.L j) (M.G c),
    (M.GL_pair c b j).symm, ← M.assoc (M.G i * M.G a) (M.G c),
    M.assoc ((M.G i * M.G a) * M.G c)]

theorem triple_trace {i a : ι} {b j : κ} (hbj : b ≠ j) (K : A)
    (hspan : M.Span (D K (M.L j))) (hne : M.tr (M.U a b * D K (M.G i)) ≠ 0) :
    ∃ c d, Third i a c ∧ Third b j d ∧
      M.tr (((M.G i * M.G a) * M.G c) * ((M.L b * M.L j) * M.L d)) ≠ 0 := by
  obtain ⟨c,d,hc,hd,h⟩ := M.surviving_axes (M.nonparallel K hne) hbj K hspan hne
  rw [M.regroup] at h
  exact ⟨c,d,hc,hd,h⟩

/-- When both families have the same index type, one nonzero mixed derivative
    and closure on the L generators suffice. Neither an index count nor
    distinctness of any indices is a premise of this theorem. -/
theorem same_index_dimension (N : Model ι ι A R) (K : A)
    (hspan : ∀ j, N.Span (D K (N.L j)))
    (hinteraction : ∃ i a b, N.tr (N.U a b * D K (N.G i)) ≠ 0) :
    ExactlyThree ι := by
  obtain ⟨i,a,b,hne⟩ := hinteraction
  have hia := N.nonparallel K hne
  by_cases hb : b = i
  · have hba : b ≠ a := by rw [hb]; exact hia
    exact N.forces_three hia hba K (hspan a) hne
  · exact N.forces_three hia hb K (hspan i) hne

end Model

/-- Explicit three-element bijection in the standard finite index language. -/
theorem enumerate {ι : Type} (h : ExactlyThree ι) :
    ∃ f : Fin 3 → ι, (∀ k l, f k = f l → k = l) ∧ ∀ t, ∃ k, f k = t := by
  obtain ⟨i,a,c,hia,hic,hac,cover⟩ := h
  let f : Fin 3 → ι := fun k => if k = 0 then i else if k = 1 then a else c
  have cases3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by
    intro k
    omega
  refine ⟨f,?_,?_⟩
  · intro k l
    rcases cases3 k with h | h | h <;> subst k <;>
      rcases cases3 l with h | h | h <;> subst l <;>
      simp [f, hia, hic, hac, Ne.symm hia, Ne.symm hic, Ne.symm hac]
  · intro t
    rcases cover t with h | h | h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩

end Distinctions.Observer.Witness
