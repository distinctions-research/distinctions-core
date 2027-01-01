module

public import Std

@[expose] public section

/-!
Witnesses forced by an order-preserving renewal. Self-contained, Std only.
The two families may even have different index types.
-/
namespace Distinctions.Observer.WitnessAccess

def Third {ι : Type} (i a c : ι) : Prop :=
  i ≠ a ∧ i ≠ c ∧ a ≠ c ∧ ∀ t, t = i ∨ t = a ∨ t = c

def ExactlyThree (ι : Type) : Prop := ∃ i a c : ι, Third i a c

variable {ι κ A R : Type}
variable [Zero A] [Mul A] [Add A] [Sub A] [Neg A]
variable [Mul R] [Add R] [Sub R] [Neg R] [Zero R]

def Com (x y : A) : Prop := x * y = y * x
def Anti (x y : A) : Prop := x * y = -(y * x)

/-- The particular algebra, scalar, trace and generator laws needed below. -/
structure Model (ι κ A R : Type)
    [Zero A] [Mul A] [Add A] [Sub A] [Neg A]
    [Mul R] [Add R] [Sub R] [Neg R] [Zero R] where
  unit : A
  scale : R → A → A
  tr : A → R
  adj : A → A
  add_mul : ∀ x y z : A, (x + y) * z = x * z + y * z
  add_neg : ∀ x : A, x + (-x) = 0
  add_comm : ∀ x y : A, x + y = y + x
  plus_assoc : ∀ x y z : A, (x + y) + z = x + (y + z)
  add_zero : ∀ x : A, x + 0 = x
  balance : ∀ x y : A, (x + y) + (x + (-y)) = x + x
  cancel : ∀ x y z : A, x + y = x + z → y = z
  half : ∀ x y : A, x + x = y + y → x = y
  reverse : ∀ x y : A, adj (x * y) = adj y * adj x
  adj_neg : ∀ x : A, adj (-x) = -(adj x)
  adj_unit : adj unit = unit
  zero_coin : ∀ r : R, 0 + r = r
  coin : ∀ r : R, r + 0 = r
  add_neg_R : ∀ r : R, r + (-r) = 0
  norm : tr unit ≠ 0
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
  G_self : ∀ t, adj (G t) = G t
  L_self : ∀ t, adj (L t) = L t
  G_sq : ∀ t, G t * G t = unit
  L_sq : ∀ t, L t * L t = unit
  GG : ∀ {t c}, t ≠ c → Anti (G t) (G c)
  LL : ∀ {t c}, t ≠ c → Anti (L t) (L c)
  GL : ∀ t c, Com (G t) (L c)

namespace Model
variable (M : Model ι κ A R)

def U (a : ι) (b : κ) : A := M.G a * M.L b
def W (i a : ι) (b j : κ) : A := (M.G i * M.G a) * (M.L b * M.L j)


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

/-- Exchange which generators are called G and L. -/
def swap : Model κ ι A R where
  unit := M.unit
  scale := M.scale
  tr := M.tr
  adj := M.adj
  add_mul := M.add_mul
  add_neg := M.add_neg
  plus_assoc := M.plus_assoc
  add_comm := M.add_comm
  add_zero := M.add_zero
  balance := M.balance
  cancel := M.cancel
  half := M.half
  reverse := M.reverse
  adj_neg := M.adj_neg
  adj_unit := M.adj_unit
  zero_coin := M.zero_coin
  coin := M.coin
  add_neg_R := M.add_neg_R
  norm := M.norm
  G_self := M.L_self
  L_self := M.G_self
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


def Sharp (x : A) := M.adj x = x ∧ x * x = M.unit

theorem sharp_unit : M.Sharp M.unit := ⟨M.adj_unit, M.unit_mul _⟩

theorem sharp_G (i : ι) : M.Sharp (M.G i) := ⟨M.G_self i, M.G_sq i⟩

theorem sharp_L (j : κ) : M.Sharp (M.L j) := ⟨M.L_self j, M.L_sq j⟩

theorem sharp_neg {x : A} (h : M.Sharp x) : M.Sharp (-x) := by
  constructor
  · rw [M.adj_neg, h.1]
  · rw [M.neg_mul, M.mul_neg, M.neg_neg, h.2]

theorem sharp_mul {x y : A} (hx : M.Sharp x) (hy : M.Sharp y)
    (h : Com x y) : M.Sharp (x*y) := by
  unfold Com at h
  constructor
  · rw [M.reverse, hx.1, hy.1, h]
  · rw [M.assoc, ← M.assoc y x y, ← h, M.assoc x y y, hy.2, M.mul_unit, hx.2]

theorem sharp_U (i : ι) (j : κ) : M.Sharp (M.U i j) :=
  M.sharp_mul (M.sharp_G i) (M.sharp_L j) (M.GL i j)

theorem U_mul_U (i a : ι) (b j : κ) :
    M.U i b * M.U a j = M.W i a b j := by
  unfold U W
  rw [M.assoc, ← M.assoc (M.L b), (M.GL a b).symm, M.assoc (M.G a), ← M.assoc]

theorem U_com {i a : ι} {b j : κ} (hia : i ≠ a) (hbj : b ≠ j) :
    Com (M.U i b) (M.U a j) := by
  unfold Com
  rw [M.U_mul_U, M.U_mul_U]
  unfold W
  have ha := M.GG hia
  have hb := M.LL hbj
  unfold Anti at ha hb
  rw [ha, hb, M.neg_mul, M.mul_neg, M.neg_neg]

theorem sharp_W {i a : ι} {b j : κ} (hia : i ≠ a) (hbj : b ≠ j) :
    M.Sharp (M.W i a b j) := by
  rw [← M.U_mul_U]
  exact M.sharp_mul (M.sharp_U i b) (M.sharp_U a j) (M.U_com hia hbj)

/-- Cone axioms used in the corner argument. Null-sum holds for positive
    semidefinite matrices by testing each column of the right multiplier. -/
structure Renewal where
  Q : A → A
  pos : A → Prop
  unital : Q M.unit = M.unit
  additive : ∀ x y, Q (x+y) = Q x + Q y
  positive : ∀ x, pos x → pos (Q x)
  unsharp : ∀ x, M.Sharp x → pos (M.unit + x)
  corner : ∀ x y, M.Sharp x → M.Sharp y → Com x y →
    pos ((M.unit + x) * (M.unit + y))
  null_sum : ∀ x y v, pos x → pos y → (x+y)*v = 0 → x*v = 0

namespace Renewal
variable {M : Model ι κ A R} (P : M.Renewal)

theorem fixed_neg {x : A} (hx : P.Q x = x) : P.Q (-x) = -x := by
  have h0 : P.Q 0 = 0 := by
    apply M.cancel (P.Q 0)
    rw [← P.additive, M.add_zero, M.add_zero]
  apply M.cancel x
  calc
    x + P.Q (-x) = P.Q x + P.Q (-x) := by rw [hx]
    _ = P.Q (x + -x) := (P.additive _ _).symm
    _ = x + -x := by rw [M.add_neg, h0]

theorem corner_zero {x y : A} (sx : M.Sharp x) (sy : M.Sharp y)
    (h : Com x y) (hx : P.Q x = x) :
    P.Q ((M.unit+x)*(M.unit+y)) * (M.unit+ -x) = 0 := by
  have hc : Com x (-y) := by
    unfold Com at *
    rw [M.mul_neg, M.neg_mul, h]
  have h0 : (M.unit+x)*(M.unit+ -x) = 0 := by
    rw [M.mul_add, M.mul_unit, M.mul_neg, M.add_mul, M.unit_mul, sx.2]
    rw [M.add_comm x M.unit, M.add_neg]
  apply P.null_sum _ _ _ (P.positive _ (P.corner x y sx sy h))
    (P.positive _ (P.corner x (-y) sx (M.sharp_neg sy) hc))
  rw [← P.additive, ← M.mul_add, M.balance, M.mul_add (M.unit+x) M.unit M.unit, M.mul_unit,
    P.additive, P.additive, P.unital, hx, M.add_mul, h0, M.add_zero]

theorem fixed_corner {x y : A} (sx : M.Sharp x) (sy : M.Sharp y)
    (h : Com x y) (hx : P.Q x = x) (hy : P.Q y = y) :
    P.Q ((M.unit+x)*(M.unit+y)) = (M.unit+x)*(M.unit+y) := by
  let T := (M.unit+x)*(M.unit+y)
  let V := (M.unit+ -x)*(M.unit+y)
  have hc : Com (-x) y := by
    unfold Com at *
    rw [M.neg_mul, M.mul_neg, h]
  have hT : P.Q T * (M.unit+ -x) = 0 := P.corner_zero sx sy h hx
  have hV : P.Q V * (M.unit+x) = 0 := by
    have hh := P.corner_zero (M.sharp_neg sx) sy hc (P.fixed_neg hx)
    rw [M.neg_neg] at hh
    exact hh
  have hsum : P.Q T + P.Q V = (M.unit+y) + (M.unit+y) := by
    unfold T V
    rw [← P.additive, ← M.add_mul, M.balance, M.add_mul, M.unit_mul,
      P.additive, P.additive, P.unital, hy]
  have rev : (M.unit+y)*(M.unit+x) = T := by
    unfold T Com at *
    rw [M.add_mul, M.add_mul M.unit x, M.unit_mul, M.unit_mul,
      M.mul_add y, M.mul_add x, M.mul_unit, M.mul_unit, h, ← M.plus_assoc _ y, ← M.plus_assoc _ x, M.plus_assoc M.unit x, M.plus_assoc M.unit y, M.add_comm x y]
  apply M.half
  calc
    P.Q T + P.Q T = P.Q T * (M.unit+M.unit) := by rw [M.mul_add, M.mul_unit]
    _ = P.Q T * (M.unit+x) := by
      rw [← M.balance M.unit x, M.mul_add, hT, M.add_zero]
    _ = (P.Q T + P.Q V) * (M.unit+x) := by rw [M.add_mul, hV, M.add_zero]
    _ = T + T := by rw [hsum, M.add_mul, rev]

theorem fixed_mul {x y : A} (sx : M.Sharp x) (sy : M.Sharp y)
    (h : Com x y) (hx : P.Q x = x) (hy : P.Q y = y) :
    P.Q (x*y) = x*y := by
  have hc := P.fixed_corner sx sy h hx hy
  rw [M.add_mul, M.unit_mul, M.mul_add, M.mul_unit, P.additive,
    P.additive, P.unital, hy, P.additive, hx] at hc
  exact M.cancel _ _ _ (M.cancel _ _ _ hc)

structure Survives : Prop where
  g : ∀ i, P.Q (M.G i) = M.G i
  l : ∀ j, P.Q (M.L j) = M.L j

theorem keep_U (S : P.Survives) (i : ι) (b : κ) : P.Q (M.U i b) = M.U i b :=
  P.fixed_mul (M.sharp_G i) (M.sharp_L b) (M.GL i b) (S.g i) (S.l b)

theorem keep_W (S : P.Survives) {i a : ι} {b j : κ} (hia : i ≠ a) (hbj : b ≠ j) :
    P.Q (M.W i a b j) = M.W i a b j := by
  rw [← M.U_mul_U]
  exact P.fixed_mul (M.sharp_U i b) (M.sharp_U a j) (M.U_com hia hbj)
    (P.keep_U S i b) (P.keep_U S a j)

/-- The two positive operators are written before dividing by tr(I). -/
structure Hidden (x : A) : Prop where
  sharp : M.Sharp x
  fixed : P.Q x = x
  plus : P.pos (M.unit+x)
  minus : P.pos (M.unit+ -x)
  normalize : M.tr (M.unit+x) = M.tr M.unit ∧ M.tr (M.unit+ -x) = M.tr M.unit
  agree : ∀ y, M.Span y → M.tr ((M.unit+x)*y) = M.tr ((M.unit+ -x)*y)
  yes : M.tr ((M.unit+x)*P.Q x) = M.tr M.unit
  no : M.tr ((M.unit+ -x)*P.Q x) = -M.tr M.unit
  apart : M.tr ((M.unit+x)*P.Q x) ≠ M.tr ((M.unit+ -x)*P.Q x)

theorem hidden_W (S : P.Survives) {i a : ι} {b j : κ} (hia : i ≠ a) (hbj : b ≠ j)
    (h3 : ¬ExactlyThree ι) : P.Hidden (M.W i a b j) := by
  let w := M.W i a b j
  have sw : M.Sharp w := M.sharp_W hia hbj
  have qw : P.Q w = w := P.keep_W S hia hbj
  have tw : M.tr w = 0 := M.anti_trace (M.G_sq i) (M.first_minus hia b j)
  have yes : M.tr ((M.unit+w)*P.Q w) = M.tr M.unit := by
    rw [qw, M.add_mul, M.unit_mul, sw.2, M.tr_add, tw, M.zero_coin]
  have no : M.tr ((M.unit+ -w)*P.Q w) = -M.tr M.unit := by
    rw [qw, M.add_mul, M.unit_mul, M.neg_mul, sw.2, M.tr_add, tw, M.tr_neg, M.zero_coin]
  refine ⟨sw,qw,P.unsharp _ sw,P.unsharp _ (M.sharp_neg sw),?_,?_,yes,no,?_⟩
  · change M.tr (M.unit+w) = _ ∧ M.tr (M.unit+ -w) = _
    rw [M.tr_add, M.tr_add, M.tr_neg, tw, M.neg_zero, M.coin]
    exact ⟨rfl,rfl⟩
  · intro y hy
    have orth : M.tr (w*y) = 0 := M.span_zero hia b j h3 hy
    change M.tr ((M.unit+w)*y) = M.tr ((M.unit+ -w)*y)
    rw [M.add_mul, M.add_mul, M.neg_mul, M.tr_add, M.tr_add, M.tr_neg, orth, M.neg_zero]
  · change M.tr ((M.unit+w)*P.Q w) ≠ M.tr ((M.unit+ -w)*P.Q w)
    rw [yes, no]
    exact fun h => M.norm (M.neg_fix_zero _ h)

theorem dimension_of_no_hidden (S : P.Survives) {i a : ι} {b j : κ}
    (hia : i ≠ a) (hbj : b ≠ j) (clean : ∀ x, ¬P.Hidden x) : ExactlyThree ι :=
  Classical.byContradiction fun h3 => clean _ (P.hidden_W S hia hbj h3)

end Renewal

/-! Equivariance under the simultaneous parities gives a second proof. -/
section Parity
variable (N : Model ι ι A R)

theorem com_transport (X H : A) (F : A → A)
    (sq : H*H = N.unit) (eqv : F (H*X*H) = H*F X*H) (h : Com H X) :
    Com H (F X) := by
  unfold Com at *
  rw [h, N.assoc X H H, sq, N.mul_unit] at eqv
  calc
    H * F X = (H * F X * H) * H := by rw [N.assoc (H * F X) H H, sq, N.mul_unit]
    _ = F X * H := by rw [← eqv]

theorem anti_transport (X H : A) (F : A → A)
    (sq : H*H = N.unit) (eqv : F (H*X*H) = H*F X*H)
    (neg : F (-X) = -F X) (h : Anti H X) :
    Anti H (F X) := by
  unfold Anti at *
  rw [h, N.neg_mul, N.assoc X H H, sq, N.mul_unit, neg] at eqv
  calc
    H * F X = (H * F X * H) * H := by rw [N.assoc (H * F X) H H, sq, N.mul_unit]
    _ = -(F X * H) := by rw [← eqv, N.neg_mul]

theorem parity_G_same (i : ι) : Com (N.U i i) (N.G i) :=
  (N.com_com rfl (N.GL i i)).symm

theorem parity_G_other {t i : ι} (ht : t ≠ i) : Anti (N.U t t) (N.G i) := by
  unfold U Anti
  have h := N.GG ht
  unfold Anti at h
  rw [N.assoc (N.G t), (N.GL i t).symm, ← N.assoc (N.G t), h, N.neg_mul, N.assoc]

theorem parity_L_same (i : ι) : Com (N.U i i) (N.L i) :=
  (N.com_com (N.GL i i).symm rfl).symm

theorem parity_L_other {t i : ι} (ht : t ≠ i) : Anti (N.U t t) (N.L i) := by
  unfold U Anti
  have h := N.LL ht
  unfold Anti at h
  rw [N.assoc (N.G t), h, N.mul_neg, ← N.assoc (N.G t), N.GL t i, N.assoc]

theorem parity_comm (t a : ι) : Com (N.U t t) (N.U a a) := by
  by_cases h : t = a
  · rw [h]; rfl
  · exact N.U_com h h

/-- Only the action on G_i and its negative is used. -/
theorem parity_dimension {F : A → A} {i a b : ι}
    (other : ∃ t : ι, t ≠ i)
    (neg : F (-N.G i) = -F (N.G i))
    (eqv : ∀ t, F (N.U t t * N.G i * N.U t t) = N.U t t * F (N.G i) * N.U t t)
    (signal : N.tr (F (N.G i) * N.U a b) ≠ 0) : Third i a b := by
  have same : Com (N.U i i) (F (N.G i)) :=
    N.com_transport _ _ _ (N.sharp_U i i).2 (eqv i) (N.parity_G_same i)
  have diff (t) (ht : t ≠ i) : Anti (N.U t t) (F (N.G i)) :=
    N.anti_transport _ _ _ (N.sharp_U t t).2 (eqv t) neg (N.parity_G_other ht)
  have hab : a ≠ b := by
    intro h
    subst b
    obtain ⟨t,hti⟩ := other
    exact signal (N.anti_trace (N.sharp_U t t).2 (N.anti_com (diff t hti) (N.parity_comm t a)))
  have hia : i ≠ a := by
    intro h
    subst a
    have hu : Anti (N.U i i) (N.U i b) :=
      N.com_anti (N.parity_G_same i) (N.parity_L_other hab)
    exact signal (N.anti_trace (N.sharp_U i i).2 (N.com_anti same hu))
  have hib : i ≠ b := by
    intro h
    subst b
    have hu : Anti (N.U i i) (N.U a i) :=
      N.anti_com (N.parity_G_other (Ne.symm hab)) (N.parity_L_same i)
    exact signal (N.anti_trace (N.sharp_U i i).2 (N.com_anti same hu))
  refine ⟨hia,hib,hab,?_⟩
  intro t
  by_cases hi : t = i
  · exact Or.inl hi
  by_cases ha : t = a
  · exact Or.inr (Or.inl ha)
  by_cases hb : t = b
  · exact Or.inr (Or.inr hb)
  exact False.elim (signal (N.anti_trace (N.sharp_U t t).2
    (N.anti_com (diff t hi) (N.U_com ha hb))))

end Parity

/-! Pairwise orthogonal fixed observables. -/
def letter : Option ι → A
  | none => M.unit
  | some i => M.G i

def report (p : Option ι × Option κ) : A := M.letter p.1 * M.swap.letter p.2

theorem letter_comm (x : Option ι) (y : Option κ) :
    Com (M.letter x) (M.swap.letter y) := by
  cases x with
  | none => exact (M.unit_mul _).trans (M.mul_unit _).symm
  | some i =>
    cases y with
    | none => exact (M.mul_unit _).trans (M.unit_mul _).symm
    | some j => exact M.GL i j

theorem swap_report (x : Option ι) (y : Option κ) :
    M.swap.report (y,x) = M.report (x,y) :=
  (M.letter_comm x y).symm

theorem sharp_letter (x : Option ι) : M.Sharp (M.letter x) := by
  cases x with
  | none => exact M.sharp_unit
  | some i => exact M.sharp_G i

theorem sharp_report (p : Option ι × Option κ) : M.Sharp (M.report p) :=
  M.sharp_mul (M.sharp_letter _) (M.swap.sharp_letter _) (M.letter_comm _ _)

theorem report_in (p : Option ι × Option κ) : M.Span (M.report p) := by
  rcases p with ⟨_ | i, _ | j⟩
  · change M.Span (M.unit * M.unit)
    rw [M.unit_mul]
    exact .one
  · change M.Span (M.unit * M.L j)
    rw [M.unit_mul]
    exact .l j
  · change M.Span (M.G i * M.unit)
    rw [M.mul_unit]
    exact .g i
  · exact .gl i j

theorem keep_report (P : M.Renewal) (S : P.Survives) (p : Option ι × Option κ) :
    P.Q (M.report p) = M.report p := by
  apply P.fixed_mul (M.sharp_letter _) (M.swap.sharp_letter _) (M.letter_comm _ _)
  · cases p.1 with
    | none => exact P.unital
    | some i => exact S.g i
  · cases p.2 with
    | none => exact P.unital
    | some j => exact S.l j

theorem report_positive (t : ι) (x : Option ι) (y : Option κ)
    (h : x = none ∨ x = some t) : Com (M.G t) (M.report (x,y)) := by
  apply M.com_com _ (M.letter_comm (some t) y)
  rcases h with he | he <;> subst x
  · exact (M.mul_unit _).trans (M.unit_mul _).symm
  · rfl

theorem report_negative {t i : ι} (h : t ≠ i) (y : Option κ) :
    Anti (M.G t) (M.report (some i,y)) :=
  M.anti_com (M.GG h) (M.letter_comm (some t) y)

theorem report_left (other : ∀ i : ι, ∃ t, t ≠ i)
    {x x' : Option ι} (h : x ≠ x') (y y' : Option κ) :
    M.tr (M.report (x,y) * M.report (x',y')) = 0 := by
  rcases x with _ | i <;> rcases x' with _ | j
  · exact False.elim (h rfl)
  · obtain ⟨t,ht⟩ := other j
    exact M.anti_trace (M.G_sq t) (M.com_anti
      (M.report_positive t none y (Or.inl rfl)) (M.report_negative ht y'))
  · obtain ⟨t,ht⟩ := other i
    exact M.anti_trace (M.G_sq t) (M.anti_com
      (M.report_negative ht y) (M.report_positive t none y' (Or.inl rfl)))
  · have hij : i ≠ j := fun he => h (congrArg some he)
    exact M.anti_trace (M.G_sq i) (M.com_anti
      (M.report_positive i (some i) y (Or.inr rfl)) (M.report_negative hij y'))

theorem report_orth (oG : ∀ i : ι, ∃ t, t ≠ i) (oL : ∀ j : κ, ∃ t, t ≠ j)
    {p q : Option ι × Option κ} (h : p ≠ q) :
    M.tr (M.report p * M.report q) = 0 := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨z,w⟩
  by_cases hx : x = z
  · have hy : y ≠ w := fun he => h (Prod.ext hx he)
    rw [←M.swap_report, ←M.swap_report z w]
    exact M.swap.report_left oL hy x z
  · exact M.report_left oG hx y w

theorem W_orth {i a c : ι} {b j t : κ} (hia : i ≠ a) (hbj : b ≠ j)
    (h : a ≠ c ∨ j ≠ t) : M.tr (M.W i a b j * M.W i c b t) = 0 := by
  rcases h with hx | hy
  · exact M.anti_trace (M.G_sq a)
      (M.anti_com (M.second_minus hia b j) (M.others_plus (Ne.symm hia) hx b t))
  · rw [← M.swap_W, ← M.swap_W i c b t]
    exact M.swap.anti_trace (M.L_sq j)
      (M.swap.anti_com (M.swap.second_minus hbj i a)
        (M.swap.others_plus (Ne.symm hbj) hy i c))

end Model

/-- Explicit finite injections, with no cardinality library. -/
structure Pack (n : Nat) (B : Type) where
  get : Fin n → B
  inj : ∀ {i j}, get i = get j → i = j

namespace Pack
variable {n m : Nat} {B C : Type}

def base (n : Nat) : Pack n (Fin n) := ⟨fun i => i, fun h => h⟩

def opt (n : Nat) : Pack (n+1) (Option (Fin n)) where
  get := Fin.cases none some
  inj := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp

def prod (X : Pack n B) (Y : Pack m C) : Pack (n*m) (B × C) := by
  by_cases hm : 0 < m
  · let l (i : Fin (n*m)) : Fin n := ⟨i.val/m, (Nat.div_lt_iff_lt_mul hm).2 i.isLt⟩
    let r (i : Fin (n*m)) : Fin m := ⟨i.val%m, Nat.mod_lt _ hm⟩
    refine ⟨fun i => (X.get (l i),Y.get (r i)),?_⟩
    intro i j h
    have hl : i.val/m = j.val/m := congrArg Fin.val (X.inj (congrArg Prod.fst h))
    have hr : i.val%m = j.val%m := congrArg Fin.val (Y.inj (congrArg Prod.snd h))
    apply Fin.ext
    calc
      _ = m*(i.val/m) + i.val%m := (Nat.div_add_mod _ _).symm
      _ = m*(j.val/m) + j.val%m := by rw [hl, hr]
      _ = _ := Nat.div_add_mod _ _
  · have hz : m = 0 := by omega
    subst m
    simp only [Nat.mul_zero]
    exact ⟨Fin.elim0, fun {i} => Fin.elim0 i⟩

def sum (X : Pack n B) (Y : Pack m C) : Pack (n+m) (Sum B C) where
  get i := if h : i.val < n then .inl (X.get ⟨i.val,h⟩)
           else .inr (Y.get ⟨i.val-n,by omega⟩)
  inj := by
    intro i j h
    split at h <;> split at h <;> try contradiction
    · have hv : i.val = j.val := congrArg (@Fin.val n) (X.inj (Sum.inl.inj h))
      exact Fin.ext hv
    · have hv : i.val-n = j.val-n := congrArg Fin.val (Y.inj (Sum.inr.inj h))
      omega

end Pack

theorem no_three {d : Nat} (hd : d ≠ 3) : ¬ExactlyThree (Fin d) := by
  rintro ⟨i,a,c,hia,hic,hac,cover⟩
  by_cases h : d < 3
  · omega
  have hh (n : Nat) (hn : n < d) : n = i.val ∨ n = a.val ∨ n = c.val := by
    rcases cover ⟨n,hn⟩ with he | he | he
    · exact Or.inl (congrArg Fin.val he)
    · exact Or.inr (Or.inl (congrArg Fin.val he))
    · exact Or.inr (Or.inr (congrArg Fin.val he))
  have h0 := hh 0 (by omega)
  have h1 := hh 1 (by omega)
  have h2 := hh 2 (by omega)
  have h3 := hh 3 (by omega)
  omega

def listed (d : Nat) := (d+1)*(d+1)

abbrev Label (d : Nat) := Option (Fin d) × Option (Fin d)
abbrev Codes (n : Nat) := Sum (Label (n+1)) (Fin n × Fin n)

def packCodes (n : Nat) : Pack (listed (n+1)+n*n) (Codes n) :=
  ((Pack.opt (n+1)).prod (Pack.opt (n+1))).sum ((Pack.base n).prod (Pack.base n))

namespace Model
variable {n : Nat} (N : Model (Fin (n+1)) (Fin (n+1)) A R)

def word : Codes n → A
  | .inl p => N.report p
  | .inr (i,j) => N.W 0 i.succ 0 j.succ

theorem word_sharp (p : Codes n) : N.Sharp (N.word p) := by
  rcases p with p | ⟨i,j⟩
  · exact N.sharp_report p
  · exact N.sharp_W (Ne.symm (Fin.succ_ne_zero i)) (Ne.symm (Fin.succ_ne_zero j))

theorem word_keep (P : N.Renewal) (S : P.Survives) (p : Codes n) :
    P.Q (N.word p) = N.word p := by
  rcases p with p | ⟨i,j⟩
  · exact N.keep_report P S p
  · exact P.keep_W S (Ne.symm (Fin.succ_ne_zero i)) (Ne.symm (Fin.succ_ne_zero j))

theorem word_orth (hn : 1 ≤ n) (hd : n+1 ≠ 3)
    {p q : Codes n} (h : p ≠ q) : N.tr (N.word p * N.word q) = 0 := by
  rcases p with p | ⟨i,j⟩ <;> rcases q with q | ⟨k,l⟩
  · have o (i : Fin (n+1)) : ∃ t, t ≠ i := by
      by_cases hz : i.val = 0
      · exact ⟨(⟨1,by omega⟩ : Fin (n+1)), by intro e; have he : 1 = i.val := congrArg Fin.val e; omega⟩
      · exact ⟨(⟨0,by omega⟩ : Fin (n+1)), by intro e; have he : 0 = i.val := congrArg Fin.val e; omega⟩
    exact N.report_orth o o (fun he => h (congrArg Sum.inl he))
  · rw [N.cyclic]
    exact N.span_zero (Ne.symm (Fin.succ_ne_zero k)) 0 l.succ (no_three hd) (N.report_in p)
  · exact N.span_zero (Ne.symm (Fin.succ_ne_zero i)) 0 j.succ (no_three hd) (N.report_in q)
  · apply N.W_orth (Ne.symm (Fin.succ_ne_zero i)) (Ne.symm (Fin.succ_ne_zero j))
    by_cases he : i.succ = k.succ
    · exact Or.inr fun hf => h (congrArg Sum.inr (Prod.ext
        (Fin.succ_inj.mp he) (Fin.succ_inj.mp hf)))
    · exact Or.inl he

end Model

namespace Model.Renewal
variable {N : Model ι κ A R} (P : N.Renewal)

/-- Every orthogonal family of fixed sharp operators fits in h slots.
    In a matrix instance one may take h to be the dimension of the image. -/
def FrameBound (h : Nat) : Prop :=
  ∀ (n : Nat) (f : Fin n → A), (∀ i, N.Sharp (f i)) →
      (∀ i, P.Q (f i) = f i) →
      (∀ i j, i ≠ j → N.tr (f i * f j) = 0) → n ≤ h

section Counts
variable {n : Nat} {M : Model (Fin (n+1)) (Fin (n+1)) A R} (T : M.Renewal)

/-- A star of pairs at axis 0 on each side already suffices. -/
theorem extra_count (S : T.Survives) (hn : 1 ≤ n) (hd : n+1 ≠ 3)
    {h : Nat} (cap : T.FrameBound h) :
    listed (n+1) + n*n ≤ h := by
  let f := fun i => M.word ((packCodes n).get i)
  apply cap _ f
  · intro i
    exact M.word_sharp _
  · intro i
    exact M.word_keep T S _
  · intro i j hij
    exact M.word_orth hn hd fun he => hij ((packCodes n).inj he)

theorem nine_gap (S : T.Survives) (hn : 1 ≤ n) (hd : n+1 ≠ 3)
    {h : Nat} (cap : T.FrameBound h) :
    10 * listed (n+1) ≤ 9 * h := by
  have hc := T.extra_count S hn hd cap
  have lin : n+1+1 ≤ 3*n := by omega
  have q := Nat.mul_le_mul lin lin
  have eq : 3*n*(3*n) = 9*(n*n) := by
    rw [Nat.mul_mul_mul_comm]
  rw [eq] at q
  unfold listed at *
  omega

theorem ninety (S : T.Survives) (hn : 1 ≤ n)
    {h : Nat} (cap : T.FrameBound h)
    (efficient : 9*h < 10 * listed (n+1)) : n+1 = 3 := by
  by_cases hd : n+1 = 3
  · exact hd
  · exact False.elim (Nat.not_lt_of_ge (T.nine_gap S hn hd cap) efficient)

theorem without_constant (S : T.Survives) (hn : 1 ≤ n)
    {h : Nat} (cap : T.FrameBound h)
    (efficient : 8*(h-1) < 9 * (listed (n+1)-1)) : n+1 = 3 := by
  by_cases hd : n+1 = 3
  · exact hd
  have hc := T.extra_count S hn hd cap
  have hh : 0 < n*n := Nat.mul_pos (by omega) (by omega)
  have lb : n ≤ n*n := by simpa using Nat.mul_le_mul_left n hn
  unfold listed at *
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hc efficient
  omega

end Counts
end Model.Renewal

theorem endpoint :
    listed 2 = 9 ∧ listed 2 + (2-1)*(2-1) = 10 ∧
    10 * listed 2 = 9 * 10 ∧ 9*(listed 2-1) = 8*(10-1) := by decide


/-! The one-dimensional residual test. For a symmetric involution H,
    a common Jordan eigenvector either anticommutes with H or lies in
    one of its two diagonal blocks. We isolate that elementary spectral
    input and exclude all assignments to the required tests. -/

def Block (H Y : A) := Anti H Y ∨ H*Y = Y ∨ H*Y = -Y

namespace Model
variable (N : Model ι κ A R)

structure Regular (B : Type) [Zero B] [Mul B] [Neg B] : Prop where
  mul_zero : ∀ x, x * (0 : B) = 0
  zero_of_sign : ∀ x : B, x = -x → x = 0

theorem kill {Y H : A} (regu : Regular A) (sq : H*H = N.unit)
    (z : H*Y = 0) : Y = 0 := by
  calc
    Y = (H*H)*Y := by rw [sq, N.unit_mul]
    _ = 0 := by rw [N.assoc, z, regu.mul_zero]

theorem no_plus {H T Y : A} (regu : Regular A) (hy : Y ≠ 0)
    (sq : T*T = N.unit) (ht : Anti H T)
    (sig : Com T Y ∨ Anti T Y) (plus : H*Y = Y) : False := by
  unfold Anti at ht
  have rev : H*(T*Y) = -(T*Y) := by
    rw [←N.assoc, ht, N.neg_mul, N.assoc, plus]
  have same : H*(T*Y) = T*Y := by
    rcases sig with c | a
    · unfold Com at c
      rw [c, ←N.assoc, plus]
    · unfold Anti at a
      rw [a, N.mul_neg, ← N.assoc, plus]
  exact hy (N.kill regu sq (regu.zero_of_sign _ (same.symm.trans rev)))

theorem must_anti {H T Y : A} (regu : Regular A) (hy : Y ≠ 0)
    (sq : T*T = N.unit) (ht : Anti H T)
    (sig : Com T Y ∨ Anti T Y) (ev : Block H Y) : Anti H Y := by
  rcases ev with a | p | m
  · exact a
  · exact False.elim (N.no_plus regu hy sq ht sig p)
  · have ht' : Anti (-H) T := by
      unfold Anti at *
      rw [N.neg_mul, ht, N.mul_neg]
    have hp : (-H)*Y = Y := by rw [N.neg_mul, m, N.neg_neg]
    exact False.elim (N.no_plus regu hy sq ht' sig hp)

/-- A common eigenline for all the listed Jordan tests is impossible.
    The hypotheses supply only the sign-block alternatives. -/
theorem no_residual_line (regu : Regular A) {i a : ι} {b j : κ}
    (hia : i ≠ a) (hbj : b ≠ j) {Y : A} (hy : Y ≠ 0)
    (blocks : ∀ H, N.Span H → N.Sharp H → Block H Y)
    (signs : ∀ H, N.Span H → N.Sharp H → Com H Y ∨ Anti H Y) : False := by
  have ga := signs _ (.g a) (N.sharp_G a)
  have lj := signs _ (.l j) (N.sharp_L j)
  have ag := N.must_anti regu hy (N.G_sq a) (N.GG hia) ga
    (blocks _ (.g i) (N.sharp_G i))
  have al := N.must_anti regu hy (N.L_sq j) (N.LL hbj) lj
    (blocks _ (.l b) (N.sharp_L b))
  have hu : Anti (N.U i b) (N.G a) := by
    unfold U Anti
    have h := N.GG hia
    unfold Anti at h
    rw [N.assoc, (N.GL a b).symm, ←N.assoc, h, N.neg_mul, N.assoc]
  have au := N.must_anti regu hy (N.G_sq a) hu ga
    (blocks _ (.gl i b) (N.sharp_U i b))
  have cu : Com (N.U i b) Y := by
    unfold U Com
    unfold Anti at ag al
    rw [N.assoc, al, N.mul_neg, ←N.assoc, ag, N.neg_mul, N.neg_neg, N.assoc]
  exact hy (N.kill regu (N.sharp_U i b).2 (regu.zero_of_sign _ (au.trans (congrArg Neg.neg cu.symm))))

end Model

namespace Model
variable (M : Model ι κ A R)

theorem twice {H : A} (sq : H*H = M.unit) (X : A) :
    H*(H*X+X*H)+(H*X+X*H)*H =
    (X + H*X*H) + (X + H*X*H) := by
  rw [M.mul_add, M.add_mul, ← M.assoc H H X, M.assoc X H H, sq, M.unit_mul,
    M.mul_unit, ← M.assoc H X H, M.add_comm (H*X*H) X]

/-- A unital Jordan-module identity at a sharp test implies
    conjugation covariance. Only two uses of the identity are required. -/
theorem sandwich {F : A → A} (add : ∀ x y, F (x+y) = F x + F y)
    {H : A} (sq : H*H = M.unit) (X : A)
    (one : F (H*X+X*H) = H*F X+F X*H)
    (two : F (H*(H*X+X*H)+(H*X+X*H)*H) =
      H*F (H*X+X*H) + F (H*X+X*H)*H) :
    F (H*X*H) = H*F X*H := by
  rw [M.twice sq X, add, add, one, M.twice sq (F X)] at two
  exact M.cancel _ _ _ (M.half _ _ two)

theorem parity_from_jordan (N : Model ι ι A R)
    {F : A → A} {i a b : ι}
    (other : ∃ t : ι, t ≠ i)
    (add : ∀ x y, F (x+y) = F x + F y)
    (neg : F (-N.G i) = -F (N.G i))
    (jor : ∀ t X, N.adj X = X →
      F (N.U t t * X + X * N.U t t) = N.U t t * F X + F X * N.U t t)
    (adj_add : ∀ x y, N.adj (x+y) = N.adj x + N.adj y)
    (signal : N.tr (F (N.G i) * N.U a b) ≠ 0) : Third i a b := by
  apply N.parity_dimension other neg _ signal
  intro t
  have sq := N.sharp_U t t
  apply N.sandwich add sq.2 _ (jor t _ (N.G_self i))
  apply jor
  rw [adj_add, N.reverse, N.reverse, sq.1, N.G_self, N.add_comm]

theorem three_slots {N : Model (Fin 3) (Fin 3) A R} (T : N.Renewal) (S : T.Survives)
    {h : Nat} (cap : T.FrameBound h) (efficient : 9*h < 10 * listed 3) :
    h = 16 ∨ h = 17 := by
  let f := (Pack.opt 3).prod (Pack.opt 3)
  have lower : 16 ≤ h := by
    apply cap 16 (fun i => N.report (f.get i))
    · intro i
      exact N.sharp_report _
    · intro i
      exact N.keep_report T S _
    · have o (i : Fin 3) : ∃ t, t ≠ i := by
        by_cases hz : i = 0
        · exact ⟨1, by omega⟩
        · exact ⟨0, Ne.symm hz⟩
      intro i j hij
      exact N.report_orth o o fun he => hij (f.inj he)
  have hv : listed 3 = 16 := rfl
  omega

end Model

end Distinctions.Observer.WitnessAccess

