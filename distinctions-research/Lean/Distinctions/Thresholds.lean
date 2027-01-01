module

public import Std

@[expose] public section
/-!
# Four observed rows transfer one-bit computation

Sources: How many outputs reveal a computation?, §§1, 3–4, and
Local evidence and global computation, §3.7.

We use support containment of four-row views, a consequence of equality
of those multisets. The proof of the exact threshold uses disagreement
edges. Two disjoint edges exhibit a forbidden pattern on four rows.
The resulting broadcasts are explicit parities with fan-out-one local
corrections. Rows and columns can have arbitrary index types. A list of
inputs with true bits represents the input word.

The one-bit converse allows an arbitrary encoder and forced answers,
using just the necessary locality condition on prepending one input.
The encoder constructed in the reverse direction reads only the wired
coordinates. For general alphabets the exact 2m−1 claim requires the
partition of §3. An unconditional but larger bound is given at the end.
-/
namespace Distinctions.Thresholds

variable {I J G : Type}

/-- With output vector f and reference g, at most one row differs. -/
def One (f g : I → Bool) : Prop :=
  ∀ i j, f i ≠ g i → f j ≠ g j → i = j

/-- A wire incidence relation, an unrestricted encoder and local
decoders. Locality is imposed only along one-coordinate changes. -/
structure Protocol (A : J → I → Bool) where
  wire : J → I → Prop
  fanout : ∀ j i k, wire j i → wire j k → i = k
  send : List J → Bool
  forced : List J → Bool → I → Bool
  localAt : ∀ j x b i, ¬ wire j i → forced (j::x) b i = forced x b i
  empty : ∀ i, forced [] (send []) i = false
  step : ∀ j x i, forced (j::x) (send (j::x)) i =
    (A j i ^^ forced x (send x) i)

def flat (S : I → Bool) (b : Bool) (i : I) : Bool := S i && b

/-- A common support with at most one correction on each column. -/
def Center (A : J → I → Bool) (S : I → Bool) : Prop :=
  ∀ j, ∃ b, One (A j) (flat S b)

theorem one_bit_converse {A : J → I → Bool} (P : Protocol A) :
    ∃ S, Center A S := by
  let S := P.forced [] (!P.send [])
  refine ⟨S, fun j => ?_⟩
  have almost : One (A j) (P.forced [] (P.send [j])) := by
    have necessary (i : I) (diff : A j i ≠ P.forced [] (P.send [j]) i) :
        P.wire j i := by
      apply Classical.byContradiction
      intro no
      have e := P.step j [] i
      rw [P.localAt j [] _ i no,P.empty,Bool.xor_false] at e
      exact diff e.symm
    exact fun i k hi hk => P.fanout j i k (necessary i hi) (necessary k hk)
  by_cases eq : P.send [j] = P.send []
  · refine ⟨false, ?_⟩
    rw [eq] at almost
    have h : P.forced [] (P.send []) = flat S false := by
      funext i
      simp [flat,P.empty]
    rwa [← h]
  · refine ⟨true, ?_⟩
    have e : P.send [j] = !P.send [] := by
      cases a : P.send [j] <;> cases b : P.send [] <;> simp_all
    rw [e] at almost
    have h : flat S true = S := by funext i; simp [flat]
    rw [h]
    exact almost

/-- Parity of the entries indexed by an input word. -/
def parity (f : J → Bool) : List J → Bool
  | [] => false
  | j::x => f j ^^ parity f x

theorem parity_split (f g : J → Bool) (x : List J) :
    (parity f x ^^ parity g x) = parity (fun j => f j ^^ g j) x := by
  induction x with
  | nil => rfl
  | cons j x ih =>
    simp only [parity]
    rw [← ih]
    cases f j <;> cases g j <;> cases parity f x <;> cases parity g x <;> rfl

theorem one_bit_encoder {A : J → I → Bool} {S : I → Bool} (h : Center A S) :
    Nonempty (Protocol A) := by
  classical
  let tag : J → Bool := fun j => Classical.choose (h j)
  have good : ∀ j, One (A j) (flat S (tag j)) := fun j => Classical.choose_spec (h j)
  let corr : I → J → Bool := fun i j => A j i ^^ flat S (tag j) i
  let forced := fun (x : List J) (b : Bool) (i : I) => flat S b i ^^ parity (corr i) x
  have correct (x : List J) (i : I) :
      forced x (parity tag x) i = parity (fun j => A j i) x := by
    have e : flat S (parity tag x) i = parity (fun j => flat S (tag j) i) x := by
      induction x with
      | nil => simp [parity,flat]
      | cons j x ih =>
        simp only [parity]
        rw [← ih]
        unfold flat
        cases S i <;> rfl
    unfold forced
    rw [e,parity_split]
    congr 1
    funext j
    unfold corr
    cases flat S (tag j) i <;> cases A j i <;> rfl
  refine ⟨{
    wire := fun j i => A j i ≠ flat S (tag j) i
    fanout := good
    send := parity tag
    forced := forced
    localAt := ?_
    empty := fun i => correct [] i
    step := ?_
  }⟩
  · intro j x b i no
    have e := Classical.byContradiction no
    simp [forced,parity,corr,e]
  · intro j x i
    rw [correct,correct,parity]


/-- Each quadruple in B occurs in A on those named rows. Repeated
indices allow the same condition to handle smaller nonempty sets. -/
def SeenFour {K : Type} (A : J → I → Bool) (B : K → I → Bool) : Prop :=
  ∀ k i l r s, ∃ j, A j i = B k i ∧ A j l = B k l ∧ A j r = B k r ∧ A j s = B k s

variable {K : Type}

theorem center_transfer {A : J → I → Bool} {B : K → I → Bool}
    {S : I → Bool} (h : Center A S) (obs : SeenFour A B) : Center B S := by
  intro k
  by_cases light : One (B k) (flat S false)
  · exact ⟨false,light⟩
  refine ⟨true, ?_⟩
  intro r s hr hs
  apply Classical.byContradiction
  intro ne
  apply light
  intro i l hi hl
  obtain ⟨j,ei,el,er,es⟩ := obs k i l r s
  obtain ⟨b,hb⟩ := h j
  cases b with
  | false => exact hb i l (by rwa [ei]) (by rwa [el])
  | true => exact False.elim (ne (hb r s (by rwa [er]) (by rwa [es])))

/-- No equality of zero-column counts or activity restriction is needed
to transfer the one-bit *cost* at order four. -/
theorem four_rows_one_bit {A : J → I → Bool} {B : K → I → Bool}
    (p : Protocol A) (obs : SeenFour A B) : Nonempty (Protocol B) := by
  obtain ⟨S,h⟩ := one_bit_converse p
  exact one_bit_encoder (center_transfer h obs)

/-! ## Arbitrary group labels -/

/-- A word that is group-constant after at most one correction. -/
def Grouped (g : I → G) (f : I → Bool) : Prop :=
  ∃ u : G → Bool, One f (fun i => u (g i))

def Edge (g : I → G) (f : I → Bool) (i j : I) : Prop :=
  g i = g j ∧ f i ≠ f j

def Intersects (g : I → G) (f : I → Bool) : Prop :=
  ∀ i j k l, Edge g f i j → Edge g f k l → i = k ∨ i = l ∨ j = k ∨ j = l

theorem edge_hits {g : I → G} {f : I → Bool} {i j : I}
    (e : Edge g f i j) (u : G → Bool) : f i ≠ u (g i) ∨ f j ≠ u (g j) := by
  obtain ⟨a,b⟩ := e
  rw [a]
  grind

theorem grouped_intersects {g : I → G} {f : I → Bool}
    (h : Grouped g f) : Intersects g f := by
  obtain ⟨u,hu⟩ := h
  intro i j k l e d
  rcases edge_hits e u with a | a <;> rcases edge_hits d u with b | b
  · exact .inl (hu i k a b)
  · exact .inr (.inl (hu i l a b))
  · exact .inr (.inr (.inl (hu j k a b)))
  · exact .inr (.inr (.inr (hu j l a b)))

/-- For a family of pairwise-intersecting disagreement edges, a
single vertex hits all edges. The triangle alternative would require
three distinct binary values. The deletion predicate may be empty. -/
theorem pivot {g : I → G} {f : I → Bool} (h : Intersects g f) :
    ∃ bad : I → Prop, (∀ i j, bad i → bad j → i = j) ∧
      ∀ i j, Edge g f i j → bad i ∨ bad j := by
  by_cases ex : ∃ i j, Edge g f i j
  · obtain ⟨i,j,e⟩ := ex
    by_cases all : ∀ k l, Edge g f k l → k = i ∨ l = i
    · exact ⟨fun k => k = i, fun _ _ a b => a.trans b.symm, all⟩
    refine ⟨fun k => k = j, fun _ _ a b => a.trans b.symm, ?_⟩
    intro k l d
    apply Classical.byContradiction
    intro miss
    apply all
    intro a b z
    have h₁ := h i j k l e d
    have h₂ := h i j a b e z
    have h₃ := h k l a b d z
    have neq := e.2
    have neq' := d.2
    have neq'' := z.2
    have flip : ∀ x y : Bool, x ≠ y → x = !y := by decide
    have split : ∀ x : Bool, x = true ∨ x = false := by decide
    have := split (f i)
    have := split (f a)
    have := split (f k)
    have := flip _ _ neq
    have := flip _ _ neq'
    have := flip _ _ neq''
    grind
  · exact ⟨fun _ => False, fun _ _ a _ => False.elim a,
      fun i j e => False.elim (ex ⟨i,j,e⟩)⟩

theorem grouped_of_intersects {g : I → G} {f : I → Bool}
    (h : Intersects g f) : Grouped g f := by
  classical
  obtain ⟨bad,uniq,hits⟩ := pivot h
  let u : G → Bool := fun t => decide (∃ i, ¬bad i ∧ g i = t ∧ f i = true)
  have point (i : I) (a : f i ≠ u (g i)) : bad i := by
    apply Classical.byContradiction
    intro good
    apply a
    cases bit : f i with
    | true =>
      have yes : ∃ j, ¬bad j ∧ g j = g i ∧ f j = true := ⟨i,good,rfl,bit⟩
      simp [u,yes]
    | false =>
      have no : ¬∃ j, ¬bad j ∧ g j = g i ∧ f j = true := by
        rintro ⟨j,ok,eq,b⟩
        exact (hits j i ⟨eq, by rw [b,bit]; decide⟩).elim ok good
      simp [u,no]
  exact ⟨u,fun i j a b => uniq i j (point i a) (point j b)⟩

theorem grouped_transfer {A : J → I → Bool} {B : K → I → Bool}
    {g : I → G} (h : ∀ j, Grouped g (A j)) (obs : SeenFour A B) :
    ∀ k, Grouped g (B k) := by
  intro k
  apply grouped_of_intersects
  intro i j r s e d
  obtain ⟨a,ei,ej,er,es⟩ := obs k i j r s
  exact grouped_intersects (h a) i j r s
    ⟨e.1,by rw [ei,ej]; exact e.2⟩ ⟨d.1,by rw [er,es]; exact d.2⟩


/-- A parity for each group, plus a local XOR at each row. -/
structure GroupCode (A : J → I → Bool) (g : I → G) where
  tag : G → J → Bool
  correction : I → J → Bool
  fanout : ∀ j i k, correction i j = true → correction k j = true → i = k
  decode : ∀ x i, (parity (tag (g i)) x ^^ parity (correction i) x) =
    parity (fun j => A j i) x

theorem grouped_encoder {A : J → I → Bool} {g : I → G}
    (h : ∀ j, Grouped g (A j)) : Nonempty (GroupCode A g) := by
  let tag : G → J → Bool := fun t j => Classical.choose (h j) t
  let correction : I → J → Bool := fun i j => tag (g i) j ^^ A j i
  refine ⟨⟨tag,correction,?_,?_⟩⟩
  · intro j i k a b
    have p (r : I) (e : correction r j = true) : A j r ≠ tag (g r) j := by
      intro z
      simp [correction,z] at e
    exact Classical.choose_spec (h j) i k (p i a) (p k b)
  · intro x i
    rw [parity_split]
    congr 1
    funext j
    unfold correction
    cases tag (g i) j <;> cases A j i <;> rfl

/-- Section 4, given the partition of §3. Each exceptional row can be
assigned its own singleton group, for m+(m−1) transmitted bits. -/
theorem four_rows_broadcast {A : J → I → Bool} {B : K → I → Bool}
    {g : I → G} (h : ∀ j, Grouped g (A j)) (obs : SeenFour A B) :
    Nonempty (GroupCode B g) :=
  grouped_encoder (grouped_transfer h obs)

/-! ## Sharpness at order three when activity is unrestricted -/

namespace Example

abbrev Col := Bool × Bool × Bool

/-- Four-bit columns of prescribed parity. -/
def word (p : Bool) (c : Col) (i : Fin 4) : Bool :=
  if i = 0 then c.1 else if i = 1 then c.2.1 else if i = 2 then c.2.2 else
    p ^^ c.1 ^^ c.2.1 ^^ c.2.2

def toggle (r : Fin 4) (c : Col) : Col :=
  (if r = 0 then !c.1 else c.1,
   if r = 1 then !c.2.1 else c.2.1,
   if r = 2 then !c.2.2 else c.2.2)

theorem involution : ∀ (r : Fin 4) (c : Col), toggle r (toggle r c) = c := by
  rintro r ⟨a,b,c⟩
  revert r a b c
  decide

theorem outside : ∀ (r i : Fin 4) (c : Col), i ≠ r →
    word true (toggle r c) i = word false c i := by
  rintro r i ⟨a,b,c⟩
  revert r i a b c
  decide

/-- The input permutation can depend on the triple. -/
theorem triples (i j k : Fin 4) :
    ∃ π : Col → Col, (∀ c, π (π c) = c) ∧
      ∀ c, word true (π c) i = word false c i ∧
        word true (π c) j = word false c j ∧ word true (π c) k = word false c k := by
  have ex : ∀ a b c : Fin 4, ∃ r : Fin 4, a ≠ r ∧ b ≠ r ∧ c ≠ r := by decide
  obtain ⟨r,a,b,d⟩ := ex i j k
  exact ⟨toggle r,involution r,fun c => ⟨outside r i c a,outside r j c b,outside r k c d⟩⟩

theorem easy : Nonempty (Protocol (word true)) := by
  apply one_bit_encoder (S := fun _ => true)
  unfold Center One
  rintro ⟨a,b,c⟩
  revert a b c
  decide

theorem hard : ¬Nonempty (Protocol (word false)) := by
  rintro ⟨P⟩
  obtain ⟨S,h⟩ := one_bit_converse P
  let a : Col := (true,true,false)
  let b : Col := (false,false,true)
  obtain ⟨u,hu⟩ := h a
  obtain ⟨v,hv⟩ := h b
  have t : u = true := by
    cases u
    · have := hu 0 1 (by simp [flat]; decide) (by simp [flat]; decide)
      contradiction
    · rfl
  have z : v = true := by
    cases v
    · have := hv 2 3 (by simp [flat]; decide) (by simp [flat]; decide)
      contradiction
    · rfl
  subst u
  subst v
  have e (i : Fin 4) :
      word false a i ≠ flat S true i ∨ word false b i ≠ flat S true i := by
    have neq : ∀ k : Fin 4, word false a k ≠ word false b k := by decide
    have := neq i
    grind
  rcases e 0 with h₀|h₀ <;> rcases e 1 with h₁|h₁ <;> rcases e 2 with h₂|h₂ <;>
    first | exact (by decide : (0 : Fin 4) ≠ 1) (hu 0 1 h₀ h₁)
          | exact (by decide : (0 : Fin 4) ≠ 1) (hv 0 1 h₀ h₁)
          | exact (by decide : (0 : Fin 4) ≠ 2) (hu 0 2 h₀ h₂)
          | exact (by decide : (0 : Fin 4) ≠ 2) (hv 0 2 h₀ h₂)
          | exact (by decide : (1 : Fin 4) ≠ 2) (hu 1 2 h₁ h₂)
          | exact (by decide : (1 : Fin 4) ≠ 2) (hv 1 2 h₁ h₂)

end Example


/-! ## The quantitative quartic certificate, §4

For each group write k for its minority size and u for its majority
size. Use a common positive denominator S divisible by all group sizes,
with q = S/(k+u). Products and inequalities below are integer identities.
-/

structure Part (S : Nat) where
  k : Nat
  u : Nat
  q : Nat
  ordered : k ≤ u
  scale : (k+u)*q = S

variable {S : Nat}

def z (p : Part S) := p.k * p.u * p.q

def mainTerm (p : Part S) := p.k * (p.k-1) * p.u * (p.u-1) * p.q^2

theorem z_bounds (p : Part S) : p.k * S ≤ 2*z p ∧ z p ≤ p.k*S := by
  have h := p.ordered
  have e : p.k * S = p.k * (p.k+p.u) * p.q := by
    rw [Nat.mul_assoc p.k (p.k+p.u),p.scale]
  rw [e]
  unfold z
  constructor
  · calc
      _ ≤ p.k * (2*p.u) * p.q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ac_rfl
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

theorem main_bounds (p : Part S) :
    p.k * (p.k-1) * S^2 ≤ 8 * mainTerm p ∧ mainTerm p ≤ p.k * (p.k-1) * S^2 := by
  have h := p.ordered
  by_cases small : p.k ≤ 1
  · have e : p.k - 1 = 0 := by omega
    simp [mainTerm,e]
  have eq : p.k * (p.k-1) * S^2 =
      p.k * (p.k-1) * (p.k+p.u) * (p.k+p.u) * p.q^2 := by
    have e := congrArg (fun t => t^2) p.scale
    change ((p.k+p.u)*p.q)^2 = S^2 at e
    rw [←e, Nat.mul_pow, Nat.pow_two (p.k+p.u)]
    ac_rfl
  rw [eq]
  unfold mainTerm
  constructor
  · calc
      _ ≤ p.k * (p.k-1) * (2*p.u) * (4*(p.u-1)) * p.q^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (by omega)) (by omega))
      _ = _ := by rw [show 8 = 2*4 by rfl]; ac_rfl
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))

def minority : List (Part S) → Nat
  | [] => 0
  | p::ps => p.k + minority ps

def pairMass : List (Part S) → Nat
  | [] => 0
  | p::ps => z p + pairMass ps

/-- Scaled Q. Each unordered pair appears with coefficient two. -/
def quartic : List (Part S) → Nat
  | [] => 0
  | p::ps => mainTerm p + quartic ps + 2 * z p * pairMass ps

theorem mass_bounds (ps : List (Part S)) :
    minority ps * S ≤ 2 * pairMass ps ∧ pairMass ps ≤ minority ps * S := by
  induction ps with
  | nil => simp [minority,pairMass]
  | cons p ps ih =>
    have := z_bounds p
    simp only [minority,pairMass,Nat.add_mul,Nat.mul_add]
    omega

theorem pairs_add (a b : Nat) :
    (a+b)*(a+b-1) = a*(a-1) + b*(b-1) + 2*a*b := by
  cases a <;> cases b <;> simp <;> grind

theorem cross_bounds (p : Part S) (ps : List (Part S)) :
    2*p.k*minority ps*S^2 ≤ 8 * (2*z p*pairMass ps) ∧
    2*z p*pairMass ps ≤ 2*p.k*minority ps*S^2 := by
  have eq : 2*p.k*minority ps*S^2 = 2 * ((p.k*S)*(minority ps*S)) := by
    rw [Nat.pow_two]; ac_rfl
  rw [eq]
  obtain ⟨lo,hi⟩ := z_bounds p
  obtain ⟨lo',hi'⟩ := mass_bounds ps
  constructor
  · calc
      _ ≤ 2 * ((2*z p)*(2*pairMass ps)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul lo lo')
      _ = 4 * (2*z p*pairMass ps) := by rw [show 4 = 2*2 by rfl]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  · rw [Nat.mul_assoc 2 (z p)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hi hi')

/-- K(K−1)/8 ≤ Q ≤ K(K−1), with denominators cleared. -/
theorem certificate (ps : List (Part S)) :
    minority ps * (minority ps - 1) * S^2 ≤ 8 * quartic ps ∧
    quartic ps ≤ minority ps * (minority ps - 1) * S^2 := by
  induction ps with
  | nil => simp [minority,quartic]
  | cons p ps ih =>
    have x := main_bounds p
    have y := cross_bounds p ps
    rw [minority,pairs_add,Nat.add_mul,Nat.add_mul,quartic]
    omega

theorem certificate_zero (ps : List (Part S)) (pos : 0 < S) :
    quartic ps = 0 ↔ minority ps ≤ 1 := by
  obtain ⟨lo,hi⟩ := certificate ps
  constructor
  · intro e
    apply Classical.byContradiction
    intro h
    have := Nat.mul_pos (Nat.mul_pos (by omega : 0 < minority ps)
      (by omega : 0 < minority ps - 1)) (Nat.pow_pos (n:=2) pos)
    omega
  · intro h
    rw [show minority ps - 1 = 0 by omega,Nat.mul_zero,Nat.zero_mul] at hi
    omega


def totalQ : List (List (Part S)) → Nat
  | [] => 0
  | ps::xs => quartic ps + totalQ xs

def exceptional : List (List (Part S)) → Nat
  | [] => 0
  | ps::xs => (if minority ps ≤ 1 then 0 else 1) + exceptional xs

/-- Every column requiring at least two local corrections contributes
at least 1/4 to Q. -/
theorem exception_bound (xs : List (List (Part S))) :
    exceptional xs * S^2 ≤ 4 * totalQ xs := by
  induction xs with
  | nil => simp [exceptional,totalQ]
  | cons ps xs ih =>
    rw [exceptional,totalQ,Nat.add_mul]
    split
    · rw [Nat.zero_mul]
      omega
    · have big : 2 ≤ minority ps * (minority ps-1) := by
        have h : 2 * 1 ≤ minority ps * (minority ps-1) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      have := Nat.le_trans (Nat.mul_le_mul_right (S^2) big) (certificate ps).1
      rw [Nat.one_mul]
      omega

theorem zero_total (xs : List (List (Part S))) (pos : 0 < S) :
    totalQ xs = 0 ↔ ∀ ps ∈ xs, minority ps ≤ 1 := by
  induction xs with
  | nil => simp [totalQ]
  | cons ps xs ih =>
    rw [totalQ,Nat.add_eq_zero,certificate_zero ps pos,ih]
    simp

/-- §4.1 after bounding the discrepancy of the scaled quartic moment
by U/V. At most 4U/V exceptional inputs must be broadcast separately.
The comparison of pattern probabilities to total variation is external. -/
theorem approximate_four {easy hard : List (List (Part S))} (pos : 0 < S)
    (h : ∀ ps ∈ easy, minority ps ≤ 1) {U V : Nat}
    (discrepancy : V * totalQ hard ≤ V * totalQ easy + U * S^2) :
    exceptional hard * V ≤ 4 * U := by
  rw [(zero_total easy pos).mpr h,Nat.mul_zero,Nat.zero_add] at discrepancy
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2) pos)
  calc
    _ = V * (exceptional hard * S^2) := by ac_rfl
    _ ≤ V * (4 * totalQ hard) := Nat.mul_le_mul_left _ (exception_bound hard)
    _ = 4 * (V * totalQ hard) := by ac_rfl
    _ ≤ 4 * (U * S^2) := Nat.mul_le_mul_left _ discrepancy
    _ = _ := by ac_rfl



/-! ## Arbitrary message alphabets

The unit-input restriction of a nonlinear protocol already produces
a finite grouping. It yields a larger constant than the basis selection
argument of §3, but needs no rank theory.
-/

variable {M : Type}

/-- Forced answers when no local input is active. The actual message
at zero gives all zeros. On the unit input at j, the true output
differs from the corresponding forced answer only at the owner. -/
structure UnitData (A : J → I → Bool) (M : Type) where
  zero : M
  tag : J → M
  forced : M → I → Bool
  empty : ∀ i, forced zero i = false
  near : ∀ j, One (A j) (forced (tag j))

def profile {A : J → I → Bool} (P : UnitData A M) (i : I) :
    {b : M // b ≠ P.zero} → Bool := fun b => P.forced b.val i

theorem unit_grouped {A : J → I → Bool} (P : UnitData A M) :
    ∀ j, Grouped (profile P) (A j) := by
  intro j
  by_cases e : P.tag j = P.zero
  · refine ⟨fun _ => false, ?_⟩
    have h := P.near j
    rw [e] at h
    have z : P.forced P.zero = fun _ => false := funext P.empty
    rw [z] at h
    exact h
  · exact ⟨fun u => u ⟨P.tag j,e⟩, P.near j⟩

/-- With m available messages the parity code broadcasts one bit
per possible nonzero-message profile, at most 2^(m−1) bits. -/
theorem profile_bound {A : J → I → Bool} {B : K → I → Bool}
    (P : UnitData A M) (obs : SeenFour A B) :
    Nonempty (GroupCode B (profile P)) :=
  four_rows_broadcast (unit_grouped P) obs

/-- Producing the preceding unit-input data from completely general
encoder and decoder functions. Only evaluations at zero and the unit
inputs need to be specified. -/
theorem protocol_to_units {A : J → I → Bool}
    (send : Option J → M) (decode : Option J → M → I → Bool)
    (wire : J → I → Prop)
    (fanout : ∀ j i k, wire j i → wire j k → i = k)
    (localAt : ∀ j b i, ¬wire j i → decode (some j) b i = decode none b i)
    (empty : ∀ i, decode none (send none) i = false)
    (correct : ∀ j i, decode (some j) (send (some j)) i = A j i) :
    Nonempty (UnitData A M) := by
  refine ⟨⟨send none,fun j => send (some j),decode none,empty,?_⟩⟩
  intro j
  have must (i : I) (diff : A j i ≠ decode none (send (some j)) i) : wire j i := by
    apply Classical.byContradiction
    intro nw
    exact diff ((correct j i).symm.trans (localAt j _ i nw))
  exact fun i k a b => fanout j i k (must i a) (must k b)



namespace Example

/-- A singleton group and a group of size three. -/
def label (i : Fin 4) : Bool := decide (i = 0)

/-- The four-row example has exact cost two on the even side, since
the group code below realizes it with two parity bits and hard rules
out every one-bit protocol. -/
theorem two_bits : Nonempty (GroupCode (word false) label) := by
  apply grouped_encoder
  rintro ⟨a,b,c⟩
  have ex : ∀ x y z : Bool, ∃ u v : Bool, One (word false (x,y,z))
      (fun i => if label i then u else v) := by
    unfold One
    decide
  obtain ⟨u,v,e⟩ := ex a b c
  exact ⟨fun t => if t then u else v, e⟩

/-- Zero broadcast has only one possible message. The odd side really
needs its one bit, witnessed by a column with three affected rows. -/
theorem positive : ¬Nonempty (UnitData (word true) Unit) := by
  rintro ⟨P⟩
  let c : Col := (true,true,true)
  have h := P.near c
  have eq : P.tag c = P.zero := Subsingleton.elim _ _
  rw [eq] at h
  have ne : (0 : Fin 4) ≠ 1 := by decide
  exact ne (h 0 1 (by rw [P.empty]; decide) (by rw [P.empty]; decide))

end Example

end Distinctions.Thresholds
