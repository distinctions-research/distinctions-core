module

public import Std

@[expose] public section

/-!
# Noisy identification against an adaptive randomized strategy

Sources: How many experiments are enough?, §§2, 4.2 and 5.

We prove the finite adaptive lower bound of §5 with integer-scaled
prices, a finite distribution of random seeds (repetitions allowed),
an arbitrary query type, and any family of target tables that satisfies
the indicated Walsh approximation and separation hypotheses. The Walsh
identity is proved from scratch. The small-width sampling construction
and the growth estimates in real variables are not included.
For fixed panels, the exact bounded-order count and the argument
from rare detection to many queries use explicit hiding assumptions.
-/

namespace Distinctions.Precision

variable {X Y Z : Type}

def total : List X → (X → Nat) → Nat
  | [], _ => 0
  | x::xs, f => f x + total xs f

theorem total_zero (xs : List X) : total xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [total]

theorem total_const (xs : List X) (c : Nat) :
    total xs (fun _ => c) = xs.length*c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih, List.length_cons, Nat.succ_mul]; omega

theorem total_add (xs : List X) (f g : X → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total, ih]; omega

theorem total_mul (xs : List X) (a : Nat) (f : X → Nat) :
    total xs (fun x => a * f x) = a * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih, Nat.mul_add]

theorem total_mono {xs : List X} {f g : X → Nat}
    (e : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (e x (by simp)) (ih (by
      intro y h
      exact e y (List.mem_cons_of_mem _ h)))

theorem term_le_total {x : X} {xs : List X} (hx : x ∈ xs) (f : X → Nat) :
    f x ≤ total xs f := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [total]
    cases List.mem_cons.mp hx with
    | inl eq => rw [eq]; omega
    | inr rest => have := ih rest; omega

theorem total_swap (xs : List X) (ys : List Y) (f : X → Y → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total, total_zero]
  | cons x xs ih =>
    simp only [total, ih]
    exact (total_add ys (f x) (fun y => total xs (fun x => f x y))).symm

theorem total_append (xs ys : List X) (f : X → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [List.cons_append, total, ih, Nat.add_assoc]

theorem total_map (xs : List X) (f : X → Y) (g : Y → Nat) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by
  induction xs <;> simp_all [total]

theorem total_sublist {xs ys : List X} (sub : xs.Sublist ys) (f : X → Nat) :
    total xs f ≤ total ys f := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons x h ih => rw [total]; omega
  | cons_cons x h ih => exact Nat.add_le_add_left ih _

/-- A recursively indexed Boolean cube. -/
def Bits : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Bits n

def consBit {n : Nat} (b : Bool) (v : Bits n) : Bits (n+1) := (b,v)

def cube : (n : Nat) → List (Bits n)
  | 0 => [()]
  | n+1 => (cube n).map (consBit false) ++ (cube n).map (consBit true)

theorem cube_size (n : Nat) : (cube n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cube,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ]
    omega

def restrictBit {n : Nat} (f : Bits (n+1) → Int) (b : Bool) (x : Bits n) :=
  f (consBit b x)

/-- Unnormalized Walsh transform. A true index bit chooses the difference. -/
def walsh : (n : Nat) → (Bits n → Int) → Bits n → Int
  | 0, f => f
  | n+1, f => fun v =>
    let w : Bool × Bits n := v
    let l := walsh n (restrictBit f false) w.2
    let r := walsh n (restrictBit f true) w.2
    if w.1 then l - r else l + r

theorem walsh_left {n : Nat} (f : Bits (n+1) → Int) (x : Bits n) :
    walsh (n+1) f (consBit false x) =
      walsh n (restrictBit f false) x + walsh n (restrictBit f true) x := by
  rw [walsh]
  rfl

theorem walsh_right {n : Nat} (f : Bits (n+1) → Int) (x : Bits n) :
    walsh (n+1) f (consBit true x) =
      walsh n (restrictBit f false) x - walsh n (restrictBit f true) x := by
  rw [walsh]
  rfl

def sq (x : Int) : Nat := x.natAbs ^ 2

theorem parallelogram (x y : Int) : sq (x+y) + sq (x-y) = 2*(sq x + sq y) := by
  have key (z : Int) : ((sq z : Nat) : Int) = z*z := by
    unfold sq
    rw [Nat.pow_two, Int.natCast_mul]
    cases Int.natAbs_eq z with
    | inl e => rw [← e]
    | inr e => conv => rhs; rw [e, Int.neg_mul_neg]
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int, key]
  grind

def energy (n : Nat) (f : Bits n → Int) : Nat := total (cube n) (fun x => sq (f x))

theorem energy_split {n : Nat} (f : Bits (n+1) → Int) :
    energy (n+1) f = energy n (restrictBit f false) + energy n (restrictBit f true) := by
  simp only [energy, cube, total_append, total_map, restrictBit]

theorem walsh_split {n : Nat} (f : Bits (n+1) → Int) :
    energy (n+1) (walsh (n+1) f) =
      2 * (energy n (walsh n (restrictBit f false)) +
           energy n (walsh n (restrictBit f true))) := by
  unfold energy
  rw [cube,total_append,total_map,total_map,← total_add]
  simp only [walsh_left, walsh_right, parallelogram]
  rw [total_mul,total_add]

theorem parseval (n : Nat) (f : Bits n → Int) :
    energy n (walsh n f) = 2^n * energy n f := by
  induction n with
  | zero => simp [energy,cube,walsh,total]
  | succ n ih =>
    rw [walsh_split, ih, ih, energy_split, Nat.pow_succ, ← Nat.mul_add]
    ac_rfl

theorem energy_on_family {n B : Nat} (f : Bits n → Int) (hf : ∀ x, (f x).natAbs ≤ B)
    {family : List (Bits n)} (sub : family.Sublist (cube n)) :
    total family (fun x => sq (walsh n f x)) ≤ (2^n * B)^2 := by
  have e : energy n f ≤ (2^n) * B^2 := by
    unfold energy
    rw [← cube_size n, ←total_const]
    exact total_mono (fun x _ => Nat.pow_le_pow_left (hf x) 2)
  calc
    _ ≤ energy n (walsh n f) := total_sublist sub _
    _ = _ := parseval n f
    _ ≤ 2^n * (2^n * B^2) := Nat.mul_le_mul_left _ e
    _ = _ := by rw [Nat.mul_pow, Nat.pow_two (2^n), Nat.mul_assoc]


/-- Successes among equiprobable seeds. Repetition realizes rational weights. -/
noncomputable def flag (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0

def Often (coins : List X) (p : X → Prop) : Prop :=
  2 * coins.length ≤ 3 * total coins (fun x => flag (p x))

/-- Summed cost if joint success always costs at least e. -/
theorem coupling {coins : List X} {u v : X → Prop} {e : Nat} {cost : X → Nat}
    (hu : Often coins u) (hv : Often coins v)
    (expensive : ∀ x ∈ coins, u x → v x → e ≤ cost x) :
    e * coins.length ≤ 3 * total coins cost := by
  have pointwise : total coins (fun x => e * (flag (u x) + flag (v x))) ≤
      total coins (fun x => e + cost x) := by
    apply total_mono
    intro x hx
    have := expensive x hx
    by_cases a : u x
    · by_cases b : v x
      · have := expensive x hx a b
        simp [flag,a,b]; omega
      · simp [flag,a,b]
    · by_cases b : v x <;> simp [flag,a,b]
  rw [total_mul, total_add, total_add, total_const, Nat.mul_comm coins.length,
      Nat.mul_add] at pointwise
  have a := Nat.mul_le_mul_left e hu
  have b := Nat.mul_le_mul_left e hv
  rw [Nat.mul_left_comm e 2, Nat.mul_left_comm e 3] at a b
  omega

/-- A seed selects a deterministic query tree. -/
inductive Plan (Q : Type) : Type where
  | stop : (Q → Int) → Plan Q
  | ask : Q → (Int → Plan Q) → Plan Q

variable {Q R : Type}

def report (o : Q → Int) : Plan Q → (Q → Int)
  | .stop z => z
  | .ask q t => report o (t (o q))

def path (o : Q → Int) : Plan Q → List Q
  | .stop _ => []
  | .ask q t => q :: path o (t (o q))

theorem indistinguishable (f g : Q → Int) (t : Plan Q)
    (h : ∀ q ∈ path f t, f q = g q) : report f t = report g t := by
  induction t with
  | stop _ => rfl
  | ask q t ih =>
    have e := h q (by simp [path])
    rw [report, report, ← e]
    apply ih
    intro x hx
    exact h x (by simp only [path, List.mem_cons]; exact .inr hx)

/-- Integer-scaled uniform prediction or response accuracy. -/
def Near (d : Nat) (f g : Q → Int) : Prop := ∀ q, (f q - g q).natAbs ≤ d

def Reliable (coins : List R) (plan : R → Plan Q) (truth : Q → Int) (η δ : Nat) : Prop :=
  ∀ o, Near η o truth → Often coins (fun r => Near δ (report o (plan r)) truth)

/-- Null run agrees with the alternative on small Walsh coefficients. -/
def disguise (η : Nat) (base truth w : Q → Int) (q : Q) : Int :=
  if (w q).natAbs ≤ η then base q else truth q

theorem legal_disguise {η : Nat} {base truth w : Q → Int}
    (approx : ∀ q, (4*truth q - (4*base q + 2*w q)).natAbs ≤ η) :
    Near η (disguise η base truth w) truth := by
  intro q
  unfold disguise
  have := approx q
  split <;> omega

theorem query_cost {η δ : Nat} {null alt base w : Q → Int} (t : Plan Q)
    (sep : ∃ q, 2*δ < (null q - alt q).natAbs)
    (a : Near δ (report base t) null)
    (b : Near δ (report (disguise η base alt w) t) alt) :
    η^2 ≤ total (path base t) (fun q => sq (w q)) := by
  apply Classical.byContradiction
  intro h
  have eq : report base t = report (disguise η base alt w) t := by
    apply indistinguishable
    intro q hq
    have bound : (w q).natAbs ≤ η := by
      apply Nat.le_of_not_lt
      intro gt
      exact h (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt gt) 2)
        (term_le_total hq (fun i => sq (w i))))
    simp only [disguise, ite_eq_left bound]
  rw [← eq] at b
  obtain ⟨q,hq⟩ := sep
  have c := a q
  have d := b q
  omega


theorem path_energy {n B : Nat} (f : Q → Bits n → Int)
    (hf : ∀ q x, (f q x).natAbs ≤ B)
    {family : List (Bits n)} (sub : family.Sublist (cube n)) (qs : List Q) :
    total family (fun x => total qs (fun q => sq (walsh n (f q) x))) ≤
      qs.length * (2^n * B)^2 := by
  rw [total_swap, ←total_const]
  exact total_mono (fun q _ => energy_on_family (f q) (hf q) sub)

/-- Theorem 6, finite energy form. Scaling all prices and errors by
2^n * B makes the normalized noise η/(2^n * B). The alternatives
can be any sublist of the cube. No limit on the query alphabet is needed.
Only the null transcript must satisfy the length bound. -/
theorem adaptive_lower {n η δ B T : Nat} {family : List (Bits n)}
    (sub : family.Sublist (cube n))
    (coins : List R) (positive : 0 < coins.length)
    (plan : R → Plan Q) (base null : Q → Int)
    (alt : Bits n → Q → Int) (f : Q → Bits n → Int)
    (bounded : ∀ q x, (f q x).natAbs ≤ B)
    (hnull : Near η base null)
    (approx : ∀ x ∈ family, ∀ q,
      (4*alt x q - (4*base q + 2*walsh n (f q) x)).natAbs ≤ η)
    (sep : ∀ x ∈ family, ∃ q, 2*δ < (null q - alt x q).natAbs)
    (good₀ : Reliable coins plan null η δ)
    (good₁ : ∀ x ∈ family, Reliable coins plan (alt x) η δ)
    (budget : ∀ r ∈ coins, (path base (plan r)).length ≤ T) :
    η^2 * family.length ≤ 3 * T * (2^n * B)^2 := by
  let cost : Bits n → R → Nat := fun x r =>
    total (path base (plan r)) (fun q => sq (walsh n (f q) x))
  have spent : ∀ x ∈ family, η^2 * coins.length ≤ 3 * total coins (cost x) := by
    intro x hx
    let w := fun q => walsh n (f q) x
    have legal : Near η (disguise η base (alt x) w) (alt x) :=
      legal_disguise (approx x hx)
    apply coupling (good₀ base hnull) (good₁ x hx _ legal)
    intro r _ a b
    exact query_cost (plan r) (sep x hx) a b
  have cap : ∀ r ∈ coins, total family (fun x => cost x r) ≤ T * (2^n * B)^2 := by
    intro r hr
    exact Nat.le_trans (path_energy f bounded sub _) (Nat.mul_le_mul_right _ (budget r hr))
  apply Nat.le_of_mul_le_mul_right _ positive
  calc
    _ = family.length * (η^2 * coins.length) := by ac_rfl
    _ = total family (fun _ => η^2 * coins.length) := (total_const _ _).symm
    _ ≤ total family (fun x => 3 * total coins (cost x)) := total_mono spent
    _ = 3 * total coins (fun r => total family (fun x => cost x r)) := by
      rw [total_mul,total_swap]
    _ ≤ 3 * total coins (fun _ => T * (2^n * B)^2) := Nat.mul_le_mul_left _ (total_mono cap)
    _ = _ := by rw [total_const]; ac_rfl



/-- Pascal's definition of binomial coefficients. -/
def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | n+1, 0 => choose n 0
  | n+1, r+1 => choose n (r+1) + choose n r

def layer : (n r : Nat) → List (Bits n)
  | 0, 0 => [()]
  | 0, _+1 => []
  | n+1, 0 => (layer n 0).map (consBit false)
  | n+1, r+1 => (layer n (r+1)).map (consBit false) ++ (layer n r).map (consBit true)

theorem layer_size (n r : Nat) : (layer n r).length = choose n r := by
  induction n generalizing r with
  | zero => cases r <;> rfl
  | succ n ih => cases r <;> simp only [choose,layer,List.length_map,List.length_append,ih]

theorem layer_sub (n r : Nat) : (layer n r).Sublist (cube n) := by
  induction n generalizing r with
  | zero => cases r <;> simp [layer,cube]
  | succ n ih =>
    rw [cube]
    cases r with
    | zero =>
      rw [layer]
      exact ((ih 0).map (consBit false)).trans (List.sublist_append_left _ _)
    | succ r =>
      rw [layer]
      exact ((ih (r+1)).map (consBit false)).append ((ih r).map (consBit true))

/-- Specialization to all r-subsets. A signal of size at least a in
the ideal prices, with both tables approximated to η/4, ensures that
no prediction within a/4 fits both tables when η ≤ a/8 and a > 0. -/
theorem hidden_parity {n r η δ a B T : Nat}
    (coins : List R) (positive : 0 < coins.length)
    (plan : R → Plan Q) (base null : Q → Int)
    (alt : Bits n → Q → Int) (f : Q → Bits n → Int)
    (bounded : ∀ q x, (f q x).natAbs ≤ B)
    (hnull : ∀ q, 4*(base q - null q).natAbs ≤ η)
    (approx : ∀ x ∈ layer n r, ∀ q,
      (4*alt x q - (4*base q + 2*walsh n (f q) x)).natAbs ≤ η)
    (signal : ∀ x ∈ layer n r, ∃ q, 2*a ≤ (walsh n (f q) x).natAbs)
    (noise : 8*η ≤ a) (accuracy : 4*δ ≤ a) (nz : 0 < a)
    (good₀ : Reliable coins plan null η δ)
    (good₁ : ∀ x ∈ layer n r, Reliable coins plan (alt x) η δ)
    (budget : ∀ i ∈ coins, (path base (plan i)).length ≤ T) :
    η^2 * choose n r ≤ 3 * T * (2^n * B)^2 := by
  rw [←layer_size]
  apply adaptive_lower (layer_sub n r) coins positive plan base null alt f bounded
    _ approx _ good₀ good₁ budget
  · intro q
    have := hnull q
    omega
  · intro x hx
    obtain ⟨q,hq⟩ := signal x hx
    have := hnull q
    have := approx x hx q
    exact ⟨q, by omega⟩


/-! ## Fixed panels and hidden placements (§4.2) -/

/-- Both answers allow a common reply in the integer lattice. -/
theorem overlap {x y : Int} {η : Nat} (gap : (x-y).natAbs ≤ 2*η) :
    ∃ z : Int, (z-x).natAbs ≤ η ∧ (z-y).natAbs ≤ η := by
  exact ⟨(x+y)/2, by omega, by omega⟩

/-- Moving the omitted positions to the fixed duplicate costs at
most d in each of the two tables. -/
theorem move_mass {x y x' y' : Int} {η d : Nat}
    (a : (x-x').natAbs ≤ d) (b : (y-y').natAbs ≤ d)
    (small : (x'-y').natAbs ≤ η) (charge : 2*d ≤ η) :
    (x-y).natAbs ≤ 2*η := by omega

/-- A panel need only guarantee predictions given errors on its own
queries. The response function outside the panel is never observed. -/
def Predicts (qs : List Q) (decode : List Int → (Q → Int))
    (truth : Q → Int) (η δ : Nat) : Prop :=
  ∀ o : Q → Int, (∀ q ∈ qs, (o q - truth q).natAbs ≤ η) →
    Near δ (decode (qs.map o)) truth

theorem hit_needed {qs : List Q} {decode : List Int → (Q → Int)}
    {truth alt : Q → Int} {η δ : Nat}
    (h₀ : Predicts qs decode truth η δ) (h₁ : Predicts qs decode alt η δ)
    (sep : ∃ q, 2*δ < (truth q - alt q).natAbs) :
    ∃ q ∈ qs, 2*η < (truth q - alt q).natAbs := by
  apply Classical.byContradiction
  intro no
  let o : Q → Int := fun q => (truth q + alt q) / 2
  have e : ∀ q ∈ qs, (truth q - alt q).natAbs ≤ 2*η := by
    intro q hq
    exact Nat.le_of_not_gt (fun gt => no ⟨q,hq,gt⟩)
  obtain ⟨q,hq⟩ := sep
  have a := h₀ o (by intro i hi; have := e i hi; unfold o; omega) q
  have b := h₁ o (by intro i hi; have := e i hi; unfold o; omega) q
  omega

/-- If every query detects at most a fraction A/D of placements then
every fixed panel needs at least D/A queries, in cross-multiplied form.
For the heavy-name argument take A = (Bh)^n and D = m^n. The combinatorial
bound on the fraction of placements is an input to this statement. -/
theorem panel_lower {qs : List Q} {decode : List Int → (Q → Int)}
    {truth alt : X → Q → Int} {η δ A D : Nat}
    (xs : List X) (pos : 0 < xs.length)
    (h₀ : ∀ x ∈ xs, Predicts qs decode (truth x) η δ)
    (h₁ : ∀ x ∈ xs, Predicts qs decode (alt x) η δ)
    (sep : ∀ x ∈ xs, ∃ q, 2*δ < (truth x q - alt x q).natAbs)
    (rare : ∀ q ∈ qs, D * total xs (fun x => flag (2*η < (truth x q - alt x q).natAbs)) ≤
      A * xs.length) :
    D ≤ qs.length * A := by
  let hit : X → Q → Nat := fun x q => flag (2*η < (truth x q - alt x q).natAbs)
  have need : ∀ x ∈ xs, 1 ≤ total qs (hit x) := by
    intro x hx
    obtain ⟨q,hq,gt⟩ := hit_needed (h₀ x hx) (h₁ x hx) (sep x hx)
    have eq : hit x q = 1 := by simp only [hit,flag,ite_eq_left gt]
    exact eq ▸ term_le_total hq (hit x)
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    D * xs.length = D * total xs (fun _ => 1) := by rw [total_const,Nat.mul_one]
    _ ≤ D * total xs (fun x => total qs (hit x)) := Nat.mul_le_mul_left _ (total_mono need)
    _ = total qs (fun q => D * total xs (fun x => hit x q)) := by rw [total_mul,total_swap]
    _ ≤ total qs (fun _ => A * xs.length) := total_mono rare
    _ = _ := by rw [total_const,Nat.mul_assoc]


/-! ## Counting fixed panels of bounded order (§2) -/

def pop : {n : Nat} → Bits n → Nat
  | 0, _ => 0
  | n+1, x =>
    let z : Bool × Bits n := x
    if z.1 then pop z.2 + 1 else pop z.2

/-- Indicator of inclusion of the hidden set in the tested names. -/
def covers : {n : Nat} → Bits n → Bits n → Nat
  | 0, _, _ => 1
  | n+1, u, x =>
    let a : Bool × Bits n := u
    let b : Bool × Bits n := x
    if b.1 && !a.1 then 0 else covers a.2 b.2

theorem cbFalse {n : Nat} (u x : Bits n) (b : Bool) :
    covers (consBit b u) (consBit false x) = covers u x := by rw [covers]; rfl

theorem cbTrue {n : Nat} (u x : Bits n) :
    covers (consBit true u) (consBit true x) = covers u x := by rw [covers]; rfl

theorem cbMiss {n : Nat} (u x : Bits n) :
    covers (consBit false u) (consBit true x) = 0 := by rw [covers]; rfl

theorem popFalse {n : Nat} (u : Bits n) : pop (consBit false u) = pop u := by
  rw [pop]; rfl

theorem popTrue {n : Nat} (u : Bits n) : pop (consBit true u) = pop u + 1 := by
  rw [pop]; rfl

theorem names_count {n : Nat} (u : Bits n) (d : Nat) :
    total (layer n d) (covers u) = choose (pop u) d := by
  induction n generalizing d with
  | zero => cases d <;> rfl
  | succ n ih =>
    obtain ⟨b,z⟩ := (show Bool × Bits n from u)
    change total (layer (n+1) d) (covers (consBit b z)) = choose (pop (consBit b z)) d
    cases b <;> cases d <;>
      simp only [layer,total_map,total_append,cbFalse,cbTrue,cbMiss,popFalse,popTrue,
        total_zero,Nat.add_zero,ih,choose]


theorem choose_mono {m t : Nat} (h : m ≤ t) (d : Nat) : choose m d ≤ choose t d := by
  induction h with
  | refl => exact Nat.le_refl _
  | step prev ih =>
    cases d with
    | zero => rw [choose]; exact ih
    | succ d => rw [choose]; omega

/-- The exact lower bound of Theorem 1 from its hiding property.
Queries are arbitrary. Only their supports enter the count. -/
theorem order_lower {n d t η δ : Nat} {qs : List Q}
    {decode : List Int → (Q → Int)} {truth alt : Bits n → Q → Int}
    (mask : Q → Bits n) (size : ∀ q ∈ qs, pop (mask q) ≤ t)
    (hide : ∀ x ∈ layer n d, ∀ q ∈ qs, covers (mask q) x = 0 → truth x q = alt x q)
    (h₀ : ∀ x ∈ layer n d, Predicts qs decode (truth x) η δ)
    (h₁ : ∀ x ∈ layer n d, Predicts qs decode (alt x) η δ)
    (sep : ∀ x ∈ layer n d, ∃ q, 2*δ < (truth x q - alt x q).natAbs) :
    choose n d ≤ qs.length * choose t d := by
  have need : ∀ x ∈ layer n d, 1 ≤ total qs (fun q => covers (mask q) x) := by
    intro x hx
    obtain ⟨q,hq,gt⟩ := hit_needed (h₀ x hx) (h₁ x hx) (sep x hx)
    have nz : covers (mask q) x ≠ 0 := by
      intro eq
      rw [hide x hx q hq eq] at gt
      omega
    exact Nat.le_trans (Nat.pos_of_ne_zero nz) (term_le_total hq (fun i => covers (mask i) x))
  calc
    _ = total (layer n d) (fun _ => 1) := by rw [total_const,Nat.mul_one,layer_size]
    _ ≤ total (layer n d) (fun x => total qs (fun q => covers (mask q) x)) := total_mono need
    _ = total qs (fun q => total (layer n d) (covers (mask q))) := total_swap _ _ _
    _ ≤ total qs (fun _ => choose t d) := by
      apply total_mono
      intro q hq
      rw [names_count]
      exact choose_mono (size q hq) d
    _ = _ := total_const _ _

end Distinctions.Precision
