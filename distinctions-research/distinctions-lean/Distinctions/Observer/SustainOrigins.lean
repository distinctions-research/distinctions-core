module

public import Std

@[expose] public section

namespace Distinctions.Observer.SustainOrigins
variable {R : Type} [OfNat R 0] [OfNat R 1] [Add R] [Mul R] [LE R] [LT R]
def copies (x : R) : Nat → R
  | 0 => 0
  | n+1 => copies x n + x
def power (x : R) : Nat → R
  | 0 => 1
  | n+1 => x * power x n
def total (f : R → R) : List R → R
  | [] => 0
  | x::xs => f x + total f xs

/-- Elementary arithmetic assumptions for nonnegative magnitudes. -/
structure Mass (R : Type) [OfNat R 0] [OfNat R 1] [Add R] [Mul R] [LE R] [LT R] : Prop where
  az : ∀ x : R, x + 0 = x
  za : ∀ x : R, 0 + x = x
  ac : ∀ x y : R, x+y=y+x
  aa : ∀ x y z : R, x+y+z=x+(y+z)
  mz : ∀ x : R, x * 0 = 0
  mo : ∀ x : R, x * 1 = x
  om : ∀ x : R, 1 * x = x
  mc : ∀ x y : R, x*y=y*x
  ma : ∀ x y z : R, x*y*z=x*(y*z)
  left : ∀ x y z : R, x*(y+z)=x*y+x*z
  right : ∀ x y z : R, (x+y)*z=x*z+y*z
  pos : (0:R) < 1
  nn : ∀ x : R, 0 ≤ x
  refl : ∀ x : R, x ≤ x
  trans : ∀ {x y z : R}, x ≤ y → y ≤ z → x ≤ z
  le_lt : ∀ {x y z : R}, x ≤ y → y < z → x < z
  lt_le : ∀ {x y z : R}, x < y → y ≤ z → x < z
  ir : ∀ x : R, ¬ x < x
  weak : ∀ {x y : R}, x < y → x ≤ y
  tri : ∀ x y : R, x < y ∨ x = y ∨ y < x
  ad : ∀ {x y z w : R}, x ≤ y → z ≤ w → x+z ≤ y+w
  ads : ∀ x {y z : R}, y < z → x+y < x+z
  mu : ∀ x {y z : R}, y ≤ z → x*y ≤ x*z
  mus : ∀ {x y z : R}, 0 < x → y < z → x*y < x*z
  diff : ∀ {x y : R}, x < y → ∃ d : R, 0 < d ∧ y=x+d
  arch : ∀ x y : R, 0 < y → ∃ n : Nat, x < copies y n

namespace Mass
variable (M : Mass R)
include M

theorem strict {x y : R} (h : ¬ y ≤ x) : x < y := by
  rcases M.tri x y with l|e|r
  · exact l
  · exact False.elim (h (e ▸ M.refl x))
  · exact False.elim (h (M.weak r))

theorem product {x y : R} (hx : 0 < x) (hy : 0 < y) : 0 < x*y := by
  have k := M.mus hx hy
  rwa [M.mz] at k

theorem width_cap (xs : List R) (δ : R) (cap : ∀ x ∈ xs, x ≤ δ) :
    total (fun x => x*x) xs ≤ δ * total id xs := by
  induction xs with
  | nil => simp only [total, M.mz]; exact M.refl _
  | cons x xs ih =>
    simp only [total, id, M.left]
    apply M.ad
    · rw [M.mc δ]; exact M.mu x (cap x (by simp))
    · exact ih (fun y h => cap y (by simp [h]))

theorem no_single (xs : List R) (E W δ : R) (width : total id xs = W)
    (energy : E ≤ total (fun x => x*x) xs) (small : δ*W < E) :
    ¬ ∀ x ∈ xs, x ≤ δ := by
  intro cap
  rw [← width] at small
  exact M.ir E (M.le_lt (M.trans energy (M.width_cap xs δ cap)) small)

theorem block_gap {p r k : R} (balance : p+r=1) (branch : 0<r) (loss : k<1) :
    p+r*k < 1 := by
  have h := M.ads p (M.mus branch loss)
  rwa [M.mo, balance] at h

theorem down {q : R} (hq : q<1) (x : R) : q*x ≤ x := by
  have h := M.mu x (M.weak hq)
  rwa [M.mo, M.mc x] at h

theorem budget {q δ ε : R} {f : Nat → R} (hq : q<1) (hd : q+δ=1)
    (step : ∀ n, f (n+1) ≤ q*f n) (n : Nat) (h : ε ≤ f n) :
    copies (δ*ε) n + f n ≤ f 0 := by
  induction n with
  | zero => rw [copies, M.za]; exact M.refl _
  | succ n ih =>
    have inc := M.trans (step n) (M.down hq (f n))
    have b := M.ad (M.mu δ (M.trans h inc)) (step n)
    rw [M.ac (δ*f n), ← M.right, hd, M.om] at b
    rw [copies, M.aa]
    exact M.trans (M.ad (M.refl _) b) (ih (M.trans h inc))

theorem extinction {q : R} {f : Nat → R} (hq : q<1)
    (step : ∀ n, f (n+1) ≤ q*f n) (ε : R) (he : 0<ε) :
    ∃ N : Nat, ∀ n ≥ N, f n < ε := by
  obtain ⟨δ, hd, bal⟩ := M.diff hq
  obtain ⟨N, hN⟩ := M.arch (f 0) _ (M.product hd he)
  refine ⟨N, ?_⟩
  intro n hn
  induction hn with
  | refl =>
    apply M.strict
    intro h
    have b := M.budget hq bal.symm step N h
    have k := M.ad (M.refl (copies (δ*ε) N)) (M.nn (f N))
    rw [M.az] at k
    exact M.ir (f 0) (M.lt_le hN (M.trans k b))
  | @step n _ ih => exact M.le_lt (M.trans (step n) (M.down hq _)) ih


theorem iterate {q : R} {f : Nat → R} (step : ∀ n, f (n+1) ≤ q*f n) (n : Nat) :
    f n ≤ power q n * f 0 := by
  induction n with
  | zero => rw [power, M.om]; exact M.refl _
  | succ n ih =>
    rw [power, M.ma]
    exact M.trans (step n) (M.mu _ ih)

theorem cancel {a b c : R} (h : a+b=a+c) : b=c := by
  rcases M.tri b c with l|e|r
  · have k := M.ads a l
    rw [h] at k
    exact False.elim (M.ir _ k)
  · exact e
  · have k := M.ads a r
    rw [h] at k
    exact False.elim (M.ir _ k)

theorem block_bound {s t p r k : R} (localBal : s+t=1) (bal : p+r=1)
    (cap : s ≤ p) (hk : k < 1) : s+t*k ≤ p+r*k := by
  rcases M.tri s p with l|e|g
  · obtain ⟨d, _, hd⟩ := M.diff l
    rw [hd, M.aa] at bal
    have h := M.cancel (localBal.trans bal.symm)
    rw [h, hd, M.right, M.aa]
    rw [M.mc d k]
    exact M.ad (M.refl _) (M.ad (M.down hk d) (M.refl _))
  · subst s
    rw [M.cancel (localBal.trans bal.symm)]
    exact M.refl _
  · exact False.elim (M.ir _ (M.lt_le g cap))

/-- The split can vary by block. A branch pays two copies of the current bound. -/
theorem branching {p r k : R} (bal : p+r=1) (hr : 0<r) (hk : k<1)
    {f : Nat → R} (start : f 0 ≤ k)
    (step : ∀ n, ∃ s t, s+t=1 ∧ s ≤ p ∧ f (n+1) ≤ s*f n+t*(f n*f n)) :
    (∀ n, f n ≤ power (p+r*k) n * k) ∧
    ∀ ε : R, 0<ε → ∃ N : Nat, ∀ n ≥ N, f n < ε := by
  have gap := M.block_gap bal hr hk
  have one : ∀ n, f n ≤ k → f (n+1) ≤ (p+r*k)*f n := by
    intro n hb
    obtain ⟨s,t,localBal,hs,hsplit⟩ := step n
    have mid := M.ad (M.refl (s*f n)) (M.mu t (M.mu (f n) hb))
    rw [M.mc (f n) k, ← M.ma t k, ← M.right s (t*k)] at mid
    rw [M.mc (s+t*k) (f n)] at mid
    rw [M.mc (p+r*k)]
    exact M.trans hsplit (M.trans mid (M.mu (f n) (M.block_bound localBal bal hs hk)))
  have bound : ∀ n, f n ≤ k := by
    intro n
    induction n with
    | zero => exact start
    | succ n ih => exact M.trans (one n ih) (M.trans (M.down gap _) ih)
  have contraction := fun n => one n (bound n)
  exact ⟨fun n => M.trans (M.iterate contraction n) (M.mu _ start), M.extinction gap contraction⟩

theorem shuffle (a b c d : R) : a+b+(c+d)=a+c+(b+d) := by
  rw [M.aa, ← M.aa b, M.ac b c, M.aa c, ← M.aa]

theorem pair_strict {u v : R} (h : u<v) : u*v+v*u < u*u+v*v := by
  obtain ⟨d, hd, e⟩ := M.diff h
  have k := M.mus hd h
  rw [M.mc d u, M.mc d v] at k
  conv => lhs; lhs; rw [e, M.left]
  conv => rhs; rhs; rhs; rw [e]
  rw [M.left, M.ac (u*u+u*d), ← M.aa, M.ac (v*u), M.aa]
  exact M.ads _ (M.ads _ k)


theorem sq_mono {u v : R} (h : u ≤ v) : u*u ≤ v*v := by
  have a := M.mu u h
  rw [M.mc u v] at a
  exact M.trans a (M.mu v h)

theorem double_inj {u v : R} (e : u+u=v+v) : u=v := by
  have fail : ∀ x y : R, x+x=y+y → x<y → False := by
    intro x y d h
    have k := M.ads x h
    have l := M.ad (M.weak h) (M.refl y)
    rw [d] at k
    exact M.ir _ (M.lt_le k l)
  rcases M.tri u v with a|b|c
  · exact False.elim (fail u v e a)
  · exact b
  · exact False.elim (fail v u e.symm c)

theorem sq_inj {u v : R} (e : u*u=v*v) : u=v := by
  have fail : ∀ x y : R, x*x=y*y → x<y → False := by
    intro x y d h
    have k := M.mu x (M.weak h)
    rw [d, M.mc x y] at k
    exact M.ir _ (M.le_lt k (M.mus (M.le_lt (M.nn x) h) h))
  rcases M.tri u v with a|b|c
  · exact False.elim (fail u v e a)
  · exact b
  · exact False.elim (fail v u e.symm c)

theorem roots {a b u v : R} (bal : a+b=1) (ha : u*u=a+a) (hb : v*v=b+b) :
    u*u+v*v=1+1 := by
  rw [ha, hb, M.shuffle, bal]

theorem factor_strict {u v h : R} (norm : u*u+v*v=1+1) (half : h+h=1) (ne : u≠v) :
    h*(u+v) < 1 := by
  have cross : u*v+v*u < u*u+v*v := by
    rcases M.tri u v with lt|eq|gt
    · exact M.pair_strict lt
    · exact False.elim (ne eq)
    · rw [M.ac (u*v), M.ac (u*u)]
      exact M.pair_strict gt
  have sq : (u+v)*(u+v) < (1+1)*(1+1) := by
    rw [M.right u v, M.left u, M.left v, M.ac (v*u), M.shuffle,
        M.right 1 1, M.om]
    rw [norm] at cross ⊢
    exact M.ads _ cross
  have lin : u+v < 1+1 := by
    apply M.strict
    intro g
    exact M.ir _ (M.lt_le sq (M.sq_mono g))
  apply M.strict
  intro bad
  have k := M.ad bad bad
  rw [← M.right, half, M.om] at k
  exact M.ir _ (M.lt_le lin k)

theorem equality_case {a b u v h : R} (bal : a+b=1) (ha : u*u=a+a) (hb : v*v=b+b)
    (half : h+h=1) : h*(u+v)=1 ↔ a=b := by
  constructor
  · intro e
    by_cases c : u=v
    · subst v
      exact M.double_inj (ha.symm.trans hb)
    · have k := M.factor_strict (M.roots bal ha hb) half c
      rw [e] at k
      exact False.elim (M.ir _ k)
  · intro e
    subst b
    have hu : u=1 := M.sq_inj (ha.trans (bal.trans (M.om 1).symm))
    have hv : v=1 := M.sq_inj (hb.trans (bal.trans (M.om 1).symm))
    rw [hu,hv,M.left,M.mo,half]


/-- Every list entry is a distinct route, even when numerical scores coincide. -/
def routes (u v : R) : Nat → List R
  | 0 => [1]
  | n+1 => (routes u v n).map (u*·) ++ (routes u v n).map (v*·)

omit M [OfNat R 0] [Add R] [LE R] [LT R] in
theorem route_count (u v : R) (n : Nat) : (routes u v n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [routes, List.length_append, List.length_map, ih, Nat.pow_succ, Nat.mul_two]

theorem power_mul (x y : R) (n : Nat) : power x n * power y n = power (x*y) n := by
  induction n with
  | zero => rw [power, power, power, M.mo]
  | succ n ih =>
    rw [power, power, power, M.ma, ← M.ma (power x n), M.mc (power x n) y,
        M.ma y, ih, M.ma]

theorem total_append (f : R → R) (xs ys : List R) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => rw [List.nil_append, total, M.za]
  | cons x xs ih => rw [List.cons_append, total, total, ih, M.aa]

theorem total_scale (f : R → R) (mul : ∀ x y, f (x*y) = f x*f y)
    (xs : List R) (c : R) : total f (xs.map (c*·)) = f c * total f xs := by
  induction xs with
  | nil => rw [List.map_nil, total, M.mz]
  | cons x xs ih =>
    rw [List.map_cons, total, ih, total, mul, M.left]

theorem total_product (f : R → R) (unit : f 1 = 1) (mul : ∀ x y, f (x*y) = f x*f y)
    (u v : R) (n : Nat) : total f (routes u v n) = power (f u+f v) n := by
  induction n with
  | zero => rw [routes, total, total, M.az, unit, power]
  | succ n ih =>
    rw [routes, M.total_append, M.total_scale f mul, M.total_scale f mul,
      ih, ← M.right, power]

theorem mean_root (u v h : R) (n : Nat) :
    power h n * total id (routes u v n) = power (h*(u+v)) n := by
  rw [M.total_product id rfl (fun _ _ => rfl), M.power_mul]
  rfl

theorem mean_square {u v h : R} (norm : u*u+v*v=1+1) (half : h+h=1) (n : Nat) :
    power h n * total (fun x => x*x) (routes u v n) = 1 := by
  have mul : ∀ x y : R, x*y*(x*y) = x*x*(y*y) := by
    intro x y
    rw [M.ma, ← M.ma y, M.mc y x, M.ma x y, M.ma]
  rw [M.total_product (fun x => x*x) (M.mo 1) mul, M.power_mul, norm, M.left, M.mo, half]
  clear mul
  induction n with
  | zero => rfl
  | succ n ih => rw [power, M.om, ih]


theorem half_gap {h : R} (half : h+h=1) : 0<h ∧ h<1 := by
  have hp : 0<h := by
    apply M.strict
    intro z
    have q := M.ad z z
    rw [half, M.az] at q
    exact M.ir _ (M.lt_le M.pos q)
  have c := M.ads h hp
  rw [M.az, half] at c
  exact ⟨hp,c⟩

theorem small_scale {h E : R} (half : h+h=1) (positive : 0<E) (W : R) :
    ∃ δ : R, 0<δ ∧ δ*W<E := by
  obtain ⟨hp,hs⟩ := M.half_gap half
  have step : ∀ n, power h (n+1)*W ≤ h*(power h n * W) := by
    intro n
    rw [power, M.ma]
    exact M.refl _
  have hp' : ∀ n, 0 < power h n := by
    intro n
    induction n with
    | zero => exact M.pos
    | succ n ih => exact M.product hp ih
  obtain ⟨N,hN⟩ := M.extinction (f := fun n => power h n * W) hs step E positive
  exact ⟨power h N, hp' N, hN N (Nat.le_refl _)⟩

/- At least this amplitude is needed. A squared-response threshold is its square. -/
variable [DecidableRel (α := R) (· ≤ ·)]
def kept (cut : R) (xs : List R) := xs.filter (fun x => decide (cut ≤ x))
def fraction (h cut u v : R) (n : Nat) :=
  power h n * copies (1 : R) (kept cut (routes u v n)).length

theorem count_bound (cut : R) (xs : List R) :
    cut * copies (1:R) (kept cut xs).length ≤ total id xs := by
  unfold kept
  induction xs with
  | nil => simp only [List.filter_nil,List.length_nil,copies,M.mz,total]; exact M.refl _
  | cons x xs ih =>
    by_cases good : cut ≤ x
    · simp only [List.filter_cons, good, decide_true, if_true, List.length_cons,
        copies, M.left, M.mo, total, id]
      rw [M.ac _ cut]
      exact M.ad good ih
    · simp only [List.filter_cons, good, decide_false, Bool.false_eq_true, if_false, total, id]
      have k := M.ad (M.nn x) ih
      rw [M.za] at k
      exact k

theorem fair_bound (cut h u v : R) (n : Nat) :
    cut * fraction h cut u v n ≤ power (h*(u+v)) n := by
  unfold fraction
  rw [← M.mean_root, ← M.ma, M.mc cut, M.ma]
  exact M.mu _ (M.count_bound _ _)

theorem rare {a b u v h : R} (bal : a+b=1) (ha : u*u=a+a) (hb : v*v=b+b)
    (half : h+h=1) (ne : a≠b) (cut : R) (hc : 0<cut) (η : R) (he : 0<η) :
    ∃ N : Nat, ∀ n ≥ N, fraction h cut u v n < η := by
  have uv : u≠v := by
    intro e
    subst v
    exact ne (M.double_inj (ha.symm.trans hb))
  have gap := M.factor_strict (M.roots bal ha hb) half uv
  obtain ⟨N, hN⟩ := M.extinction (f := power (h*(u+v))) gap (fun _ => M.refl _)
    _ (M.product hc he)
  refine ⟨N, fun n hn => M.strict ?_⟩
  intro high
  have k := M.trans (M.mu cut high) (M.fair_bound cut h u v n)
  exact M.ir _ (M.le_lt k (hN n hn))


def below (xs : List R) := xs.filter (fun x => !(decide (1 ≤ x)))
def energy (xs : List R) := total (fun x => x*x) xs
def lowMass (h u v : R) (n : Nat) :=
  power h n * energy (below (routes u v n))

theorem split_energy (xs : List R) :
    energy (kept 1 xs) + energy (below xs) = energy xs := by
  unfold energy kept below
  induction xs with
  | nil => simp only [List.filter_nil, total, M.az]
  | cons x xs ih =>
    by_cases g : 1 ≤ x
    · simp only [List.filter_cons, g, decide_true, if_true, Bool.not_true,
        Bool.false_eq_true, if_false, total, M.aa, ih]
    · simp only [List.filter_cons, g, decide_false, Bool.false_eq_true,
        if_false, Bool.not_false, if_true, total]
      rw [← M.aa, M.ac _ (x*x), M.aa, ih]

theorem overlap (xs : List R) :
    copies (1:R) (kept 1 xs).length + energy (below xs) ≤ total id xs := by
  unfold energy kept below
  induction xs with
  | nil => simp only [List.filter_nil, List.length_nil, total, copies, M.az]; exact M.refl _
  | cons x xs ih =>
    by_cases g : 1 ≤ x
    · simp only [List.filter_cons, g, decide_true, if_true, Bool.not_true,
        Bool.false_eq_true, if_false, List.length_cons, copies, total, id]
      rw [M.ac _ (1:R), M.aa]
      exact M.ad g ih
    · simp only [List.filter_cons, g, decide_false, Bool.false_eq_true,
        if_false, Bool.not_false, if_true, total, id]
      rw [← M.aa, M.ac _ (x*x), M.aa]
      exact M.ad (M.down (M.strict g) x) ih

theorem overlap_bound (h u v : R) (n : Nat) :
    fraction h 1 u v n + lowMass h u v n ≤ power (h*(u+v)) n := by
  unfold fraction lowMass
  rw [← M.left, ← M.mean_root]
  exact M.mu _ (M.overlap _)

theorem separation {a b u v h : R} (bal : a+b=1) (ha : u*u=a+a) (hb : v*v=b+b)
    (half : h+h=1) (ne : a≠b) (η : R) (he : 0<η) :
    ∃ N : Nat, ∀ n ≥ N,
      fraction h 1 u v n + lowMass h u v n < η ∧
      power h n * energy (kept 1 (routes u v n)) + lowMass h u v n = 1 := by
  have uv : u≠v := by
    intro e
    subst v
    exact ne (M.double_inj (ha.symm.trans hb))
  have norm := M.roots bal ha hb
  have gap := M.factor_strict norm half uv
  obtain ⟨N, hN⟩ := M.extinction (f := power (h*(u+v))) gap (fun _ => M.refl _) η he
  refine ⟨N, fun n hn => ⟨M.le_lt (M.overlap_bound h u v n) (hN n hn), ?_⟩⟩
  unfold lowMass
  rw [← M.left, M.split_energy]
  exact M.mean_square norm half n


omit [DecidableRel (α := R) (· ≤ ·)] in
theorem flat {a b u v : R} (bal : a+b=1) (ha : u*u=a+a) (hb : v*v=b+b)
    (eq : a=b) (n : Nat) : ∀ x ∈ routes u v n, x=1 := by
  subst b
  have hu : u=1 := M.sq_inj (ha.trans (bal.trans (M.om 1).symm))
  have hv : v=1 := M.sq_inj (hb.trans (bal.trans (M.om 1).symm))
  induction n with
  | zero => simp [routes]
  | succ n ih =>
    intro x hx
    rw [routes, List.mem_append] at hx
    rcases hx with p|p
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp p
      rw [hu, M.om, ih y hy]
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp p
      rw [hv, M.om, ih y hy]

omit [DecidableRel (α := R) (· ≤ ·)] in
theorem persistent_width {E W h : R} (cuts : Nat → List R)
    (width : ∀ n, total id (cuts n) = W)
    (energyFloor : ∀ n, E ≤ total (fun x => x*x) (cuts n)) (positive : 0<E)
    (half : h+h=1) :
    ∃ δ : R, 0<δ ∧ ∀ n, ∃ x ∈ cuts n, δ<x := by
  obtain ⟨δ,hδ,small⟩ := M.small_scale half positive W
  refine ⟨δ, hδ, fun n => ?_⟩
  apply Classical.byContradiction
  intro no
  apply M.no_single (cuts n) E W δ (width n) (energyFloor n) small
  intro x hx
  rcases M.tri x δ with l|e|g
  · exact M.weak l
  · rw [e]; exact M.refl _
  · exact False.elim (no ⟨x, hx, g⟩)


section
omit [DecidableRel (α := R) (· ≤ ·)]

def widthTotal (xs : List (R × R)) := total id (xs.map Prod.fst)
def mixed (xs : List (R × R)) := total id (xs.map (fun t => t.1*t.2))

theorem mixed_bound (xs : List (R × R)) (δ : R) (cap : ∀ t ∈ xs, t.2 ≤ δ) :
    mixed xs ≤ δ * widthTotal xs := by
  unfold mixed widthTotal
  induction xs with
  | nil => simp only [List.map_nil, total, M.mz]; exact M.refl _
  | cons t xs ih =>
    simp only [List.map_cons, total, id, M.left]
    rw [M.mc δ t.1]
    exact M.ad (M.mu t.1 (cap t (by simp))) (ih (fun y p => cap y (by simp [p])))

/-- We may choose a different finite cut for every tolerance. -/
theorem orthogonal {C W h : R} (half : h+h=1)
    (mortality : ∀ δ : R, 0<δ → ∃ xs : List (R × R),
      widthTotal xs = W ∧ C ≤ mixed xs ∧ ∀ t ∈ xs, t.2 ≤ δ) : C = 0 := by
  rcases M.tri 0 C with pos|eq|neg
  · obtain ⟨δ,hδ,small⟩ := M.small_scale half pos W
    obtain ⟨xs,w,floorC,cap⟩ := mortality δ hδ
    have b := M.mixed_bound xs _ cap
    rw [w] at b
    exact False.elim (M.ir _ (M.le_lt (M.trans floorC b) small))
  · exact eq.symm
  · exact False.elim (M.ir _ (M.le_lt (M.nn C) neg))

theorem fair_normalization {h : R} (half : h+h=1) (n : Nat) :
    power h n * copies (1:R) (2^n) = 1 := by
  have count : ∀ xs : List R, total (fun _ => (1:R)) xs = copies 1 xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [total, ih, List.length_cons, copies, M.ac]
  rw [← route_count h h, ← count, M.total_product (fun _ => (1:R)) rfl
    (fun _ _ => (M.om _).symm), M.power_mul, M.left, M.mo, half]
  induction n with
  | zero => rfl
  | succ n ih => rw [power, M.om, ih]

end

section
omit [DecidableRel (α := R) (· ≤ ·)]
/-- A deterministic finite history. The subtrees need not have the same depth. -/
inductive Fork where
  | tip
  | node (l r : Fork)

def through : Nat → Fork → Prop
  | 0, _ => True
  | _+1, .tip => False
  | n+1, .node l r => through n l ∧ through n r

def meanAt (h u v : R) (f : R → R) : Fork → R → R
  | .tip, x => f x
  | .node l r, x => h * (meanAt h u v f l (u*x) + meanAt h u v f r (v*x))

theorem one_split (u v h x : R) :
    meanAt h u v id (.node .tip .tip) x = h*(u+v)*x := by
  rw [M.ma, M.right]
  rfl

theorem tree_mass {u v h : R} (norm : u*u+v*v=1+1) (half : h+h=1)
    (t : Fork) (x : R) : meanAt h u v (fun y => y*y) t x = x*x := by
  induction t generalizing x with
  | tip => rfl
  | node l r L B =>
    have mul' : ∀ z y : R, z*y*(z*y)=z*z*(y*y) := by
      intro z y
      rw [M.ma, ← M.ma y, M.mc y z, M.ma z y, M.ma]
    rw [meanAt, L, B, mul' u, mul' v,
      ← M.right, norm, ← M.ma, M.left, M.mo, half, M.om]

variable [DecidableRel (α := R) (· < ·)]
def errorAt (x : R) : R := if 1 < x then 1 else x*x

theorem leaf_error (x : R) : errorAt x ≤ x := by
  unfold errorAt
  split
  · exact M.weak ‹_›
  · rename_i bad
    rcases M.tri x 1 with l|e|g
    · exact M.down l x
    · rw [e, M.mo]; exact M.refl _
    · exact False.elim (bad g)

omit [DecidableRel (α := R) (· < ·)] in
theorem fork_bound {h u v : R} (hq : h*(u+v)<1) (f : R → R) (cap : ∀ x, f x ≤ x)
    (n : Nat) (t : Fork) (x : R) (depth : through n t) :
    meanAt h u v f t x ≤ power (h*(u+v)) n * x := by
  have combine : ∀ l r : Fork, ∀ x c : R,
      meanAt h u v f l (u*x) ≤ c*(u*x) → meanAt h u v f r (v*x) ≤ c*(v*x) →
      meanAt h u v f (.node l r) x ≤ (h*(u+v)*c)*x := by
    intro l r x c L B
    have a := M.mu h (M.ad L B)
    rw [← M.left c, ← M.right, ← M.ma c, M.mc c (u+v),
      ← M.ma h, ← M.ma h] at a
    exact a
  induction n generalizing t x with
  | zero =>
    rw [power, M.om]
    clear depth
    induction t generalizing x with
    | tip => exact cap x
    | node l r L B =>
      have a := L (u*x)
      have b := B (v*x)
      have z := M.mu h (M.ad a b)
      rw [← M.right, ← M.ma] at z
      exact M.trans z (M.down hq _)
  | succ n ih =>
    cases t with
    | tip => exact False.elim depth
    | node l r =>
      rw [power]
      exact combine l r x _ (ih _ _ depth.1) (ih _ _ depth.2)

theorem all_trees {a b u v h : R} (bal : a+b=1) (ha : u*u=a+a) (hb : v*v=b+b)
    (half : h+h=1) (ne : a≠b) (η : R) (he : 0<η) :
    ∃ N : Nat, ∀ t : Fork, through N t → meanAt h u v errorAt t 1 < η := by
  have uv : u≠v := by
    intro e
    subst v
    exact ne (M.double_inj (ha.symm.trans hb))
  have gap := M.factor_strict (M.roots bal ha hb) half uv
  obtain ⟨N, hN⟩ := M.extinction (f := power (h*(u+v))) gap (fun _ => M.refl _) η he
  refine ⟨N, fun t depth => ?_⟩
  have bnd := M.fork_bound gap errorAt M.leaf_error N t 1 depth
  rw [M.mo] at bnd
  exact M.le_lt bnd (hN N (Nat.le_refl _))

end
end Mass
end Distinctions.Observer.SustainOrigins
