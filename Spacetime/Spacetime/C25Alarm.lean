module

public import Std

@[expose] public section

namespace Distinctions.C25
variable {V : Type}

def total : List V → (V → Rat) → Rat
  | [], _ => 0
  | i::is, f => f i + total is f

theorem total_constant (is : List V) (c : Rat) :
    total is (fun _ => c) = (is.length : Rat) * c := by
  induction is with
  | nil => simp [total]
  | cons i is ih => rw [total,ih,List.length_cons]; grind

theorem total_add (is : List V) (f g : V → Rat) :
    total is (fun i => f i + g i) = total is f + total is g := by
  induction is with
  | nil => simp [total]; grind
  | cons i is ih => simp only [total,ih]; grind

theorem total_sub (is : List V) (f g : V → Rat) :
    total is (fun i => f i - g i) = total is f - total is g := by
  induction is with
  | nil => simp [total]; grind
  | cons i is ih => simp only [total,ih]; grind

theorem total_mul (is : List V) (f : V → Rat) (c : Rat) :
    total is (fun i => c * f i) = c * total is f := by
  induction is with
  | nil => simp [total]
  | cons i is ih => simp only [total,ih]; grind

theorem total_mono (is : List V) (f g : V → Rat)
    (h : ∀ i ∈ is, f i ≤ g i) : total is f ≤ total is g := by
  induction is with
  | nil => exact Rat.le_refl
  | cons i is ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    simp only [total]
    grind

theorem square_nonneg (x : Rat) : 0 ≤ x^2 := by
  rw [show x^2 = x*x by grind]
  rcases Rat.nonneg_total x with h|h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg h h
    grind


theorem cross_square (is : List V) (x y : V → Rat) (a b : Rat) :
    2*a*b*total is (fun i => x i*y i) ≤
    a^2*total is (fun i => (y i)^2) + b^2*total is (fun i => (x i)^2) := by
  have h := total_mono is (fun i => 2*a*b*(x i*y i))
    (fun i => a^2*(y i)^2 + b^2*(x i)^2) (by
      intro i _
      have e := square_nonneg (a*y i-b*x i)
      grind)
  rw [total_mul,total_add,total_mul,total_mul] at h
  exact h

theorem cauchy (is : List V) (x y : V → Rat) :
    (total is (fun i => x i*y i))^2 ≤
      total is (fun i => (x i)^2) * total is (fun i => (y i)^2) := by
  induction is with
  | nil => simp only [total]; grind
  | cons i is ih =>
    have h := cross_square is x y (x i) (y i)
    simp only [total]
    grind


variable {W I J : Type}

theorem exchange (xs : List V) (ys : List W) (f : V → W → Rat) :
    total xs (fun i => total ys (f i)) =
      total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    simp only [total]
    rw [total_constant]
    grind
  | cons x xs ih =>
    simp only [total]
    rw [total_add,ih]

-- Finite real-amplitude verification over Rat.  The two vectors on each
-- block are the actual output and a proposed perfect Bell return.
def dot (xs : List V) (x y : V → Rat) := total xs (fun i => x i * y i)
def sq (xs : List V) (x : V → Rat) := total xs (fun i => (x i)^2)

theorem bound_of_square (x b : Rat) (hb : 0 ≤ b) (hs : x^2 ≤ b^2) :
    -b ≤ x ∧ x ≤ b := by
  constructor
  · apply Classical.byContradiction
    intro hf
    have := Rat.mul_pos (show 0 < -x-b by grind) (show 0 < -x+b by grind)
    grind
  · apply Classical.byContradiction
    intro hf
    have := Rat.mul_pos (show 0 < x-b by grind) (show 0 < x+b by grind)
    grind

theorem square_of_bound (x b : Rat) (lo : -b ≤ x) (hi : x ≤ b) : x^2 ≤ b^2 := by
  have := Rat.mul_nonneg (show 0 ≤ b-x by grind) (show 0 ≤ b+x by grind)
  grind

theorem projected_bound (xs : List V) (x y : V → Rat) (p a : Rat)
    (hp : 0 ≤ p) (ha : 0 ≤ a)
    (hx : sq xs x = p*a^2) (hy : sq xs y = p) :
    -(p*a) ≤ dot xs x y ∧ dot xs x y ≤ p*a := by
  apply bound_of_square _ _ (Rat.mul_nonneg hp ha)
  have h : (dot xs x y)^2 ≤ sq xs x * sq xs y := cauchy xs x y
  rw [hx,hy] at h
  grind

theorem alarm_bound (xs : List V) (ys : List W) (x u : V → Rat) (y v : W → Rat)
    (p s a b : Rat) (hp : 0 ≤ p) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : sq xs x = p*a^2) (hu : sq xs u = p)
    (hy : sq ys y = s*b^2) (hv : sq ys v = s) :
    (dot xs x u + dot ys y v)^2 ≤ (p*a+s*b)^2 := by
  obtain ⟨l,r⟩ := projected_bound xs x u p a hp ha hx hu
  obtain ⟨l',r'⟩ := projected_bound ys y v s b hs hb hy hv
  apply square_of_bound <;> grind

-- An outcome with no false positives cannot be certified exact from the
-- local positions alone, even if its mass is very small.
theorem unambiguous_loss (s d b f : Rat) (hd : d = s*b^2) (hp : s < 1)
    (pos : 0 < d) (hb : f ≤ (s*b)^2) : f < d := by
  have h := Rat.mul_pos pos (show 0 < 1-s by grind)
  rw [hd] at h ⊢
  grind

def gap (x y : Rat) := if x^2 ≤ y^2 then y-x else x-y
def distance2 (xs : List V) (x y : V → Rat) :=
  total xs (fun i => (gap (x i) (y i)) * (x i+y i))
def score (xs : List V) (x y : V → Rat) (p s : Rat) :=
  sq xs (fun i => p*x i+s*y i)

theorem gap_abs (x y : Rat) :
    gap x y * (x+y) = if x^2 ≤ y^2 then y^2-x^2 else x^2-y^2 := by
  unfold gap
  split <;> grind

theorem gap_sq (x y : Rat) :
    (gap x y)^2 = x^2+y^2-2*(x*y) := by
  unfold gap
  split <;> grind

theorem sum_sq (x y : Rat) : (x+y)^2 = x^2+y^2+2*(x*y) := by grind

theorem contrast (xs : List V) (x y : V → Rat)
    (hx : sq xs x = 1) (hy : sq xs y = 1) :
    (distance2 xs x y)^2 + 4*(dot xs x y)^2 ≤ 4 := by
  have h := cauchy xs (fun i => gap (x i) (y i)) (fun i => x i + y i)
  unfold sq at hx hy
  simp only [gap_sq,sum_sq,total_sub,total_add,total_mul,hx,hy] at h
  unfold distance2 dot
  grind

theorem score_eq (xs : List V) (x y : V → Rat)
    (p s : Rat) (hx : sq xs x = 1) (hy : sq xs y = 1) :
    score xs x y p s = p^2+s^2+(2*p*s)*dot xs x y := by
  have eq : ∀ a b : Rat, (p*a+s*b)^2 = p^2*a^2+s^2*b^2+(2*p*s)*(a*b) := by
    intro a b
    grind
  unfold score sq dot
  unfold sq at hx hy
  simp only [eq,total_add,total_mul,hx,hy]
  grind

-- Delta in section 06 equals s times distance2 divided by 2.
theorem detector_curve (xs : List V) (x y : V → Rat)
    (p s D : Rat) (hx : sq xs x = 1) (hy : sq xs y = 1)
    (hd : 2*D = s * distance2 xs x y) :
    (score xs x y p s - p^2-s^2)^2 + (2*p*D)^2 ≤ (2*p*s)^2 := by
  rw [score_eq xs x y p s hx hy,
      show 2*p*D=p*(s*distance2 xs x y) by rw [← hd]; grind]
  have h := Rat.mul_le_mul_of_nonneg_left (contrast xs x y hx hy) (square_nonneg (p*s))
  grind

theorem binary_saturates (u v : Rat) (h : u^2+v^2=1) :
    (u^2-v^2)^2+(2*u*v)^2=1 := by
  rw [show (u^2-v^2)^2+(2*u*v)^2=(u^2+v^2)^2 by grind,h]
  grind


-- Coordinates on the two placements, using the unnormalized alarm
-- vector W0 = E1 − r E0.  The omitted tensor factor is the whole old job.
abbrev Pair := Rat × Rat
def scale (c : Rat) (x : Pair) : Pair := (c*x.1,c*x.2)
def minus (x y : Pair) : Pair := (x.1-y.1,x.2-y.2)
def place0 : Pair := (1,0)
def place1 (r : Rat) : Pair := (r,1)
def miss0 : Pair := (0,1)
def miss1 (r : Rat) : Pair := (1-r^2,-r)
def hit0 (x : Pair) : Pair := (x.1,0)
def hit1 (r : Rat) (x : Pair) := scale (r*x.1+(1-r^2)*x.2) (place1 r)
def ip (r : Rat) (x y : Pair) := x.1*y.1+(1-r^2)*(x.2*y.2)

theorem placements (r : Rat) :
    ip r place0 (place1 r) = r ∧ ip r (place1 r) (place1 r) = 1 ∧
    ip r miss0 miss0 = 1-r^2 ∧ ip r (miss1 r) (miss1 r) = 1-r^2 := by
  simp only [ip,place0,place1,miss0,miss1]
  grind

theorem projectors (r : Rat) (v : Pair) :
    hit0 v = scale (ip r place0 v) place0 ∧
    hit1 r v = scale (ip r (place1 r) v) (place1 r) := by
  simp only [ip,place0,place1,hit0,hit1,scale,Prod.mk.injEq]
  grind

theorem first_alarm (r : Rat) :
    hit0 (place1 r) = scale r place0 ∧
    minus (place1 r) (hit0 (place1 r)) = miss0 := by
  simp only [place0,place1,hit0,scale,minus,miss0,Prod.mk.injEq]
  grind

theorem contraction (r : Rat) (v : Pair) :
    hit0 (hit1 r (hit0 v)) = scale (r^2) (hit0 v) := by
  simp only [hit0,hit1,place1,scale,Prod.mk.injEq]
  grind

theorem restore (r : Rat) :
    hit1 r miss0 = scale (1-r^2) (place1 r) ∧
    hit0 (miss1 r) = scale (1-r^2) place0 ∧
    minus miss0 (hit1 r miss0) = scale (-r) (miss1 r) ∧
    minus (miss1 r) (hit0 (miss1 r)) = scale (-r) miss0 := by
  simp only [hit0,hit1,place0,place1,scale,minus,miss0,miss1,Prod.mk.injEq]
  grind

-- Any finite branch using only tests and exchanges is either a known
-- unresolved placement or a successful return. A true attempt multiplies
-- the waiting probability by p, an uninformative one by 1.
def waitMass (p : Rat) : List Bool → Rat
  | [] => 1
  | t::ts => (if t then p else 1)*waitMass p ts

theorem waiting_nonnegative (p : Rat) (hp : 0 ≤ p) (ts : List Bool) :
    0 ≤ waitMass p ts := by
  induction ts with
  | nil => simp only [waitMass]; grind
  | cons t ts ih =>
    rw [waitMass]
    apply Rat.mul_nonneg _ ih
    split <;> grind

theorem comparisons (p : Rat) (hp : 0 ≤ p) (hb : p ≤ 1) (ts : List Bool) :
    p^ts.length ≤ waitMass p ts := by
  induction ts with
  | nil => simp [waitMass]
  | cons t ts ih =>
    rw [waitMass,List.length_cons,Rat.pow_succ]
    have h := Rat.mul_le_mul_of_nonneg_left ih hp
    have h' := Rat.mul_le_mul_of_nonneg_right hb (waiting_nonnegative p hp ts)
    split <;> grind

theorem best_schedule (p : Rat) (n : Nat) : waitMass p (List.replicate n true) = p^n := by
  induction n with
  | zero => simp [waitMass]
  | succ n ih => rw [List.replicate_succ,waitMass,ih,Rat.pow_succ]; grind

-- Component calculation in the Z and X query bases. r = 1/q.
def branch (r p z w : Rat) := (1-p)/2 + r*(z-w)/2
theorem binary_complete (r p z w : Rat) :
    branch r p z w + branch r p w z = 1-p := by unfold branch; grind

theorem compression (r d m : Rat) :
    (d-r*m)/2 + r*(m-r*d)/2 = (1-r^2)*d/2 := by grind

-- The two by two determinant of J on the active A,B span is zero.
theorem binary_reply (q c a b : Rat) (h : c^2=q-1) :
    (q-1)*a^2+b^2-2*c*a*b=(c*a-b)^2 := by
  rw [← h]
  grind

-- Coefficients of the averaged identity and the averaged Bell projector.
theorem average_identity (q r u : Rat) (hr : q*r=1) (hu : (q+1)*u=1) :
    1+(q-2)*r + 2*r*u = 2*q*u ∧ -2+2*u = -(2*q*u) := by
  have h := congrArg (fun z => z*r) hu
  have v := congrArg (fun z => z*u) hr
  grind


-- Unit vectors x,y,z represent the input purification and the two
-- normalized success projections in the copying argument. The finite
-- sum is over real components, allowing separate real and imaginary rows.
def remainder (x y : V → Rat) (a : Rat) (i : V) := y i-a*x i

theorem residual_norm (xs : List V) (x y : V → Rat) (a : Rat)
    (hx : sq xs x = 1) (hy : sq xs y = 1) (ha : dot xs x y = a) :
    sq xs (remainder x y a) = 1-a^2 := by
  have h : ∀ i, (remainder x y a i)^2 =
      (y i)^2 + a^2*(x i)^2 - (2*a)*(x i*y i) := by
    intro i
    unfold remainder
    grind
  unfold sq at hx hy ⊢
  unfold dot at ha
  simp only [h,total_sub,total_add,total_mul,hx,hy,ha]
  grind

theorem residual_inner (xs : List V) (x y z : V → Rat) (a b : Rat)
    (hx : sq xs x = 1) (ha : dot xs x y = a) (hb : dot xs x z = b) :
    dot xs (remainder x y a) (remainder x z b) = dot xs y z - a*b := by
  have h : ∀ i, remainder x y a i * remainder x z b i =
     y i*z i + (a*b)*(x i)^2 - a*(x i*z i) - b*(x i*y i) := by
    intro i
    unfold remainder
    grind
  unfold sq at hx
  unfold dot at ha hb ⊢
  simp only [h,total_sub,total_add,total_mul,hx,ha,hb]
  grind

theorem two_readers (xs : List V) (x y z : V → Rat)
    (a b u v c : Rat) (hx : sq xs x = 1) (hy : sq xs y = 1) (hz : sq xs z = 1)
    (ha : dot xs x y = a) (hb : dot xs x z = b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h1 : a^2+u^2=1) (h2 : b^2+v^2=1)
    (cap : dot xs y z ≤ c) : a*b-u*v ≤ c := by
  have h : (dot xs (remainder x y a) (remainder x z b))^2 ≤
     sq xs (remainder x y a) * sq xs (remainder x z b) := cauchy xs _ _
  rw [residual_norm xs x y a hx hy ha,residual_norm xs x z b hx hz hb,
      residual_inner xs x y z a b hx ha hb,
      show 1-a^2=u^2 by grind,show 1-b^2=v^2 by grind] at h
  have k := bound_of_square (dot xs y z-a*b) (u*v) (Rat.mul_nonneg hu hv) (by grind)
  grind

-- The partial trace normalization g, h encodes square roots of g, 1−g
-- from section 18. c and d represent 1/q and sqrt(1−1/q²).
theorem cut_saturation (g h c d : Rat) (hg : g^2+h^2=1) (hc : c^2+d^2=1) :
   (c*g+d*h)^2 + (d*g-c*h)^2 = 1 ∧
    g*(c*g+d*h) - h*(d*g-c*h) = c := by
  constructor
  · rw [show (c*g+d*h)^2 + (d*g-c*h)^2 = (c^2+d^2)*(g^2+h^2) by grind,hc,hg]
    grind
  · rw [show g*(c*g+d*h) - h*(d*g-c*h) = c*(g^2+h^2) by grind,hg]
    grind

theorem prefix_error (x y t s : Rat) (h : x^2-y^2=t) :
    s*(x-y)^2*(x+y)^2 = s*t^2 := by rw [← h]; grind

-- Evolution of the traceless component on the frontier and the
-- dispatch policy of section 15. The parameter b equals 1/(q²−1).
def chain (t : Rat) : List Rat → Rat
  | [] => t
  | a::xs => chain (a*t) xs

theorem chain_product (t : Rat) (xs : List Rat) :
    chain t xs = xs.prod*t := by
  induction xs generalizing t with
  | nil => simp [chain]
  | cons a xs ih => rw [chain,ih,List.prod_cons]; grind

theorem chain_nonzero (xs : List Rat) (t : Rat) (ht : t ≠ 0)
    (h : ∀ i ∈ xs, i ≠ 0) : chain t xs ≠ 0 := by
  induction xs generalizing t with
  | nil => exact ht
  | cons a xs ih =>
    apply ih
    · exact fun e => (Rat.mul_eq_zero.mp e).elim (h a (by simp)) ht
    · exact fun i hi => h i (by simp [hi])

theorem frontier (a : Rat) (n : Nat) : chain 1 (List.replicate n a)=a^n := by
  rw [chain_product,Rat.mul_one]
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.prod_cons,ih,Rat.pow_succ]; grind

theorem dispatch (p b : Rat) (t : Nat) :
    (1-p^t)+p^t*(1-b)=1-p^t*b := by grind


-- Dimension count behind the guard theorem of section 02A.
-- xs and ys enumerate the columns and physical basis respectively.
-- Each column is a real normalized guard column. No matrix package used.
theorem diag_sum [DecidableEq I] (xs : List I) (a : I) (u : I → Rat)
    (ha : a ∈ xs) (h : xs.Nodup) :
    total xs (fun i => if i=a then u i else 0) = u a := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨nx,hx⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp ha with r|r
    · subst a
      rw [total,ite_eq_left rfl]
      have z : ∀ ys : List I, x ∉ ys →
          total ys (fun i => if i=x then u i else 0) = 0 := by
        intro ys
        induction ys with
        | nil => intro _; rfl
        | cons y ys hy =>
          intro hne
          have g : y ≠ x := by intro e; exact hne (by simp [e])
          have kg := hy (fun h0 => hne (by simp [h0]))
          rw [total,ite_eq_right g,kg]
          grind
      rw [z xs nx]
      grind
    · have g : x ≠ a := by intro e; exact nx (by rw [e]; exact r)
      rw [total,ite_eq_right g,ih r hx]
      grind

theorem eq_on (xs : List V) (f g : V → Rat)
    (h : ∀ i ∈ xs, f i = g i) : total xs f = total xs g := by
  have p := total_mono xs f g (fun i hi => by rw [h i hi]; exact Rat.le_refl)
  have q := total_mono xs g f (fun i hi => by rw [h i hi]; exact Rat.le_refl)
  grind

theorem sq_ge (xs : List V) (f : V → Rat) (k : V) (h : k ∈ xs) :
    (f k)^2 ≤ sq xs f := by
  have z : ∀ ys : List V, 0 ≤ sq ys f := by
    intro ys
    have u := total_mono ys (fun _ => 0) (fun i => (f i)^2) (fun i _ => square_nonneg (f i))
    rw [total_constant] at u
    unfold sq
    grind
  unfold sq at *
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [total]
    rcases List.mem_cons.mp h with e|e
    · rw [e]
      have := z xs
      grind
    · have := ih e
      have := square_nonneg (f x)
      grind

def rowProj (xs : List I) (f : I → V → Rat) (k r : V) :=
  total xs (fun i => f i k * f i r)

theorem project_at [DecidableEq I] (xs : List I) (ys : List V)
    (f : I → V → Rat) (a : I) (k : V) (ha : a ∈ xs) (hn : xs.Nodup)
    (h : ∀ i j, dot ys (f i) (f j) = if i=j then 1 else 0) :
    dot ys (rowProj xs f k) (f a) = f a k := by
  have e : ∀ r, rowProj xs f k r * f a r =
       total xs (fun i => f i k * (f i r * f a r)) := by
    intro r
    unfold rowProj
    rw [Rat.mul_comm,← total_mul]
    apply eq_on
    intro i _
    grind
  unfold dot
  simp only [e]
  rw [exchange ys xs]
  simp only [total_mul]
  change total xs (fun i => f i k * dot ys (f i) (f a)) = f a k
  rw [← diag_sum xs a (fun i => f i k) ha hn]
  apply eq_on
  intro i _
  rw [h]
  split <;> grind

theorem row_weight [DecidableEq I] (xs : List I) (ys : List V)
    (f : I → V → Rat) (k : V) (hk : k ∈ ys) (hn : xs.Nodup)
    (h : ∀ i j, dot ys (f i) (f j) = if i=j then 1 else 0) :
    total xs (fun i => (f i k)^2) ≤ 1 := by
  have e : ∀ r, (rowProj xs f k r)^2 =
       total xs (fun i => f i k * (rowProj xs f k r * f i r)) := by
    intro r
    rw [show (rowProj xs f k r)^2 = rowProj xs f k r * rowProj xs f k r by grind]
    change rowProj xs f k r * total xs (fun i => f i k * f i r) = _
    rw [← total_mul]
    apply eq_on
    intro i _
    grind
  have e1 : sq ys (rowProj xs f k) = total xs (fun i => (f i k)^2) := by
    unfold sq
    simp only [e]
    rw [exchange ys xs]
    apply eq_on
    intro i hi
    rw [total_mul]
    change f i k * dot ys (rowProj xs f k) (f i) = _
    rw [project_at xs ys f i k hi hn h]
    grind
  have e2 : rowProj xs f k k = total xs (fun i => (f i k)^2) := by
    unfold rowProj
    apply eq_on
    intro i _
    grind
  have z := sq_ge ys (rowProj xs f k) k hk
  rw [e1,e2] at z
  generalize total xs (fun i => (f i k)^2) = w at *
  apply Classical.byContradiction
  intro hh
  have := Rat.mul_pos (show 0 < w by grind) (show 0 < w-1 by grind)
  grind

theorem guard_count [DecidableEq I] (xs : List I) (ys : List V)
    (f : I → V → Rat) (hn : xs.Nodup)
    (h : ∀ i j, dot ys (f i) (f j) = if i=j then 1 else 0) :
    (xs.length : Rat) ≤ (ys.length : Rat) := by
  have w := total_mono ys (fun k => total xs (fun i => (f i k)^2))
    (fun _ => 1) (fun k hk => row_weight xs ys f k hk hn h)
  rw [exchange ys xs,total_constant] at w
  have x : ∀ i, total ys (fun k => (f i k)^2) = 1 := by
    intro i
    have y := h i i
    rw [ite_eq_left rfl] at y
    rw [← y]
    unfold dot
    apply eq_on
    intro k _
    grind
  simp only [x,total_constant,Rat.mul_one] at w
  exact w


#print axioms total_constant
#print axioms total_add
#print axioms total_sub
#print axioms total_mul
#print axioms total_mono
#print axioms square_nonneg
#print axioms cross_square
#print axioms cauchy
#print axioms exchange
#print axioms bound_of_square
#print axioms square_of_bound
#print axioms projected_bound
#print axioms alarm_bound
#print axioms unambiguous_loss
#print axioms gap_abs
#print axioms gap_sq
#print axioms sum_sq
#print axioms contrast
#print axioms score_eq
#print axioms detector_curve
#print axioms binary_saturates
#print axioms placements
#print axioms projectors
#print axioms first_alarm
#print axioms contraction
#print axioms restore
#print axioms waiting_nonnegative
#print axioms comparisons
#print axioms best_schedule
#print axioms binary_complete
#print axioms compression
#print axioms binary_reply
#print axioms average_identity
#print axioms residual_norm
#print axioms residual_inner
#print axioms two_readers
#print axioms cut_saturation
#print axioms prefix_error
#print axioms chain_product
#print axioms chain_nonzero
#print axioms frontier
#print axioms dispatch
#print axioms diag_sum
#print axioms eq_on
#print axioms sq_ge
#print axioms project_at
#print axioms row_weight
#print axioms guard_count
end Distinctions.C25
