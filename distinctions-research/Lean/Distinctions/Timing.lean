module

public import Distinctions.Memory

@[expose] public section

/-!
# When deadlines defeat cycle packing

§1.1, with k independent copies. The encoder keeps the two reference
words. Decoder arguments follow the actual release schedule. The converse
allows arbitrary transcripts and unbounded storage. Fractional packing is
encoded by nonnegative multiplicities at a common denominator.
-/

namespace Distinctions.Timing
open Distinctions.Networks

structure Jobs (k : Nat) where
  a : W k
  u : W k
  b : W k
  c : W k
  a' : W k
  c' : W k
  b' : W k
  u' : W k

/-- Tick zero has two words. Each of ticks 1 through 4 has one. -/
structure Transcript (k : Nat) where
  u : W k
  c : W k
  a' : W k
  c' : W k
  b' : W k
  u' : W k

variable {k : Nat}

def send (x : Jobs k) : Transcript k :=
  ⟨mix x.a x.u, mix (mix x.a x.b) x.c,
   mix (mix x.a x.b) x.a', mix x.b x.c', mix x.a x.b', mix (mix x.a x.b) x.u'⟩

/-- The first four are due on release. The other four are due on tick 4.
The arguments on the right are the permitted public prefix and private data. -/
theorem all_answers (x : Jobs k) :
    let t := send x
    mix x.a t.u = x.u ∧
    mix (mix x.c t.c) t.a' = x.a' ∧
    mix x.b t.c' = x.c' ∧
    mix (mix x.u t.u) t.b' = x.b' ∧
    mix (mix x.c t.c) (mix x.c' t.c') = x.a ∧
    mix (mix x.a' t.a') t.u' = x.u' ∧
    mix (mix x.u t.u) (mix x.u' t.u') = x.b ∧
    mix (mix (mix x.b' t.b') x.b) t.c = x.c := by
  have r (a b : W k) : mix a (mix b a) = b := by rw [mix_swap b a, mix_self_left]
  have l (a b : W k) : mix (mix a b) b = a := by rw [mix_swap (mix a b), r]
  simp only [send, r, l, mix_self_left, and_self]

def Jobs.wire (x : Jobs k) : W (k+k+k+k+k+k+k+k) :=
  cat (cat (cat (cat (cat (cat (cat x.a x.u) x.b) x.c) x.a') x.c') x.b') x.u'

def readWire8 (w : W (k+k+k+k+k+k+k+k)) : Jobs k :=
  let w₁ := low (m:= k+k+k+k+k+k+k) (n:=k) w
  let w₂ := low w₁
  let w₃ := low w₂
  let w₄ := low w₃
  let w₅ := low w₄
  let w₆ := low w₅
  ⟨low w₆, high w₆, high w₅, high w₄, high w₃, high w₂, high w₁, high w⟩

theorem read_all (w : W (k+k+k+k+k+k+k+k)) : (readWire8 w).wire = w := by
  simp only [readWire8, Jobs.wire, recat]

/-- Necessary for exact decoding on the schedule. Each reader can always
simulate its own decisions from the transcript and both observations. -/
def FullRecovery {n} (f : Jobs k → W n) : Prop :=
  ∀ x y, f x = f y →
    (x.a = y.a → x.a' = y.a' → x.u = y.u ∧ x.u' = y.u') ∧
    (x.u = y.u → x.u' = y.u' → x.b = y.b ∧ x.b' = y.b') ∧
    (x.b = y.b → x.b' = y.b' → x.c = y.c ∧ x.c' = y.c') ∧
    (x.c = y.c → x.c' = y.c' → x.a = y.a ∧ x.a' = y.a')

theorem no_shorter_transcript {n} {f : Jobs k → W n} (H : FullRecovery f) : 6*k ≤ n := by
  let cert (x : Jobs k) := cat (cat (f x) x.a) x.a'
  have inj : Function.Injective cert := by
    intro x y e
    obtain ⟨e,a'⟩ := cat_inj e
    obtain ⟨e,a⟩ := cat_inj e
    obtain ⟨ru,rb,rc,_⟩ := H x y e
    obtain ⟨u,u'⟩ := ru a a'
    obtain ⟨b,b'⟩ := rb u u'
    obtain ⟨c,c'⟩ := rc b b'
    cases x; cases y; simp_all
  have bound : 2^(k+k+k+k+k+k+k+k) ≤ 2^(n+k+k) := by
    apply fin_size (fun i : W (k+k+k+k+k+k+k+k) => cert (readWire8 i))
    intro i j e
    have v := congrArg Jobs.wire (inj e)
    simpa only [read_all] using v
  apply Classical.byContradiction
  intro h
  have less := Nat.pow_lt_pow_right (a:=2) (by decide)
    (show n+k+k < k+k+k+k+k+k+k+k by omega)
  omega

/-- A tuple uses the primed job precisely at the positions marked true. -/
structure Tuple where
  a : Bool
  u : Bool
  b : Bool
  c : Bool

/-- The four release-versus-deadline inequalities. -/
def feasible (t : Tuple) : Bool :=
  decide ((if t.c then 2 else 0) ≤ (if t.a then 1 else 4) ∧
          (if t.a then 1 else 0) ≤ (if t.u then 4 else 0) ∧
          (if t.u then 4 else 0) ≤ (if t.b then 3 else 4) ∧
          (if t.b then 3 else 0) ≤ (if t.c then 2 else 4))

def load (ts : List Tuple) (field : Tuple → Bool) (side : Bool) :=
  (ts.filter (fun t => field t == side)).length

def valid (ts : List Tuple) (m : Nat) : Prop :=
  (∀ t ∈ ts, feasible t = true) ∧
    ∀ f ∈ [Tuple.a, Tuple.u, Tuple.b, Tuple.c], ∀ s, load ts f s ≤ m

theorem price_per_tuple (ts : List Tuple) (h : ∀ t ∈ ts, feasible t = true) :
    2*ts.length ≤ load ts Tuple.a false + load ts Tuple.b false + load ts Tuple.c false := by
  induction ts with
  | nil => simp [load]
  | cons t ts ih =>
    have bound := ih (fun v hv => h v (List.mem_cons_of_mem t hv))
    have ok := h t (by simp)
    cases t with
    | mk a u b c =>
      cases a <;> cases u <;> cases b <;> cases c <;>
        simp [feasible] at ok <;>
        simp [load] at bound ⊢ <;> omega

theorem packing_bound {ts : List Tuple} {m : Nat} (h : valid ts m) : 2 * ts.length ≤ 3 * m := by
  have lo := price_per_tuple ts h.1
  have ha := h.2 Tuple.a (by simp) false
  have hb := h.2 Tuple.b (by simp) false
  have hc := h.2 Tuple.c (by simp) false
  omega

def halfPacking : List Tuple :=
  [⟨true,true,false,false⟩, ⟨false,false,true,false⟩, ⟨false,true,false,true⟩]

theorem halfPacking_exact : valid halfPacking 2 ∧ halfPacking.length = 3 := by
  refine ⟨⟨?_,?_⟩,rfl⟩
  · simp [halfPacking, feasible]
  · intro f h s
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h <;> subst f <;> cases s <;> decide


end Distinctions.Timing

/-!
# Integer counting form of the two entropy certificates

Uses no imported entropy theory. Fix full-price edges, and split the remaining
charged coordinates into A, B, C. Assume A and B separately determine a
common value D. If AB and CD both determine the outcome, then N² ≤ abc,
where each of a, b, c is the number of available symbols in its block.
This is the desired factor one-half for the logarithm of the fiber size.
-/
namespace Distinctions.Counting

/-- Pigeonhole on an arbitrary injective restriction to a finite list. -/
theorem list_injection {X Y : Type} {xs : List X} {ys : List Y} (f : X → Y)
    (nd : xs.Nodup) (mem : ∀ x ∈ xs, f x ∈ ys)
    (inj : ∀ x ∈ xs, ∀ x' ∈ xs, f x = f x' → x = x') :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hy := mem x (by simp)
    obtain ⟨as, bs, rfl⟩ := List.mem_iff_append.mp hy
    have nn := List.nodup_cons.mp nd
    have rest : ∀ y ∈ xs, f y ∈ as ++ bs := by
      intro y s
      have t := mem y (by simp [s])
      simp only [List.mem_append, List.mem_cons] at t ⊢
      rcases t with t | t | t
      · exact Or.inl t
      · have := inj y (by simp [s]) x (by simp) t
        exact False.elim (nn.1 (this ▸ s))
      · exact Or.inr t
    have lo := ih nn.2 rest (fun y hy z hz => inj y (by simp [hy]) z (by simp [hz]))
    simp only [List.length_cons, List.length_append] at *
    omega

theorem cartesian {X Y : Type} (xs : List X) (ys : List Y) :
    (xs.flatMap (fun x => ys.map (fun y => (x,y)))).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem split_size {X : Type} (xs : List X) (p : X → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases h : p x <;> simp [h] <;> omega

private theorem cross_term (a b m : Nat) (h : m*m ≤ a*b) : 2*m ≤ a+b := by
  apply Nat.mul_self_le_mul_self_iff.mp
  have H : 2*(a*b) ≤ a*a+b*b := by
    cases Nat.le_total a b with
    | inl g =>
      have r := Nat.mul_le_mul_left a g
      have s := Nat.mul_le_mul_right (b-a) g
      rw [Nat.mul_sub,Nat.mul_sub] at s
      have t := Nat.mul_le_mul_left b g
      rw [Nat.mul_comm b a] at t s
      omega
    | inr g =>
      have r := Nat.mul_le_mul_left b g
      have s := Nat.mul_le_mul_right (a-b) g
      rw [Nat.mul_sub,Nat.mul_sub] at s
      have t := Nat.mul_le_mul_left a g
      rw [Nat.mul_comm b a] at r s
      omega
  rw [show (2*m)*(2*m)=4*(m*m) by grind,
      show (a+b)*(a+b)=a*a+b*b+2*(a*b) by grind]
  omega

theorem join_squares (a b c d e x y : Nat)
    (p : x*x ≤ a*b*c) (q : y*y ≤ d*e*c) : (x+y)*(x+y) ≤ (a+d)*(b+e)*c := by
  have h := Nat.mul_le_mul p q
  rw [show x*x*(y*y) = x*y*(x*y) by grind,
    show a*b*c*(d*e*c) = a*e*c*(d*b*c) by grind] at h
  have ht := cross_term _ _ _ h
  rw [show (x+y)*(x+y) = x*x+y*y+2*(x*y) by grind,
    show (a+d)*(b+e)*c = a*b*c+d*e*c+(a*e*c+d*b*c) by grind]
  omega


/-- A and B determine D, and both AB and CD determine the full outcome.
The alphabets supplied for the three factors need only cover realized values. -/
theorem square_certificate {X A B C D : Type} (a : X → A) (b : X → B)
    (c : X → C) (d : X → D)
    (ad : ∀ x y, a x = a y → d x = d y)
    (bd : ∀ x y, b x = b y → d x = d y)
    (ab : ∀ x y, a x = a y → b x = b y → x = y)
    (cd : ∀ x y, c x = c y → d x = d y → x = y)
    (xs : List X) (as : List A) (bs : List B) (cs : List C)
    (nd : xs.Nodup)
    (ma : ∀ x ∈ xs, a x ∈ as) (mb : ∀ x ∈ xs, b x ∈ bs)
    (mc : ∀ x ∈ xs, c x ∈ cs) :
    xs.length*xs.length ≤ as.length*bs.length*cs.length := by
  classical
  generalize N : xs.length = n
  induction n using Nat.strongRecOn generalizing xs as bs with
  | ind n ih =>
    cases xs with
    | nil => simp at N; simp [← N]
    | cons x rest =>
      let l := x :: rest
      let p (y : X) := decide (d y = d x)
      let u (s : A) := decide (∃ y, a y = s ∧ d y = d x)
      let v (s : B) := decide (∃ y, b y = s ∧ d y = d x)
      have ua (y : X) : u (a y) = p y := by
        apply Bool.eq_iff_iff.mpr
        simp only [u,p,decide_eq_true_eq]
        exact ⟨fun ⟨z,e,f⟩ => (ad y z e.symm).trans f, fun e => ⟨y,rfl,e⟩⟩
      have vb (y : X) : v (b y) = p y := by
        apply Bool.eq_iff_iff.mpr
        simp only [v,p,decide_eq_true_eq]
        exact ⟨fun ⟨z,e,f⟩ => (bd y z e.symm).trans f, fun e => ⟨y,rfl,e⟩⟩
      let na := as.filter u
      let nb := bs.filter v
      let good := l.filter p
      let bad := l.filter (fun y => !p y)
      have ng : good.Nodup := List.filter_sublist.nodup nd
      have g1 : good.length ≤ na.length*nb.length := by
        rw [← cartesian]
        apply list_injection (fun y => (a y,b y)) ng
        · intro y hy
          obtain ⟨t,s⟩ := List.mem_filter.mp hy
          apply List.mem_flatMap.mpr
          refine ⟨a y,List.mem_filter.mpr ⟨ma y t, (ua y).trans s⟩,?_⟩
          exact List.mem_map.mpr ⟨b y,List.mem_filter.mpr ⟨mb y t, (vb y).trans s⟩,rfl⟩
        · intro y _ z _ e
          exact ab y z (congrArg Prod.fst e) (congrArg Prod.snd e)
      have g2 : good.length ≤ cs.length := by
        apply list_injection c ng
        · exact fun y m => mc y (List.mem_filter.mp m).1
        · intro y s z t e
          have sy : d y = d x := of_decide_eq_true (List.mem_filter.mp s).2
          have sz : d z = d x := of_decide_eq_true (List.mem_filter.mp t).2
          exact cd y z e (sy.trans sz.symm)
      have fx : good.length + bad.length = n := (split_size l p).trans N
      have fp : good.length > 0 := by simp [good, l, p]
      have bnd : bad.length < n := by omega
      have b0 : bad.Nodup := List.filter_sublist.nodup nd
      have b1 : ∀ y ∈ bad, a y ∈ as.filter (fun z => !u z) := by
        intro y hy
        obtain ⟨t,s⟩ := List.mem_filter.mp hy
        exact List.mem_filter.mpr ⟨ma y t,by rw [ua y]; exact s⟩
      have b2 : ∀ y ∈ bad, b y ∈ bs.filter (fun z => !v z) := by
        intro y hy
        obtain ⟨t,s⟩ := List.mem_filter.mp hy
        exact List.mem_filter.mpr ⟨mb y t,by rw [vb y]; exact s⟩
      have b3 : ∀ y ∈ bad, c y ∈ cs := fun y t => mc y (List.mem_filter.mp t).1
      have bb := ih bad.length bnd bad _ _ b0 b1 b2 b3 rfl
      have total := join_squares _ _ _ _ _ _ _ (Nat.mul_le_mul g1 g2) bb
      unfold na nb at total
      rw [fx, split_size as u, split_size bs v] at total
      exact total


/-- Heterogeneous capacities via one covering list per arc. Edge ij is
encoded as the natural number 10*i+j. No independence is assumed. -/
def project {X Y : Type} (f : Nat → X → Y) (arcs : List Nat) (x : X) : List Y :=
  arcs.map (fun e => f e x)

def boxes {Y : Type} (L : Nat → List Y) : List Nat → List (List Y)
  | [] => [[]]
  | e :: es => (L e).flatMap (fun y => (boxes L es).map (List.cons y))

def volume {Y : Type} (L : Nat → List Y) : List Nat → Nat
  | [] => 1
  | e :: es => (L e).length * volume L es

theorem box_size {Y : Type} (L : Nat → List Y) (es : List Nat) :
    (boxes L es).length = volume L es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [boxes,volume]
    generalize L e = l
    induction l with
    | nil => simp
    | cons y ys t => simp [t,ih,Nat.succ_mul,Nat.add_comm]

theorem in_boxes {X Y : Type} {f : Nat → X → Y} {L : Nat → List Y} {x : X}
    (mem : ∀ e, f e x ∈ L e) (es : List Nat) :
    project f es x ∈ boxes L es := by
  induction es with
  | nil => simp [project,boxes]
  | cons e es ih =>
    rw [boxes]
    exact List.mem_flatMap.mpr ⟨_,mem e,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

def determines {X Y : Type} (f : Nat → X → Y) (u v : List Nat) :=
  ∀ x y, project f u x = project f u y → project f v x = project f v y

def identifies {X Y : Type} (f : Nat → X → Y) (u v : List Nat) :=
  ∀ x y, project f u x = project f u y → project f v x = project f v y → x = y

theorem projection_bound {X Y : Type} (f : Nat → X → Y) (a b c d : List Nat)
    (ad : determines f a d) (bd : determines f b d)
    (ab : identifies f a b) (cd : identifies f c d)
    (L : Nat → List Y) (xs : List X) (nd : xs.Nodup)
    (mem : ∀ x ∈ xs, ∀ e, f e x ∈ L e) :
    xs.length * xs.length ≤ volume L a * volume L b * volume L c := by
  rw [← box_size, ← box_size, ← box_size]
  exact square_certificate _ _ _ _ ad bd ab cd xs _ _ _ nd
    (fun x hx => in_boxes (mem x hx) a)
    (fun x hx => in_boxes (mem x hx) b)
    (fun x hx => in_boxes (mem x hx) c)


/-- The outcomes are separated by the 30 arc values, and the outgoing
arcs of each vertex are determined by its incoming arcs. -/
structure Net6 {X Y : Type} (f : Nat → X → Y) : Prop where
  ext : Function.Injective (project f [1,2,3,4,5,10,12,13,14,15,20,21,23,24,25,30,31,32,34,35,40,41,42,43,45,50,51,52,53,54])
  step0 : determines f [10,20,30,40,50] [1,2,3,4,5]
  step1 : determines f [1,21,31,41,51] [10,12,13,14,15]
  step2 : determines f [2,12,32,42,52] [20,21,23,24,25]
  step3 : determines f [3,13,23,43,53] [30,31,32,34,35]
  step4 : determines f [4,14,24,34,54] [40,41,42,43,45]
  step5 : determines f [5,15,25,35,45] [50,51,52,53,54]

set_option maxHeartbeats 800000 in
/-- Forward score, one fixed full-price fiber. A kernel-checked counting
replacement of the submodularity step, using the actual 30 arcs. -/
theorem forward_certificate {X Y : Type} {f : Nat → X → Y} (N : Net6 f)
    (fixed : ∀ x y, project f [20,21,25,30,31,34,41,51] x = project f [20,21,25,30,31,34,41,51] y)
    (L : Nat → List Y) (xs : List X) (nd : xs.Nodup)
    (mem : ∀ x ∈ xs, ∀ e, f e x ∈ L e) :
    xs.length * xs.length ≤
      volume L [1,5,35,45] * volume L [10,32,40,42,50,53,54] * volume L [4,23,24] := by
  refine projection_bound f [1,5,35,45] [10,32,40,42,50,53,54] [4,23,24] [1,5,10,50,53,54]
      ?_ ?_ ?_ ?_ L xs nd mem
  · intro x y h0
    have hf := fixed x y
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at hf h0
    obtain ⟨e20,e21,e25,e30,e31,e34,e41,e51⟩ := hf
    obtain ⟨e1,e5,e35,e45⟩ := h0
    have step1 := N.step1 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e1,e21,e31,e41,e51⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step1
    obtain ⟨e10,e12,e13,e14,e15⟩ := step1
    have step5 := N.step5 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e5,e15,e25,e35,e45⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step5
    obtain ⟨e50,_,e52,e53,e54⟩ := step5
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]
    exact ⟨e1,e5,e10,e50,e53,e54⟩
  · intro x y h0
    have hf := fixed x y
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at hf h0
    obtain ⟨e20,e21,e25,e30,e31,e34,e41,e51⟩ := hf
    obtain ⟨e10,e32,e40,e42,e50,e53,e54⟩ := h0
    have step0 := N.step0 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e10,e20,e30,e40,e50⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step0
    obtain ⟨e1,e2,e3,e4,e5⟩ := step0
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]
    exact ⟨e1,e5,e10,e50,e53,e54⟩
  · intro x y h0 h1
    have hf := fixed x y
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at hf h0 h1
    obtain ⟨e20,e21,e25,e30,e31,e34,e41,e51⟩ := hf
    obtain ⟨e1,e5,e35,e45⟩ := h0
    obtain ⟨e10,e32,e40,e42,e50,e53,e54⟩ := h1
    have step0 := N.step0 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e10,e20,e30,e40,e50⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step0
    obtain ⟨_,e2,e3,e4,_⟩ := step0
    have step1 := N.step1 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e1,e21,e31,e41,e51⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step1
    obtain ⟨_,e12,e13,e14,e15⟩ := step1
    have step5 := N.step5 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e5,e15,e25,e35,e45⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step5
    obtain ⟨_,_,e52,_,_⟩ := step5
    have step2 := N.step2 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e2,e12,e32,e42,e52⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step2
    obtain ⟨_,_,e23,e24,_⟩ := step2
    have step4 := N.step4 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e4,e14,e24,e34,e54⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step4
    obtain ⟨_,_,_,e43,_⟩ := step4
    apply N.ext
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]
    exact ⟨e1,e2,e3,e4,e5,e10,e12,e13,e14,e15,e20,e21,e23,e24,e25,e30,e31,e32,e34,e35,e40,e41,e42,e43,e45,e50,e51,e52,e53,e54⟩
  · intro x y h0 h1
    have hf := fixed x y
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at hf h0 h1
    obtain ⟨e20,e21,e25,e30,e31,e34,e41,e51⟩ := hf
    obtain ⟨e4,e23,e24⟩ := h0
    obtain ⟨e1,e5,e10,e50,e53,e54⟩ := h1
    have step1 := N.step1 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e1,e21,e31,e41,e51⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step1
    obtain ⟨_,e12,e13,e14,e15⟩ := step1
    have step4 := N.step4 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e4,e14,e24,e34,e54⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step4
    obtain ⟨e40,_,e42,e43,e45⟩ := step4
    have step0 := N.step0 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e10,e20,e30,e40,e50⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step0
    obtain ⟨_,e2,e3,_,_⟩ := step0
    have step3 := N.step3 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e3,e13,e23,e43,e53⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step3
    obtain ⟨_,_,e32,_,e35⟩ := step3
    have step5 := N.step5 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e5,e15,e25,e35,e45⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step5
    obtain ⟨_,_,e52,_,_⟩ := step5
    apply N.ext
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]
    exact ⟨e1,e2,e3,e4,e5,e10,e12,e13,e14,e15,e20,e21,e23,e24,e25,e30,e31,e32,e34,e35,e40,e41,e42,e43,e45,e50,e51,e52,e53,e54⟩

set_option maxHeartbeats 800000 in
/-- Reverse score, one fixed full-price fiber. A kernel-checked counting
replacement of the submodularity step, using the actual 30 arcs. -/
theorem reverse_certificate {X Y : Type} {f : Nat → X → Y} (N : Net6 f)
    (fixed : ∀ x y, project f [2,3,12,13,14,15,43,52] x = project f [2,3,12,13,14,15,43,52] y)
    (L : Nat → List Y) (xs : List X) (nd : xs.Nodup)
    (mem : ∀ x ∈ xs, ∀ e, f e x ∈ L e) :
    xs.length * xs.length ≤
      volume L [5,32,35,42,45] * volume L [1,4,23,24,50,53,54] * volume L [10,40] := by
  refine projection_bound f [5,32,35,42,45] [1,4,23,24,50,53,54] [10,40] [23,24,32,35,42,45,50,53,54]
      ?_ ?_ ?_ ?_ L xs nd mem
  · intro x y h0
    have hf := fixed x y
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at hf h0
    obtain ⟨e2,e3,e12,e13,e14,e15,e43,e52⟩ := hf
    obtain ⟨e5,e32,e35,e42,e45⟩ := h0
    have step2 := N.step2 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e2,e12,e32,e42,e52⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step2
    obtain ⟨e20,e21,e23,e24,e25⟩ := step2
    have step5 := N.step5 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e5,e15,e25,e35,e45⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step5
    obtain ⟨e50,e51,_,e53,e54⟩ := step5
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]
    exact ⟨e23,e24,e32,e35,e42,e45,e50,e53,e54⟩
  · intro x y h0
    have hf := fixed x y
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at hf h0
    obtain ⟨e2,e3,e12,e13,e14,e15,e43,e52⟩ := hf
    obtain ⟨e1,e4,e23,e24,e50,e53,e54⟩ := h0
    have step3 := N.step3 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e3,e13,e23,e43,e53⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step3
    obtain ⟨e30,e31,e32,e34,e35⟩ := step3
    have step4 := N.step4 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e4,e14,e24,e34,e54⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step4
    obtain ⟨e40,e41,e42,_,e45⟩ := step4
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]
    exact ⟨e23,e24,e32,e35,e42,e45,e50,e53,e54⟩
  · intro x y h0 h1
    have hf := fixed x y
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at hf h0 h1
    obtain ⟨e2,e3,e12,e13,e14,e15,e43,e52⟩ := hf
    obtain ⟨e5,e32,e35,e42,e45⟩ := h0
    obtain ⟨e1,e4,e23,e24,e50,e53,e54⟩ := h1
    have step2 := N.step2 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e2,e12,e32,e42,e52⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step2
    obtain ⟨e20,e21,_,_,e25⟩ := step2
    have step3 := N.step3 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e3,e13,e23,e43,e53⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step3
    obtain ⟨e30,e31,_,e34,_⟩ := step3
    have step4 := N.step4 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e4,e14,e24,e34,e54⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step4
    obtain ⟨e40,e41,_,_,_⟩ := step4
    have step5 := N.step5 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e5,e15,e25,e35,e45⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step5
    obtain ⟨_,e51,_,_,_⟩ := step5
    have step1 := N.step1 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e1,e21,e31,e41,e51⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step1
    obtain ⟨e10,_,_,_,_⟩ := step1
    apply N.ext
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]
    exact ⟨e1,e2,e3,e4,e5,e10,e12,e13,e14,e15,e20,e21,e23,e24,e25,e30,e31,e32,e34,e35,e40,e41,e42,e43,e45,e50,e51,e52,e53,e54⟩
  · intro x y h0 h1
    have hf := fixed x y
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at hf h0 h1
    obtain ⟨e2,e3,e12,e13,e14,e15,e43,e52⟩ := hf
    obtain ⟨e10,e40⟩ := h0
    obtain ⟨e23,e24,e32,e35,e42,e45,e50,e53,e54⟩ := h1
    have step2 := N.step2 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e2,e12,e32,e42,e52⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step2
    obtain ⟨e20,e21,_,_,e25⟩ := step2
    have step3 := N.step3 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e3,e13,e23,e43,e53⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step3
    obtain ⟨e30,e31,_,e34,_⟩ := step3
    have step0 := N.step0 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e10,e20,e30,e40,e50⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step0
    obtain ⟨e1,_,_,e4,e5⟩ := step0
    have step4 := N.step4 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e4,e14,e24,e34,e54⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step4
    obtain ⟨_,e41,_,_,_⟩ := step4
    have step5 := N.step5 x y (by simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]; exact ⟨e5,e15,e25,e35,e45⟩)
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true] at step5
    obtain ⟨_,e51,_,_,_⟩ := step5
    apply N.ext
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]
    exact ⟨e1,e2,e3,e4,e5,e10,e12,e13,e14,e15,e20,e21,e23,e24,e25,e30,e31,e32,e34,e35,e40,e41,e42,e43,e45,e50,e51,e52,e53,e54⟩

end Distinctions.Counting

namespace Distinctions.Immediate
open Distinctions.Counting

/-!
# When does remembering a bit help?, §§1–1.2

The nodes in a branching process are sets of successful full executions.
The witness for a local choice can depend on the entire preceding path.
When answers are immediate, the next private input lies in a set admitting
fixed local decoders, hence one can use the largest such size at that level.
-/

/-- Count a union by a bounded list of labels. No uniqueness assumption
on the labels or their availability in different branches. -/
theorem count_labels {X Y : Type} (f : X → Y) (xs : List X) (labels : List Y)
    (n : Nat) (mem : ∀ x ∈ xs, f x ∈ labels)
    (bound : ∀ y (ys : List X), ys.Sublist xs → (∀ x ∈ ys, f x = y) → ys.length ≤ n) :
    xs.length ≤ labels.length * n := by
  classical
  induction labels generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons x rest => have := mem x (by simp); simp at this
  | cons y labels ih =>
    let p (x : X) := decide (f x = y)
    have a := bound y (xs.filter p) List.filter_sublist
      (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    have m : ∀ x ∈ xs.filter (fun x => !p x), f x ∈ labels := by
      intro x hx
      obtain ⟨h,g⟩ := List.mem_filter.mp hx
      have t := mem x h
      simp [p] at g
      simp [g] at t
      exact t
    have b := ih _ m (fun z ys sub => bound z ys (sub.trans List.filter_sublist))
    have t := split_size xs p
    rw [List.length_cons, Nat.succ_mul]
    omega

def product : List Nat → Nat
  | [] => 1
  | c :: cs => c * product cs

/-- An immediate fixed-message tree. Leaves are successful inputs. In a node,
the local symbol takes at most c values, and every fiber is a smaller tree.
The symbol can depend on the node. -/
inductive Tree (X Y : Type) : List Nat → List X → Prop where
  | done (xs : List X) (single : xs.length ≤ 1) : Tree X Y [] xs
  | step (xs : List X) (c : Nat) (cs : List Nat) (f : X → Y) (labels : List Y)
      (size : labels.length ≤ c)
      (mem : ∀ x ∈ xs, f x ∈ labels)
      (rest : ∀ y (ys : List X), ys.Sublist xs → (∀ x ∈ ys, f x = y) →
        Tree X Y cs ys) : Tree X Y (c :: cs) xs

/-- Arbitrarily state-dependent continuation sets obey the same product bound. -/
theorem tree_bound {X Y : Type} {cs : List Nat} {xs : List X}
    (H : Tree X Y cs xs) : xs.length ≤ product cs := by
  induction H with
  | done _ h => exact h
  | step xs c cs f labels size mem _ ih =>
    exact Nat.le_trans (count_labels f xs labels (product cs) mem ih)
      (Nat.mul_le_mul_right _ size)

/-- A transcript augmented by feedback values multiplies the bound by at most
the size of the record alphabet. In particular, use 2^(B+q) for B public
bits and q bits of specified backward communication. -/
theorem public_and_backward {X Y Z : Type} (log : X → Z) (xs : List X)
    (cs : List Nat) (labels : List Z) (bits : Nat) (size : labels.length ≤ 2^bits)
    (mem : ∀ x ∈ xs, log x ∈ labels)
    (branches : ∀ z (ys : List X), ys.Sublist xs → (∀ x ∈ ys, log x = z) →
      Tree X Y cs ys) :
    xs.length ≤ 2^bits * product cs := by
  have h := count_labels log xs labels (product cs) mem
    (fun z ys sub e => tree_bound (branches z ys sub e))
  exact Nat.le_trans h (Nat.mul_le_mul_right _ size)

end Distinctions.Immediate


namespace Distinctions.Counting

/-! The two named graphs in *Six readers*, §§1–2. Arc 01 has code 1. -/

def Hedges : List Nat := [1,2,3,14,15,24,35,40,43,50,52]

/-- A two-symbol code on H. The five coordinates circulate on 014, 015,
024, 035 and 2435. A fixed filler z occupies unused slots. -/
def fiveFlow {V : Type} (z : V) (e : Nat) (x : V × V × V × V × V) : V × V :=
  let (a,b,c,d,r) := x
  match e with
  | 1 => (a,b)
  | 2 => (c,z)
  | 3 => (d,z)
  | 14 => (a,z)
  | 15 => (b,z)
  | 24 => (c,r)
  | 35 => (d,r)
  | 40 => (a,c)
  | 43 => (r,z)
  | 50 => (b,d)
  | 52 => (r,z)
  | _ => (z,z)

/-- Every choice of the five free values is identifiable and satisfies
all six local constraints, for any alphabet with a designated filler. -/
theorem fiveFlow_net {V : Type} (z : V) : Net6 (fiveFlow z) := by
  constructor
  all_goals
    intro x y h
    rcases x with ⟨a,b,c,d,r⟩
    rcases y with ⟨a',b',c',d',r'⟩
    simp [project,fiveFlow] at h ⊢
    grind

open Distinctions.Networks

/-- The single-symbol parity construction on B. -/
def parityFlow {k : Nat} (e : Nat) (x : W k × W k) : W k :=
  match e with
  | 13 | 32 | 35 => x.1
  | 24 | 41 | 45 => x.2
  | 50 | 1 | 2 => mix x.1 x.2
  | _ => blank k

theorem parityFlow_net (k : Nat) : Net6 (parityFlow (k := k)) := by
  constructor
  all_goals
    intro x y h
    rcases x with ⟨a,b⟩
    rcases y with ⟨c,d⟩
    simp [project,parityFlow] at h ⊢
    first | exact recoverLeft h.1 h.2 | exact recoverRight h.1 h.2 | grind

def edgeCapacity (k e : Nat) : Nat := if e ∈ Hedges then k else 0

theorem vol_H {Y : Type} (k : Nat) (L : Nat → List Y)
    (size : ∀ e, (L e).length ≤ 2^(edgeCapacity k e)) (es : List Nat) :
    volume L es ≤ 2^((es.map (edgeCapacity k)).sum) := by
  induction es with
  | nil => simp [volume]
  | cons e es ih =>
    rw [volume,List.map_cons,List.sum_cons,Nat.pow_add]
    exact Nat.mul_le_mul (size e) ih

/-- Nonlinear converse on H. In a single transcript, every set of distinct
successful inputs has size at most the square root of 2^(5k). -/
theorem H_bound {X Y : Type} {f : Nat → X → Y} (N : Net6 f)
    (inactive : ∀ x y e, e ∉ Hedges → f e x = f e y)
    (k : Nat) (L : Nat → List Y) (xs : List X) (nd : xs.Nodup)
    (mem : ∀ x ∈ xs, ∀ e, f e x ∈ L e)
    (size : ∀ e, (L e).length ≤ 2^(edgeCapacity k e)) :
    xs.length * xs.length ≤ 2^(5*k) := by
  have fix : ∀ x y, project f [20,21,25,30,31,34,41,51] x = project f [20,21,25,30,31,34,41,51] y := by
    intro x y
    simp only [project, List.map_cons, List.cons.injEq, List.map_nil, and_true]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply inactive <;> decide
  refine Nat.le_trans (forward_certificate N fix L xs nd mem) ?_
  refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (vol_H k L size _) (vol_H k L size _))
    (vol_H k L size _)) ?_
  rw [← Nat.pow_add,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  simp [edgeCapacity,Hedges]
  omega

/-- The single-transcript H converse implies the bit-price lower bound
for a largest fiber of a complete n-bit code. -/
theorem H_price (k n l : Nat) (large : 2^(11*k) ≤ 2^n*l) (small : l*l ≤ 2^(5*k)) :
    17*k ≤ 2*n := by
  have h := Nat.mul_le_mul large large
  rw [show 2^n*l*(2^n*l) = 2^n*2^n*(l*l) by
    rw [Nat.mul_assoc, ← Nat.mul_assoc l, Nat.mul_comm l, Nat.mul_assoc, Nat.mul_assoc]] at h
  have ht := Nat.le_trans h (Nat.mul_le_mul_left _ small)
  simp only [← Nat.pow_add] at ht
  apply Classical.byContradiction
  intro bad
  have lt := Nat.pow_lt_pow_right (a := 2) (by decide) (show n+n+5*k < 11*k+11*k by omega)
  omega

end Distinctions.Counting


namespace Distinctions.Counting

/-- Change the type of the inputs to the fiber of a transcript. -/
theorem fiber_list {X Z : Type} (log : X → Z) (z : Z) (ys : List X)
    (nd : ys.Nodup) (same : ∀ y ∈ ys, log y = z) :
    ∃ ts : List {x // log x = z}, ts.Nodup ∧ ts.map Subtype.val = ys := by
  induction ys with
  | nil => exact ⟨[],by simp⟩
  | cons y ys ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨ts,good,eq⟩ := ih nd (fun x h => same x (List.mem_cons_of_mem _ h))
    let v : {x // log x = z} := ⟨y,same y (by simp)⟩
    refine ⟨v::ts,List.nodup_cons.mpr ⟨?_,good⟩,?_⟩
    · intro h
      apply ne
      rw [← eq]
      exact List.mem_map.mpr ⟨v,h,rfl⟩
    · rw [List.map_cons,eq]

/-- A large fixed-transcript fiber of an arbitrary public code. -/
theorem large_fiber {X Z : Type} (log : X → Z) (labels : List Z) (xs : List X)
    (pos : 0 < xs.length) (nd : xs.Nodup) (mem : ∀ x, log x ∈ labels) :
    ∃ z, ∃ ts : List {x // log x = z}, ts.Nodup ∧ xs.length ≤ labels.length * ts.length := by
  have lp : 0 < labels.length := by
    have : log (xs.get ⟨0,pos⟩) ∈ labels := mem _
    cases labels <;> simp_all
  apply Classical.byContradiction
  intro bad
  have h := Distinctions.Immediate.count_labels log xs labels
    ((xs.length-1)/labels.length) (fun x _ => mem x) (by
      intro z ys sub same
      obtain ⟨ts,good,eq⟩ := fiber_list log z ys (nd.sublist sub) same
      apply Classical.byContradiction
      intro no
      have lt := Nat.lt_mul_of_div_lt (Nat.lt_of_not_ge no) lp
      rw [Nat.mul_comm] at lt
      have he : ts.length = ys.length := by rw [← eq,List.length_map]
      exact bad ⟨z,ts,good,by rw [he]; omega⟩)
  have hp := Nat.mul_div_le (xs.length-1) labels.length
  omega

/-- Global nonlinear lower bound on H. The input type contains at least
2^(11k) distinct inputs. Each listed transcript induces the six dependency
conditions. Values of absent arcs are fixed. -/
theorem H_global {X Y Z : Type} (f : Nat → X → Y) (log : X → Z)
    (N : ∀ z, Net6 (fun e (x : {x // log x = z}) => f e x.val))
    (inactive : ∀ x y e, e ∉ Hedges → f e x = f e y)
    (n k : Nat) (L : Nat → List Y) (xs : List X) (labels : List Z)
    (complete : 2^(11*k) ≤ xs.length) (nd : xs.Nodup)
    (budget : labels.length ≤ 2^n) (cover : ∀ x, log x ∈ labels)
    (mem : ∀ x e, f e x ∈ L e) (size : ∀ e, (L e).length ≤ 2^(edgeCapacity k e)) :
    17*k ≤ 2*n := by
  obtain ⟨z,ts,good,large⟩ := large_fiber log labels xs
    (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) complete) nd cover
  apply H_price k n ts.length
  · exact Nat.le_trans complete (Nat.le_trans large (Nat.mul_le_mul_right _ budget))
  · exact H_bound (N z) (fun _ _ => inactive _ _) k L ts good (fun _ _ => mem _) size

end Distinctions.Counting


namespace Distinctions.Counting

def Bedges : List Nat := [13,32,35,24,41,45,50,1,2]

/-- On graph B, two arc values identify any fixed-message input. The
acyclic order after exposing the two arcs is 3,4,5,0,1,2. -/
theorem B_identifies {X Y : Type} {f : Nat → X → Y} (N : Net6 f)
    (inactive : ∀ x y e, e ∉ Bedges → f e x = f e y) :
    Function.Injective (project f [13,24]) := by
  intro x y h
  simp only [project,List.map_cons,List.cons.injEq,List.map_nil,and_true] at h
  obtain ⟨e13,e24⟩ := h
  have s3 := N.step3 x y (by
    simp only [project,List.map_cons,List.cons.injEq,List.map_nil,and_true]
    exact ⟨inactive x y 3 (by decide), e13, inactive x y 23 (by decide), inactive x y 43 (by decide), inactive x y 53 (by decide)⟩)
  simp only [project,List.map_cons,List.cons.injEq,List.map_nil,and_true] at s3
  obtain ⟨_,_,e32,_,e35⟩ := s3
  have s4 := N.step4 x y (by
    simp only [project,List.map_cons,List.cons.injEq,List.map_nil,and_true]
    exact ⟨inactive x y 4 (by decide), inactive x y 14 (by decide), e24, inactive x y 34 (by decide), inactive x y 54 (by decide)⟩)
  simp only [project,List.map_cons,List.cons.injEq,List.map_nil,and_true] at s4
  obtain ⟨_,e41,_,_,e45⟩ := s4
  have s5 := N.step5 x y (by
    simp only [project,List.map_cons,List.cons.injEq,List.map_nil,and_true]
    exact ⟨inactive x y 5 (by decide), inactive x y 15 (by decide), inactive x y 25 (by decide), e35, e45⟩)
  simp only [project,List.map_cons,List.cons.injEq,List.map_nil,and_true] at s5
  obtain ⟨e50,_,_,_,_⟩ := s5
  have s0 := N.step0 x y (by
    simp only [project,List.map_cons,List.cons.injEq,List.map_nil,and_true]
    exact ⟨inactive x y 10 (by decide), inactive x y 20 (by decide), inactive x y 30 (by decide), inactive x y 40 (by decide), e50⟩)
  simp only [project,List.map_cons,List.cons.injEq,List.map_nil,and_true] at s0
  obtain ⟨e1,e2,_,_,_⟩ := s0
  apply N.ext
  simp only [project,List.map_cons,List.cons.injEq,List.map_nil,and_true]
  refine ⟨e1,e2,?_,?_,?_,?_,?_,e13,?_,?_,?_,?_,?_,e24,?_,?_,?_,e32,?_,e35,?_,e41,?_,?_,e45,e50,?_,?_,?_,?_⟩ <;>
    apply inactive <;> decide

/-- Arbitrary nonlinear B fibers have size at most the product of the
capacities of the two distinguished arcs. -/
theorem B_bound {X Y : Type} {f : Nat → X → Y} (N : Net6 f)
    (inactive : ∀ x y e, e ∉ Bedges → f e x = f e y)
    (L : Nat → List Y) (xs : List X) (nd : xs.Nodup)
    (mem : ∀ x ∈ xs, ∀ e, f e x ∈ L e) :
    xs.length ≤ (L 13).length * (L 24).length := by
  have h := list_injection (ys := boxes L [13,24]) (project f [13,24]) nd
    (fun x a => in_boxes (mem x a) [13,24]) (fun _ _ _ _ h => B_identifies N inactive h)
  simpa only [box_size,volume,Nat.mul_one] using h

end Distinctions.Counting


namespace Distinctions.Counting

/-- Global nonlinear B converse, 9k input bits and n public bits. -/
theorem B_global {X Y Z : Type} (f : Nat → X → Y) (log : X → Z)
    (N : ∀ z, Net6 (fun e (x : {x // log x = z}) => f e x.val))
    (inactive : ∀ x y e, e ∉ Bedges → f e x = f e y)
    (n k : Nat) (L : Nat → List Y) (xs : List X) (labels : List Z)
    (complete : 2^(9*k) ≤ xs.length) (nd : xs.Nodup)
    (budget : labels.length ≤ 2^n) (cover : ∀ x, log x ∈ labels)
    (mem : ∀ x e, f e x ∈ L e) (size : ∀ e, (L e).length ≤ 2^k) :
    7*k ≤ n := by
  obtain ⟨z,ts,good,large⟩ := large_fiber log labels xs
    (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) complete) nd cover
  have small := B_bound (N z) (fun _ _ => inactive _ _) L ts good (fun _ _ => mem _)
  have h := Nat.le_trans complete (Nat.le_trans large
    (Nat.mul_le_mul budget (Nat.le_trans small (Nat.mul_le_mul (size 13) (size 24)))))
  simp only [← Nat.pow_add] at h
  apply Classical.byContradiction
  intro bad
  have lt := Nat.pow_lt_pow_right (a := 2) (by decide) (show n+(k+k) < 9*k by omega)
  omega

/-- A fiber can be shifted independently on each edge by an injective
relabeling. The decoder at each vertex can undo the incoming shifts. -/
theorem Net6.shift {X Y Z : Type} {f : Nat → X → Y} (N : Net6 f)
    (g : Nat → Y → Z) (inj : ∀ e, Function.Injective (g e)) :
    Net6 (fun e x => g e (f e x)) := by
  have r : ∀ es x y, project (fun e x => g e (f e x)) es x =
      project (fun e x => g e (f e x)) es y ↔ project f es x = project f es y := by
    intro es x y
    induction es with
    | nil => simp [project]
    | cons e es ih =>
      simp only [project,List.map_cons,List.cons.injEq] at ih ⊢
      rw [ih]
      exact and_congr ⟨fun h => inj e h,congrArg _⟩ Iff.rfl
  have q : ∀ a b, determines f a b → determines (fun e x => g e (f e x)) a b :=
    fun _ _ h x y e => (r _ _ _).mpr (h x y ((r _ _ _).mp e))
  exact ⟨fun _ _ e => N.ext ((r _ _ _).mp e),q _ _ N.step0,q _ _ N.step1,
    q _ _ N.step2,q _ _ N.step3,q _ _ N.step4,q _ _ N.step5⟩

open Distinctions.Networks

theorem parityFlow_coset {k : Nat} (g : Nat → W k) :
    Net6 (fun e x => mix (g e) (parityFlow e x)) :=
  (parityFlow_net k).shift (fun e => mix (g e)) (fun _ _ _ h => recoverRight h rfl)

theorem fiveFlow_coset {k : Nat} (g : Nat → W k × W k) :
    Net6 (fun e x => (mix (g e).1 (fiveFlow (blank k) e x).1,
      mix (g e).2 (fiveFlow (blank k) e x).2)) := by
  apply (fiveFlow_net (blank k)).shift
    (fun e x => (mix (g e).1 x.1,mix (g e).2 x.2))
  intro e x y h
  exact Prod.ext (recoverRight (congrArg Prod.fst h) rfl)
    (recoverRight (congrArg Prod.snd h) rfl)

end Distinctions.Counting

