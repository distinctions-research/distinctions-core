module

public import Std

@[expose] public section

/-!
# Open-chain transport is independent of history exactly when squares agree

When Two Answers Meet, DCCCLXIX. Indices start at zero. Entry i of a
shape counts successes strictly before failure i. A descent crosses it
with success b(i)-1. A rise uses the inverse payload map. No time,
generator commutation on overlapping pairs, or preferred history enters
the hypotheses. We allow state-dependent gates on the whole payload,
then specialize to arbitrary invertible gates on the two moving registers.
-/

namespace Encounter

structure Shape (n m : Nat) where
  b : Nat → Nat
  outside : ∀ i, n ≤ i → b i = 0
  bounded : ∀ i, b i ≤ m
  ordered : ∀ i j, i < j → j < n → b i ≤ b j

variable {n m : Nat} {s t : Shape n m} {i j : Nat}

theorem shape_ext (h : ∀ k, s.b k = t.b k) : s = t := by
  cases s; cases t
  simp only [Shape.mk.injEq]
  exact funext h

def Legal (s : Shape n m) (i : Nat) : Prop :=
  0 < s.b i ∧ ∀ j, j < i → s.b j < s.b i

theorem Legal.inside (h : Legal s i) : i < n := by
  have := s.outside i
  have := h.1
  omega

def lower (s : Shape n m) (i : Nat) (h : Legal s i) : Shape n m where
  b k := if k = i then s.b k - 1 else s.b k
  outside k hk := by simp [s.outside k hk]
  bounded k := by
    have := s.bounded k
    split <;> omega
  ordered a b ab bn := by
    have := s.ordered a b ab bn
    by_cases e : b = i
    · subst b
      have := h.2 a ab
      split <;> split <;> omega
    · simp only [ite_eq_right e]
      split <;> omega

theorem lower_at (h : Legal s i) : (lower s i h).b i = s.b i - 1 := by
  simp [lower]

theorem lower_else (h : Legal s i) (ne : j ≠ i) : (lower s i h).b j = s.b j := by
  simp [lower,ne]

theorem remains (h : Legal s i) (k : Legal s j) (ne : i ≠ j) :
    Legal (lower s i h) j := by
  unfold Legal
  rw [lower_else h ne.symm]
  refine ⟨k.1, fun a ha => ?_⟩
  have := k.2 a ha
  simp only [lower]
  split <;> omega

theorem square (h : Legal s i) (k : Legal s j) (ne : i ≠ j) :
    lower (lower s i h) j (remains h k ne) =
    lower (lower s j k) i (remains k h ne.symm) := by
  apply shape_ext
  intro a
  simp only [lower]
  split <;> split <;> simp_all

theorem distinct_arrivals (h : Legal s i) (k : Legal s j) (ne : i ≠ j) :
    s.b i - 1 ≠ s.b j - 1 := by
  have := h.1
  have := k.1
  rcases Nat.lt_or_gt_of_ne ne with e|e
  · have := k.2 i e
    omega
  · have := h.2 j e
    omega

def count (s : Shape n m) : Nat → Nat
  | 0 => 0
  | r+1 => count s r + s.b r

theorem drop_count (h : Legal s i) (r : Nat) :
    count (lower s i h) r + (if i < r then 1 else 0) = count s r := by
  induction r with
  | zero => simp [count]
  | succ r ih =>
    rw [count, count]
    rcases Nat.lt_trichotomy i r with a|a|a
    · rw [lower_else h (by omega : r ≠ i)]
      split at ih <;> split <;> omega
    · subst r
      rw [lower_at h]
      have := h.1
      split at ih <;> split <;> omega
    · rw [lower_else h (by omega : r ≠ i)]
      split at ih <;> split <;> omega

def height (s : Shape n m) := count s n

theorem lower_height (h : Legal s i) : height (lower s i h) < height s := by
  have e := drop_count h n
  rw [ite_eq_left h.inside] at e
  unfold height
  omega

theorem terminal (h : ∀ i, ¬ Legal s i) : ∀ k, s.b k = 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases pos : 0 < s.b k
    · exact False.elim (h k ⟨pos,fun j hj => by rw [ih j hj]; exact pos⟩)
    · omega

structure Gate (A : Type) where
  run : A → A
  undo : A → A
  back : ∀ x, undo (run x) = x
  forth : ∀ y, run (undo y) = y

abbrev Law (n m : Nat) (A : Type) := Shape n m → Nat → Gate A
variable {A : Type} (G : Law n m A)

/-- Transport along a finite legal walk. Each step may go either way. -/
inductive Walk : Shape n m → Shape n m → (A → A) → Prop where
  | stay (u) : Walk u u id
  | down (u i) (h : Legal u i) : Walk u (lower u i h) (G u i).run
  | up (u i) (h : Legal u i) : Walk (lower u i h) u (G u i).undo
  | chain {u v w f g} : Walk u v f → Walk v w g → Walk u w (g ∘ f)

def Flat : Prop :=
  ∀ u i j (h : Legal u i) (k : Legal u j), i ≠ j →
    (G (lower u i h) j).run ∘ (G u i).run =
    (G (lower u j k) i).run ∘ (G u j).run

def Independent : Prop :=
  ∀ {u v f g}, Walk G u v f → Walk G u v g → f = g

theorem necessary (hyp : Independent G) : Flat G := by
  intro u i j h k ne
  have a := Walk.chain (Walk.down (G := G) u i h) (Walk.down (G := G) _ j (remains h k ne))
  have b := Walk.chain (Walk.down (G := G) u j k) (Walk.down (G := G) _ i (remains k h ne.symm))
  rw [square h k ne] at a
  exact hyp a b

/-- A proof device, never a step required of the population. -/
inductive Drain : Shape n m → (A → A) → Prop where
  | stop (u) (none : ∀ i, ¬ Legal u i) : Drain u id
  | next (u i) (h : Legal u i) {f} : Drain (lower u i h) f →
      Drain u (f ∘ (G u i).run)

theorem drain_exists (s : Shape n m) : ∃ f, Drain G s f := by
  suffices ∀ r, ∀ u, height u < r → ∃ f, Drain G u f from this _ _ (Nat.lt_succ_self _)
  intro r
  induction r with
  | zero => intro u h; omega
  | succ r ih =>
    intro u hu
    by_cases e : ∃ i, Legal u i
    · obtain ⟨i,h⟩ := e
      have := lower_height h
      obtain ⟨f,hf⟩ := ih _ (by omega : height (lower u i h) < r)
      exact ⟨_,Drain.next u i h hf⟩
    · exact ⟨_,Drain.stop u fun i w => e ⟨i,w⟩⟩

theorem drain_cancel {f} (d : Drain G s f) : ∀ x y, f x = f y → x = y := by
  induction d with
  | stop => exact fun _ _ h => h
  | next u i h rest ih =>
    intro x y e
    have eq := congrArg (G u i).undo (ih _ _ e)
    simpa only [Gate.back] using eq

theorem drain_unique (flat : Flat G) {f g} (df : Drain G s f) (dg : Drain G s g) :
    f = g := by
  suffices ∀ r, ∀ u, height u < r → ∀ f g, Drain G u f → Drain G u g → f = g from
    this _ _ (Nat.lt_succ_self _) f g df dg
  intro r
  induction r with
  | zero => intro u h; omega
  | succ r ih =>
    intro u hu a b da db
    cases da with
    | stop _ na =>
      cases db with
      | stop => rfl
      | next _ i k _ => exact False.elim (na i k)
    | @next _ i h a da =>
      have ha : height (lower u i h) < r := by have := lower_height h; omega
      cases db with
      | stop _ nb => exact False.elim (nb i h)
      | @next _ j k b db =>
        by_cases ij : i = j
        · subst j
          rw [ih _ ha a b da db]
        have hb : height (lower u j k) < r := by have := lower_height k; omega
        obtain ⟨z,zd⟩ := drain_exists G (lower (lower u i h) j (remains h k ij))
        have za := Drain.next _ j (remains h k ij) zd
        rw [square h k ij] at zd
        have zb := Drain.next _ i (remains k h (Ne.symm ij)) zd
        rw [ih _ ha a _ da za, ih _ hb b _ db zb]
        exact congrArg (fun p => z ∘ p) (flat u i j h k ij)

/-- Transport followed by the reference descent always gives the same
result as the descent from the start. The claim includes arbitrary rises. -/
theorem telescope (flat : Flat G) {f} (w : Walk G s t f) :
    ∀ a b, Drain G s a → Drain G t b → a = b ∘ f := by
  induction w with
  | stay =>
    intro a b da db
    exact drain_unique G flat da db
  | down u i h =>
    intro a b da db
    exact drain_unique G flat da (Drain.next u i h db)
  | up u i h =>
    intro a b da db
    rw [drain_unique G flat db (Drain.next u i h da)]
    funext x
    simp only [Function.comp_apply,Gate.forth]
  | @chain u v z f g w₁ w₂ ih₁ ih₂ =>
    intro a b da db
    obtain ⟨c,dc⟩ := drain_exists G v
    rw [ih₁ a c da dc, ih₂ c b dc db]
    rfl

theorem sufficient (flat : Flat G) : Independent G := by
  intro u v f g a b
  obtain ⟨p,hp⟩ := drain_exists G u
  obtain ⟨q,hq⟩ := drain_exists G v
  have eq := (telescope G flat a p q hp hq).symm.trans (telescope G flat b p q hp hq)
  funext x
  exact drain_cancel G hq _ _ (congrFun eq x)

theorem square_criterion : Independent G ↔ Flat G := ⟨necessary G,sufficient G⟩

theorem no_trace (flat : Flat G) {f} (loop : Walk G s s f) : f = id :=
  sufficient G flat loop (.stay _)

/-! ## Arbitrary local gates on the two moving populations

A coordinate denotes a rank, not a physical address. Only coordinates
less than the population sizes can be changed. Outside values may be
filled arbitrarily. Both populations may have different alphabets.
-/

variable {P H : Type}

structure Payload (P H : Type) where
  fail : Nat → P
  pass : Nat → H

def pair (i j : Nat) (x : Payload P H) := (x.fail i,x.pass j)

def put {B : Type} (u : Nat → B) (i : Nat) (v : B) : Nat → B :=
  fun r => if r = i then v else u r

def write (i j : Nat) (x : Payload P H) (z : P × H) : Payload P H :=
  ⟨put x.fail i z.1, put x.pass j z.2⟩

theorem read_back (x : Payload P H) (z : P × H) :
    pair i j (write i j x z) = z := by simp [pair,write,put]

theorem untouched {a b : Nat} (hi : i ≠ a) (hj : j ≠ b) (x : Payload P H) (z : P × H) :
    pair i j (write a b x z) = pair i j x := by simp [pair,write,put,hi,hj]

theorem restore (x : Payload P H) (z : P × H) :
    write i j (write i j x z) (pair i j x) = x := by
  cases x
  unfold write
  congr 1 <;> funext r <;> simp [write,put,pair] <;> split <;> simp_all

theorem disjoint_writes {a b : Nat} (hi : i ≠ a) (hj : j ≠ b)
    (x : Payload P H) (z y : P × H) :
    write i j (write a b x y) z = write a b (write i j x z) y := by
  unfold write
  congr 1 <;> funext r <;> simp only [put] <;> split <;> split <;> simp_all

def atPair (i j : Nat) (T : Gate (P × H)) : Gate (Payload P H) where
  run x := write i j x (T.run (pair i j x))
  undo x := write i j x (T.undo (pair i j x))
  back x := by rw [read_back, Gate.back,restore]
  forth x := by rw [read_back, Gate.forth,restore]

theorem exchange {a b : Nat} (hi : i ≠ a) (hj : j ≠ b)
    (T U : Gate (P × H)) :
    (atPair i j T).run ∘ (atPair a b U).run =
    (atPair a b U).run ∘ (atPair i j T).run := by
  funext x
  simp only [Function.comp_apply,atPair,untouched hi hj,untouched hi.symm hj.symm]
  exact disjoint_writes hi hj x _ _

variable (D : Nat → Nat → Gate (P × H))

def localLaw : Law n m (Payload P H) :=
  fun u a => atPair a (u.b a - 1) (D a (u.b a - 1))

theorem local_squares : Flat (localLaw (n := n) (m := m) D) := by
  intro u a b h k ne
  simp only [localLaw,lower_else h ne.symm,lower_else k ne]
  exact exchange ne.symm (distinct_arrivals h k ne).symm _ _

theorem local_independent : Independent (localLaw (n := n) (m := m) D) :=
  sufficient _ (local_squares D)

theorem local_closed {f} (w : Walk (localLaw D) s s f) : f = id :=
  no_trace _ (local_squares D) w

/-! ## Returning participants

Equal endpoints of a history are unnecessary. When the same two
ranks are adjacent again in the same order, lower the other ranks
until no other move remains. The two comparison histories finish at
the same shape, and neither uses either of the returning registers.
-/

def Corner (s : Shape n m) (i : Nat) :=
  Legal s i ∧ ∀ j, Legal s j → j = i

theorem corner_value (h : Corner s i) :
    ∀ j, j < n → s.b j = if i ≤ j then s.b i else 0 := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    by_cases eq : j = i
    · subst j; simp
    by_cases a : i ≤ j
    · rw [ite_eq_left a]
      have v := s.ordered i j (by omega) hj
      by_cases e : s.b j = s.b i
      · exact e
      have k : Legal s j := by
        refine ⟨by omega,fun l hl => ?_⟩
        rw [ih l hl (by omega)]
        split <;> omega
      exact False.elim (eq (h.2 j k))
    · rw [ite_eq_right a]
      by_cases e : s.b j = 0
      · exact e
      have k : Legal s j := by
        refine ⟨by omega,fun l hl => ?_⟩
        rw [ih l hl (by omega)]
        split <;> omega
      exact False.elim (eq (h.2 j k))

theorem corner_unique (h : Corner s i) (k : Corner t i) (e : s.b i = t.b i) : s = t := by
  apply shape_ext
  intro l
  by_cases a : l < n
  · rw [corner_value h l a,corner_value k l a,e]
  · rw [s.outside l (by omega), t.outside l (by omega)]

theorem keep_pair (h : Legal s i) :
    ∃ u f, Corner u i ∧ u.b i = s.b i ∧ Walk (localLaw D) s u f ∧
      ∀ x, pair i (s.b i - 1) (f x) = pair i (s.b i - 1) x := by
  suffices ∀ r, ∀ v : Shape n m, Legal v i → height v < r →
      ∃ u f, Corner u i ∧ u.b i = v.b i ∧ Walk (localLaw D) v u f ∧
        ∀ x, pair i (v.b i - 1) (f x) = pair i (v.b i - 1) x from
    this _ s h (Nat.lt_succ_self _)
  intro r
  induction r with
  | zero => intro u hu e; omega
  | succ r ih =>
    intro v hv e
    by_cases ex : ∃ j, Legal v j ∧ i ≠ j
    · obtain ⟨j,k,ne⟩ := ex
      have := lower_height k
      obtain ⟨w,f,c,d,a,b⟩ := ih _ (remains k hv ne.symm) (by omega)
      rw [lower_else k ne] at d b
      refine ⟨w,_,c,d,Walk.chain (.down v j k) a,fun x => ?_⟩
      rw [Function.comp_apply,b]
      exact untouched ne (distinct_arrivals hv k ne) x _
    · refine ⟨v,id,⟨hv,?_⟩,rfl,.stay v,fun _ => rfl⟩
      intro j k
      by_cases eq : j = i
      · exact eq
      · exact False.elim (ex ⟨j,k,Ne.symm eq⟩)

/-- Both registers return exactly when the same success and failure
are next to one another with the success first. Other ranks may have
changed positions and contents. -/
theorem reunion {f} (h : Legal s i) (k : Legal t i) (e : s.b i = t.b i)
    (w : Walk (localLaw D) s t f) (x : Payload P H) :
    pair i (s.b i - 1) (f x) = pair i (s.b i - 1) x := by
  obtain ⟨a,p,ca,ea,wa,pa⟩ := keep_pair D h
  obtain ⟨b,q,cb,eb,wb,pb⟩ := keep_pair D k
  have eq := corner_unique ca cb (ea.trans (e.trans eb.symm))
  subst b
  have agree := congrFun (local_independent D (Walk.chain w wb) wa) x
  rw [← e] at pb
  exact (pb (f x)).symm.trans ((congrArg (pair i (s.b i - 1)) agree).trans (pa x))

/-- Same statement on the other side of the very same crossing.
Conjugating the intervening walk by the two edge operations recovers
the case above. -/
theorem reunion_after {f} (h : Legal s i) (k : Legal t i) (e : s.b i = t.b i)
    (w : Walk (localLaw D) (lower s i h) (lower t i k) f) (x : Payload P H) :
    pair i (s.b i - 1) (f x) = pair i (s.b i - 1) x := by
  have v := Walk.chain (Walk.chain (.down s i h) w) (.up t i k)
  have a := reunion D h k e v ((localLaw D s i).undo x)
  simp only [Function.comp_apply,Gate.forth] at a
  simp only [localLaw,atPair,← e,read_back] at a
  have b := congrArg (D i (s.b i - 1)).run a
  simpa only [Gate.forth] using b


/-- Reversing the crossing at reunion undoes the first gate on the
actual departing pair, for every intervening history as above. -/
theorem reverse_use {f} (h : Legal s i) (k : Legal t i) (e : s.b i = t.b i)
    (w : Walk (localLaw D) (lower s i h) (lower t i k) f) (x : Payload P H) :
    pair i (s.b i - 1) ((localLaw D t i).undo (f ((localLaw D s i).run x))) =
      pair i (s.b i - 1) x :=
  reunion D h k e (Walk.chain (Walk.chain (.down s i h) w) (.up t i k)) x

end Encounter


/-!
## Guarded ancestry on a cycle of non-hole carriers

DCCCLXXVI–DCCCLXXVII. Index carriers by their cyclic order after
omitting holes. Motions that preserve their order change nothing in
these coordinates. Legal transactions are allowed to use arbitrary
exterior bits. Extra physical eligibility tests only restrict the paths.
This is a safety result. The model does not assume or prove eventual
return under random opportunities.
-/

namespace Encounter.Kin

structure Order (I : Type) where
  prev : I → I
  succ : I → I
  ps : ∀ i, prev (succ i) = i
  sp : ∀ i, succ (prev i) = i

structure Node where
  busy : Bool
  p : Bool
  q : Bool

variable {I : Type} (o : Order I)

abbrev Word (I : Type) := I → Node

def read (w : Word I) (i : I) : Bool × Bool :=
  ((w i).p ^^ (w (o.succ i)).q, (w (o.succ i)).p ^^ (w i).q)

def writeLeft (u v : Node) (b : Bool) : Node := ⟨!u.busy,b ^^ v.q,u.q⟩
def writeRight (u v : Node) (b : Bool) : Node := ⟨!v.busy,(!b) ^^ u.q,v.q⟩

/-- A transaction stores a signed exterior pair on the two carriers.
The output old exterior is the cross-comparison of the incoming pair. -/
structure Trade (w z : Word I) (i : I) (b : Bool) : Prop where
  guardLeft : (w (o.prev i)).busy = false
  guardRight : (w (o.succ (o.succ i))).busy = false
  aligned : (w i).busy = (w (o.succ i)).busy
  opposed : (read o w i).1 ≠ (read o w i).2
  left : z i = writeLeft (w i) (w (o.succ i)) b
  right : z (o.succ i) = writeRight (w i) (w (o.succ i)) b
  off : ∀ k, k ≠ i → k ≠ o.succ i → z k = w k

structure Holds (w : Word I) (i : I) (b : Bool) : Prop where
  guardLeft : (w (o.prev i)).busy = false
  guardRight : (w (o.succ (o.succ i))).busy = false
  left : (w i).busy = true
  right : (w (o.succ i)).busy = true
  recover : read o w i = (b,!b)

variable {o} {w z : Word I} {a c : I} {b r : Bool}

theorem stored (h : Trade o w z a b) : read o z a = (b,!b) := by
  simp [read,h.left,h.right,writeLeft,writeRight,Bool.xor_assoc]

theorem opening (h : Trade o w z a b) (idle : (w a).busy = false)
    (apart₁ : o.prev a ≠ a) (apart₂ : o.prev a ≠ o.succ a)
    (apart₃ : o.succ (o.succ a) ≠ a) (apart₄ : o.succ (o.succ a) ≠ o.succ a) :
    Holds o z a b := by
  refine ⟨?_,?_,?_,?_,stored h⟩
  · rw [h.off _ apart₁ apart₂,h.guardLeft]
  · rw [h.off _ apart₃ apart₄,h.guardRight]
  · simp [h.left,writeLeft,idle]
  · simp [h.right,writeRight,← h.aligned,idle]

theorem isolated (p : Holds o w a b) (m : Trade o w z c r) (other : c ≠ a) :
    (z (o.prev a) = w (o.prev a)) ∧ z a = w a ∧ z (o.succ a) = w (o.succ a) ∧
    z (o.succ (o.succ a)) = w (o.succ (o.succ a)) := by
  have x : c ≠ o.prev a := by
    intro e
    have h := m.aligned
    rw [e, o.sp, p.guardLeft,p.left] at h
    contradiction
  have y : c ≠ o.succ a := by
    intro e
    have h := m.aligned
    rw [e,p.right,p.guardRight] at h
    contradiction
  refine ⟨m.off _ x.symm ?_, m.off _ other.symm ?_, m.off _ y.symm ?_, m.off _ ?_ ?_⟩
  · intro e
    have t := congrArg o.succ e
    rw [o.sp] at t
    have h := m.guardRight
    rw [← t,p.left] at h
    contradiction
  · intro e
    have t := congrArg o.prev e
    rw [o.ps] at t
    exact x t.symm
  · intro e
    have t := congrArg o.prev e
    rw [o.ps,o.ps] at t
    exact other t.symm
  · intro e
    have h := m.guardLeft
    rw [← e,o.ps,p.right] at h
    contradiction
  · intro e
    have t := congrArg o.prev e
    rw [o.ps,o.ps] at t
    exact y t.symm

theorem invariant (p : Holds o w a b) (m : Trade o w z c r) (other : c ≠ a) :
    Holds o z a b := by
  obtain ⟨l,u,v,t⟩ := isolated p m other
  refine ⟨by rw [l,p.guardLeft],by rw [t,p.guardRight],by rw [u,p.left],
    by rw [v,p.right],?_⟩
  rw [read,u,v]
  exact p.recover

inductive Until (o : Order I) (a : I) : Word I → Word I → Prop where
  | stay (x) : Until o a x x
  | next {x y z c r} : Until o a x y → Trade o y z c r → c ≠ a → Until o a x z

theorem remembered (history : Until o a w z) (p : Holds o w a b) :
    Holds o z a b ∧ z a = w a ∧ z (o.succ a) = w (o.succ a) := by
  induction history with
  | stay => exact ⟨p,rfl,rfl⟩
  | next _ m other ih =>
    obtain ⟨q,y,v⟩ := ih
    obtain ⟨_,i,j,_⟩ := isolated q m other
    exact ⟨invariant q m other,i.trans y,j.trans v⟩

theorem read_on_close {u : Word I} (history : Until o a w z) (p : Holds o w a b)
    (closing : Trade o z u a r) :
    read o z a = (b,!b) ∧ (u a).busy = false ∧ (u (o.succ a)).busy = false := by
  have q := (remembered history p).1
  exact ⟨q.recover,by simp [closing.left,writeLeft,q.left],
    by simp [closing.right,writeRight,q.right]⟩

end Encounter.Kin

/-!
## Which old failure changes?

Vertices a,b,c,!b,d form the old five-site neighborhood of an eligible
center. A joint move replaces b,!b by y,!y and negates c. The four
failure bits are adjacent XORs. Keeping their total for either possible
incoming y is equivalent to equality of the two far endpoints.
-/

namespace Encounter.Kin

abbrev Four := Bool × Bool × Bool × Bool

def status (a b c d : Bool) : Four := (a ^^ b, b ^^ c, c ^^ (!b), (!b) ^^ d)

def total (x : Four) := x.1.toNat + x.2.1.toNat + x.2.2.1.toNat + x.2.2.2.toNat

def inner (x : Four) : Four := (x.1,x.2.2.1,x.2.1,x.2.2.2)
def outer (x : Four) : Four := (x.2.2.2,x.2.1,x.2.2.1,x.1)

theorem far_endpoints (a b c d : Bool) :
    (∀ y, total (status a y (!c) d) = total (status a b c d)) ↔ a = d := by
  revert a b c d
  decide

theorem reroute (a b c y : Bool) :
    status a y (!c) a = (if y = b then inner else outer) (status a b c a) := by
  revert a b c y
  decide

theorem different_answers (a b c : Bool) :
    status a b (!c) a ≠ status a (!b) (!c) a := by
  revert a b c
  decide

/-- For either sign of the old exterior, the left occupied share
can be produced in exactly one way from the two fair q bits. -/
def shares (b x y : Bool) := ((b ^^ y,x),((!b) ^^ x,y))

theorem shares_hidden (b u v : Bool) :
    (∀ x y, (shares b x y).1 = (u,v) ↔ (x,y) = (v,b ^^ u)) ∧
    (∀ x y, (shares b x y).2 = (u,v) ↔ (x,y) = ((!b) ^^ u,v)) := by
  revert b u v
  decide

theorem shares_joint (b x y : Bool) :
    ((shares b x y).1.1 ^^ (shares b x y).2.2) = b ∧
    ((shares b x y).2.1 ^^ (shares b x y).1.2) = !b := by
  revert b x y
  decide

/-- Changing the exterior recorded at opening reverses which physical
pair trades its failure at the same receiving neighborhood. -/
theorem intervention {I : Type} {o : Order I} {a : I} {w z w' z' : Word I} {b : Bool}
    (hold : Holds o w a b) (hold' : Holds o w' a (!b))
    (h : Until o a w z) (h' : Until o a w' z') (l c : Bool) :
    status l (read o z a).1 (!c) l ≠ status l (read o z' a).1 (!c) l := by
  rw [(remembered h hold).1.recover, (remembered h' hold').1.recover]
  exact different_answers l b c

end Encounter.Kin

/-!
## Re-expressing occupied payloads in the customer frames

A freely chosen reversible presentation at each shape conjugates
every edge. Thus it cannot create a dependence on the order of steps.
-/
namespace Encounter

variable {n m : Nat} {A : Type} (G : Law n m A) (W : Shape n m → Gate A)

def change (g a b : Gate A) : Gate A where
  run x := b.run (g.run (a.undo x))
  undo y := a.run (g.undo (b.undo y))
  back x := by simp only [Gate.back,Gate.forth]
  forth x := by simp only [Gate.back,Gate.forth]

instance (u : Shape n m) (i : Nat) : Decidable (Legal u i) :=
  decidable_of_iff (0 < u.b i ∧ ∀ j : Fin i, u.b j < u.b i)
    ⟨fun h => ⟨h.1,fun j hj => h.2 ⟨j,hj⟩⟩,fun h => ⟨h.1,fun j => h.2 _ j.isLt⟩⟩

/-- Set the unused values on illegal descents arbitrarily. -/
def presented : Law n m A :=
  fun u i => if h : Legal u i then
    change (G u i) (W u) (W (lower u i h)) else G u i

theorem presented_at (u : Shape n m) (i : Nat) (h : Legal u i) :
    presented G W u i = change (G u i) (W u) (W (lower u i h)) := by
  unfold presented
  exact dite_eq_left h

theorem frame_invariance (ind : Independent G) : Independent (presented G W) := by
  apply sufficient
  intro u i j h k ne
  rw [presented_at _ _ _ i h,presented_at _ _ _ j k,
      presented_at _ _ _ j (remains h k ne),presented_at _ _ _ i (remains k h ne.symm),
      square h k ne]
  funext x
  simp only [Function.comp_apply,change,Gate.back]
  exact congrArg (W _).run (congrFun (necessary G ind u i j h k ne) ((W u).undo x))

end Encounter
