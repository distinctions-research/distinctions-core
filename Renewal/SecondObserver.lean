module

public import Std

@[expose] public section

/-!
SecondObserver.lean
An exact classical model of two old service obligations.
The response carrier may change even if its old logical job survives.
There is no request to report the intervening branch in Survives.
-/

namespace SecondObserver

def One {X Y : Type} (f : X → Y) := ∀ ⦃x y⦄, f x = f y → x = y
def Onto {X Y : Type} (f : X → Y) := ∀ y, ∃ x, f x = y

variable {X Y S A M N : Type}

/- Section 1. Two old jobs and two possible interferences. -/

abbrev Service (M : Type) := Bool → M → Bool
abbrev Pulse := Bool → Bool → Bool
abbrev Update (M : Type) := Bool → Bool → M → M

def Faithful (D : Service M) : Prop := ∀ m, D false m ≠ D true m
def Reversible (W : Pulse) : Prop := ∀ s, W s false ≠ W s true
def Nontrivial (W : Pulse) : Prop := ∃ y, W false y ≠ W true y
def Survives (D : Service M) (W : Pulse) (U : Update M) : Prop :=
  ∀ s y m, D (W s y) (U s y m) = D y m

def orientation (D : Service M) (m : M) := D false m
def Matched (D : Service M) (E : Service N) (m : M) (n : N) :=
  ∀ y, D y m = E y n

variable {D : Service M} {E : Service N} {W : Pulse} {U : Update M}

private theorem bool_form (f : Bool → Bool) (ne : f false ≠ f true) (b : Bool) :
    f b = (b ^^ f false) := by
  cases b
  · simp
  · cases x : f false <;> cases y : f true <;> simp_all

theorem service_form (h : Faithful D) (y : Bool) (m : M) :
    D y m = (y ^^ orientation D m) :=
  bool_form (fun v => D v m) (h m) y

theorem pulse_form (h : Reversible W) (s y : Bool) :
    W s y = (y ^^ W s false) := bool_form (W s) (h s) y

theorem separated (h : Reversible W) (k : Nontrivial W) (q : Bool) :
    W false q ≠ W true q := by
  obtain ⟨y, ne⟩ := k
  intro e
  rw [pulse_form h, pulse_form h true] at e ne
  exact ne (congrArg (fun b => y ^^ b) (by cases q <;> simpa using e))

theorem orientation_matched (d : Faithful D) (e : Faithful E) (m : M) (n : N) :
    Matched D E m n ↔ orientation D m = orientation E n := by
  refine ⟨fun h => h false, ?_⟩
  intro same y
  rw [service_form d, service_form e, same]

private theorem solve_xor (y w a b : Bool) :
    ((y ^^ w) ^^ b) = (y ^^ a) ↔ b = (a ^^ w) := by
  cases y <;> cases w <;> cases a <;> cases b <;> decide

/-- Consequence of preserving the ordinary job for every input.
    The entire new register may depend on the incoming job. -/
theorem forced_update (d : Faithful D) (w : Reversible W) :
    Survives D W U ↔ ∀ s y m, orientation D (U s y m) = (orientation D m ^^ W s false) := by
  constructor
  · intro ok s y m
    have f := ok s y m
    rw [service_form d, service_form d y, pulse_form w s y] at f
    exact (solve_xor _ _ _ _).mp f
  · intro ok s y m
    rw [service_form d, service_form d y, pulse_form w s y]
    exact (solve_xor _ _ _ _).mpr (ok s y m)

theorem compulsory_response (d : Faithful D) (w : Reversible W)
    (h : Survives D W U) (s y q : Bool) (m : M) :
    D q (U s y m) = W s (D q m) := by
  rw [pulse_form w s (D q m), service_form d, (forced_update d w).mp h, service_form d]
  exact (Bool.xor_assoc q _ _).symm

/-- Use each old service once. Neither service needs to receive the branch. -/
theorem cascade (d : Faithful D) (e : Faithful E) (w : Reversible W)
    (h : Survives D W U) {m : M} {n : N} (eq : Matched D E m n)
    (s y q : Bool) :
    D (E q n) (U s y m) = W s q ∧ E (D q (U s y m)) n = W s q := by
  have em := (orientation_matched d e m n).mp eq
  rw [pulse_form w s q]
  simp only [service_form d, service_form e, (forced_update d w).mp h, em]
  cases q <;> cases orientation E n <;> cases W s false <;> decide

theorem active_contrast (d : Faithful D) (e : Faithful E) (w : Reversible W)
    (g : Nontrivial W) (h : Survives D W U) {m m' : M} {n n' : N}
    (eq : Matched D E m n) (eq' : Matched D E m' n') (y y' q : Bool) :
    D (E q n) (U false y m) ≠ D (E q n') (U true y' m') := by
  rw [(cascade d e w h eq _ _ _).1, (cascade d e w h eq' _ _ _).1]
  exact separated w g q

theorem compulsory_record (d : Faithful D) (e : Faithful E) (w : Reversible W)
    (g : Nontrivial W) (h : Survives D W U) {m m' : M} {n n' : N}
    (eq : Matched D E m n) (eq' : Matched D E m' n') (y y' : Bool) :
    (U false y m, n) ≠ (U true y' m', n') := by
  intro collision
  exact active_contrast d e w g h eq eq' y y' false
    (congrArg (fun p : M × N => D (E false p.2) p.1) collision)

/-- A reused job q can be restored by another pass through the same two
    services. The carrier states are retained throughout. -/
theorem cascade_recovery (d : Faithful D) (e : Faithful E) (q : Bool) (m : M) (n : N) :
    D (E (D (E q n) m) n) m = q := by
  simp only [service_form d, service_form e]
  cases q <;> cases orientation E n <;> cases orientation D m <;> decide

/-- Updating both old payloads in lockstep erases the relative response. -/
theorem common_mode (d : Faithful D) (e : Faithful E) (w : Reversible W)
    (h : Survives D W U) {V : Update N} (k : Survives E W V)
    {m : M} {n : N} (eq : Matched D E m n) (s x y q : Bool) :
    D (E q (V s x n)) (U s y m) = q := by
  have em := (orientation_matched d e m n).mp eq
  simp only [service_form d, service_form e, (forced_update d w).mp h,
    (forced_update e w).mp k, em, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/- Is a new response forced without the old relation? The next criterion
   only assumes that an old pair of carriers is in an allowed set K. -/

def StepReads (K : M → N → Prop) (U : Update M) : Prop :=
  ∃ read : M → N → Bool, ∀ m n, K m n → ∀ s y, read (U s y m) n = s

def Known (K : M → N → Prop) (D : Service M) : Prop :=
  ∀ m m' n, K m n → K m' n → orientation D m = orientation D m'

private theorem xrd (s f t : Bool) (h : f ≠ t) :
    ((if s then t else f) ^^ f) = s := by
  cases f <;> cases t <;> cases s <;> simp_all

theorem known_suffices (d : Faithful D) (w : Reversible W) (g : Nontrivial W)
    (h : Survives D W U) {K : M → N → Prop} (k : Known K D) : StepReads K U := by
  classical
  have pick : ∀ n, ∃ b, ∀ m, K m n → orientation D m = b := by
    intro n
    by_cases hn : ∃ m, K m n
    · obtain ⟨m,hm⟩ := hn
      exact ⟨_, fun m' hm' => k m' m n hm' hm⟩
    exact ⟨false, fun m hm => (hn ⟨m,hm⟩).elim⟩
  obtain ⟨b,hb⟩ := Classical.skolem.mp pick
  refine ⟨fun m n => (b n ^^ orientation D m) ^^ W false false, ?_⟩
  intro m n hk s y
  change ((b n ^^ orientation D (U s y m)) ^^ W false false) = s
  rw [(forced_update d w).mp h, hb n m hk]
  have aux : ∀ u v : Bool, (u ^^ (u ^^ v)) = v := by decide
  rw [aux]
  have hz := xrd s (W false false) (W true false) (separated w g false)
  cases s <;> exact hz

/-- Minimality means the old service already distinguishes any two
    different carrier states. There are no invisible spare labels. -/
theorem known_necessary (d : Faithful D) (w : Reversible W) (g : Nontrivial W)
    (h : Survives D W U) (minimal : One (orientation D)) {K : M → N → Prop}
    (k : StepReads K U) : Known K D := by
  obtain ⟨read,hr⟩ := k
  intro m m' n km km'
  apply Classical.byContradiction
  intro ne
  have same : U false false m = U true false m' := by
    apply minimal
    rw [(forced_update d w).mp h, (forced_update d w).mp h true]
    have aux : ∀ a b f t : Bool, a ≠ b → f ≠ t → (a ^^ f) = (b ^^ t) := by decide
    exact aux _ _ _ _ ne (separated w g false)
  exact Bool.false_ne_true ((hr m n km false false).symm.trans
    ((congrArg (fun z => read z n) same).trans (hr m' n km' true false)))

theorem exact_test (d : Faithful D) (w : Reversible W) (g : Nontrivial W)
    (h : Survives D W U) (minimal : One (orientation D)) (K : M → N → Prop) :
    StepReads K U ↔ Known K D :=
  ⟨known_necessary d w g h minimal, known_suffices d w g h⟩



/- Section 2. Cost of agreement and duration of memory. -/

theorem discrepancy (d : Faithful D) (e : Faithful E) (w : Reversible W)
    (h : Survives D W U) (m : M) (n : N) (s y q : Bool) :
    D (E q n) (U s y m) = (W s q ^^ (orientation D m ^^ orientation E n)) := by
  rw [pulse_form w s q]
  simp only [service_form d, service_form e, (forced_update d w).mp h]
  cases q <;> cases orientation E n <;> cases orientation D m <;> cases W s false <;> decide

theorem exact_error (d : Faithful D) (e : Faithful E) (w : Reversible W)
    (h : Survives D W U) (m : M) (n : N) (s y q : Bool) :
    D (E q n) (U s y m) = W s q ↔ Matched D E m n := by
  rw [discrepancy d e w h, orientation_matched d e]
  cases orientation D m <;> cases orientation E n <;> cases W s q <;> decide

def delivery : Service Bool := fun y m => y ^^ m
def hit : Pulse := fun s y => y ^^ s
def adjust : Update Bool := fun s _ m => m ^^ s
def toggle (s : Bool) (v : Bool × Bool) : Bool × Bool := (v.1 ^^ s, v.2 ^^ s)

theorem delivery_faithful : Faithful delivery := by unfold Faithful delivery; decide
theorem hit_reversible : Reversible hit := by unfold Reversible hit; decide
theorem hit_nontrivial : Nontrivial hit := ⟨false,by decide⟩
theorem hit_preserves : Survives delivery hit adjust := by
  unfold Survives delivery hit adjust
  decide
theorem delivery_minimal : One (orientation delivery) := by
  intro a b h
  simpa [orientation, delivery] using h

theorem same_wire_forced {V : Update Bool} (h : Survives delivery hit V) :
    V = adjust := by
  funext s y m
  have k := (forced_update delivery_faithful hit_reversible).mp h s y m
  simpa [orientation, delivery, hit, adjust] using k

theorem physical_inverse (s : Bool) (v : Bool × Bool) : toggle s (toggle s v) = v := by
  rcases v with ⟨y,m⟩
  cases s <;> cases y <;> cases m <;> decide

theorem occupied (s x a m : Bool) :
    ∃ y z, delivery y m = x ∧ delivery z m = a ∧
      delivery (hit s y) (adjust s y m) = x ∧
      delivery (delivery y m) (adjust s y m) = hit s y := by
  refine ⟨x ^^ m, a ^^ m, ?_⟩
  cases s <;> cases x <;> cases a <;> cases m <;> decide

theorem no_agreement_no_reader : ¬ StepReads (fun _ _ : Bool => True) adjust := by
  intro k
  have impossible := known_necessary delivery_faithful hit_reversible hit_nontrivial
    hit_preserves delivery_minimal k false true false trivial trivial
  exact Bool.false_ne_true impossible

/-- Holding both local cells of only the altered job is insufficient. -/
theorem single_blind (v : Bool × Bool) (s : Bool) :
    ∃ w, toggle s w = v ∧ delivery w.1 w.2 = delivery v.1 v.2 := by
  exact ⟨toggle s v, physical_inverse s v, hit_preserves s v.1 v.2⟩

abbrev Two : Type := (Bool × Bool) × (Bool × Bool)
def aligned (v : Two) : Prop := v.1.2 = v.2.2
def parallelHit (s : Bool) (v : Two) : Two := (toggle s v.1, toggle s v.2)

theorem parallel_blind (v : Two) (same : aligned v) (s : Bool) :
    ∃ w, aligned w ∧ parallelHit s w = v ∧
         delivery w.1.1 w.1.2 = delivery v.1.1 v.1.2 ∧
         delivery w.2.1 w.2.2 = delivery v.2.1 v.2.2 := by
  refine ⟨parallelHit s v, congrArg (fun b => b ^^ s) same, ?_,
    hit_preserves s _ _, hit_preserves s _ _⟩
  simp [parallelHit, physical_inverse]

theorem idle_also_preserves (D : Service M) :
    Survives D (fun _ y => y) (fun _ _ m => m) := fun _ _ _ => rfl

def chain : List Bool → Bool × Bool → Bool × Bool
  | [], v => v
  | s :: rest, v => chain rest (toggle s v)
def parity : List Bool → Bool
  | [] => false
  | s :: rest => s ^^ parity rest

theorem accumulated (hist : List Bool) (v : Bool × Bool) :
    chain hist v = toggle (parity hist) v := by
  induction hist generalizing v with
  | nil => simp [chain, toggle, parity]
  | cons s rest ih =>
    rw [chain, ih]
    simp [toggle, parity, Bool.xor_assoc]

theorem history_preserves (hist : List Bool) (v : Bool × Bool) :
    delivery (chain hist v).1 (chain hist v).2 = delivery v.1 v.2 := by
  rw [accumulated]
  exact hit_preserves _ _ _

theorem rolling_receipt (hist : List Bool) (y m : Bool) :
    ((chain hist (y,m)).2 ^^ m) = parity hist := by
  rw [accumulated]
  cases parity hist <;> cases m <;> rfl

theorem two_histories (v : Bool × Bool) :
    chain [true,true] v = chain [false,false] v := by
  rw [accumulated, accumulated]
  rfl


/- Section 3. Independent old job and arbitrary reversible actions. -/

variable {p r : S → X → X} {mark : S → A → M} {restore : X → M → X × A}

def Protect (p : S → X → X) (mark : S → A → M) (restore : X → M → X × A) : Prop :=
  ∀ s x a, restore (p s x) (mark s a) = (x,a)

def Encodes (r : S → X → X) (mark : S → A → M) (read : M → (X → X) × A) : Prop :=
  ∀ s a, read (mark s a) = (r s,a)

theorem response_curve (undo : ∀ s x, p s (r s x) = x)
    (keep : Protect p mark restore) (s : S) (a : A) (y : X) :
    restore y (mark s a) = (r s y,a) := by
  have h := keep s (r s y) a
  rw [undo] at h
  exact h

theorem old_response_forced (undo : ∀ s x, p s (r s x) = x)
    (keep : Protect p mark restore) (y₀ : X) :
    Encodes r mark (fun m => (fun y => (restore y m).1, (restore y₀ m).2)) := by
  intro s a
  apply Prod.ext
  · funext y
    exact congrArg Prod.fst (response_curve undo keep s a y)
  · exact congrArg (fun v : X × A => v.2) (response_curve undo keep s a y₀)

theorem old_response_suffices (undo : ∀ s x, r s (p s x) = x)
    {read : M → (X → X) × A} (h : Encodes r mark read) :
    Protect p mark (fun y m => ((read m).1 y, (read m).2)) := by
  intro s x a
  simp only [h s a, undo]

theorem exact_restoration (y₀ : X) (h : ∀ s x, p s (r s x) = x)
    (k : ∀ s x, r s (p s x) = x) :
    (∃ f, Protect p mark f) ↔ ∃ read, Encodes r mark read := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨_,old_response_forced h hf y₀⟩
  · rintro ⟨read,hread⟩
    exact ⟨_,old_response_suffices k hread⟩

theorem carrier_injection (y₀ : X) (h : ∀ s x, p s (r s x) = x)
    (distinct : One r) (keep : Protect p mark restore) :
    One (fun v : S × A => mark v.1 v.2) := by
  let read : M → (X → X) × A := fun m => (fun y => (restore y m).1, (restore y₀ m).2)
  have labels : Encodes r mark read := old_response_forced h keep y₀
  rintro ⟨s,a⟩ ⟨t,b⟩ eq
  have z : (r s,a) = (r t,b) := (labels s a).symm.trans ((congrArg read eq).trans (labels t b))
  exact Prod.ext (distinct (congrArg Prod.fst z)) (congrArg (fun v : (X → X) × A => v.2) z)

theorem carrier_attained (undo : ∀ s x, r s (p s x) = x) :
    Protect p (fun s (a : A) => (s,a)) (fun y m => (r m.1 y,m.2)) :=
  fun s x a => congrArg (fun u => (u,a)) (undo s x)

theorem alias_allowed (undo : ∀ s x, r s (p s x) = x) :
    Protect p (fun s (a : A) => (r s,a)) (fun y m => (m.1 y,m.2)) :=
  fun s x a => congrArg (fun u => (u,a)) (undo s x)


/- Section 4. Counts, using only the standard library. -/

def Size (T : Type) (n : Nat) : Prop :=
  ∃ xs : List T, xs.Nodup ∧ (∀ x, x ∈ xs) ∧ xs.length = n

private theorem mapped {f : X → Y} (inj : One f) {xs : List X} (nd : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_,ih rest⟩
    intro h
    obtain ⟨z,present,e⟩ := List.mem_map.mp h
    exact absent (inj e ▸ present)

private theorem counts {xs ys : List X} (h : xs.Nodup) (sub : ∀ x, x ∈ xs → x ∈ ys) :
    xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp h
    have hy := sub x (by simp)
    have hz := ih (ys:=ys.erase x) hn fun z hmem =>
      (List.mem_erase_of_ne (show z ≠ x from fun e => hx (e ▸ hmem))).mpr
        (sub z (by simp [hmem]))
    have hpos := List.length_pos_of_mem hy
    rw [List.length_erase_of_mem hy] at hz
    rw [List.length_cons]
    omega

theorem size_le {n m : Nat} (a : Size X n) (b : Size Y m) {f : X → Y} (inj : One f) :
    n ≤ m := by
  obtain ⟨xs,hn,_,rfl⟩ := a
  obtain ⟨ys,_,all,rfl⟩ := b
  have k := counts (mapped inj hn) (ys:=ys) (fun y _ => all y)
  simpa using k

private def rect (xs : List X) (ys : List Y) := xs.flatMap fun a => ys.map (Prod.mk a)

private theorem rect_mem (x : X) (y : Y) (xs : List X) (ys : List Y) :
    (x,y) ∈ rect xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [rect]

private theorem rect_length (xs : List X) (ys : List Y) :
    (rect xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [rect]
  | cons x xs ih =>
    change (ys.map (Prod.mk x) ++ rect xs ys).length = _
    rw [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem rect_nd {xs : List X} {ys : List Y} (a : xs.Nodup) (b : ys.Nodup) :
    (rect xs ys).Nodup := by
  induction xs with
  | nil => simp [rect]
  | cons x xs ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp a
    change (ys.map (Prod.mk x) ++ rect xs ys).Nodup
    refine List.pairwise_append.mpr ⟨mapped (f:=Prod.mk x) ?_ b,ih rest,?_⟩
    · intro v w e
      exact congrArg Prod.snd e
    · intro v hv w hw same
      obtain ⟨z,_,e⟩ := List.mem_map.mp hv
      rw [← same, ← e] at hw
      exact absent ((rect_mem _ _ _ _).mp hw).1

theorem product_size {n m : Nat} (a : Size X n) (b : Size Y m) :
    Size (X × Y) (n*m) := by
  obtain ⟨xs,hn,ha,rfl⟩ := a
  obtain ⟨ys,kn,ka,rfl⟩ := b
  refine ⟨rect xs ys, rect_nd hn kn, ?_, rect_length xs ys⟩
  rintro ⟨x,y⟩
  exact (rect_mem _ _ _ _).mpr ⟨ha x,ka y⟩

theorem size_bool : Size Bool 2 := by
  exact ⟨[false,true], by decide, by decide, rfl⟩

theorem capacity {n a m : Nat} (ns : Size S n) (na : Size A a) (nm : Size M m)
    (y₀ : X) (undo : ∀ s x, p s (r s x) = x)
    (distinct : One r) (keep : Protect p mark restore) :
    n*a ≤ m := size_le (product_size ns na) nm (carrier_injection y₀ undo distinct keep)

def Bits : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Bits n

def mask : (n : Nat) → Bits n → Bits n → Bits n
  | 0, _, _ => ()
  | n+1, s, v => (s.1 ^^ v.1,mask n s.2 v.2)

def zeros : (n : Nat) → Bits n
  | 0 => ()
  | n+1 => (false,zeros n)

theorem bits_size (n : Nat) : Size (Bits n) (2^n) := by
  induction n with
  | zero =>
    exact ⟨[()],List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,fun x => by cases x; exact List.mem_cons_self,rfl⟩
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm]
    exact product_size size_bool ih

theorem mask_inverse (n : Nat) (s v : Bits n) : mask n s (mask n s v) = v := by
  induction n with
  | zero => cases v; rfl
  | succ n ih =>
    change Bool × Bits n at s v
    change (_,_)=v
    apply Prod.ext
    · change (s.1 ^^ (s.1 ^^ v.1)) = v.1
      rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    · exact ih s.2 v.2

theorem mask_recovers (n : Nat) (s : Bits n) : mask n s (zeros n) = s := by
  induction n with
  | zero => cases s; rfl
  | succ n ih =>
    change Bool × Bits n at s
    change (_,_)=s
    apply Prod.ext
    · exact Bool.xor_false s.1
    · exact ih s.2

theorem mask_distinct (n : Nat) : One (mask n) := by
  intro s t eq
  exact (mask_recovers n s).symm.trans
    ((congrFun eq (zeros n)).trans (mask_recovers n t))

theorem independent_cost {n a m : Nat} (na : Size A a) (nm : Size M m)
    {k : Bits n → A → M} {f : Bits n → M → Bits n × A}
    (keep : Protect (mask n) k f) : 2^n*a ≤ m :=
  capacity (bits_size n) na nm (zeros n) (mask_inverse n) (mask_distinct n) keep

theorem independent_attained (n : Nat) :
    Protect (mask n) (fun s (a : A) => (s,a)) (fun y m => (mask n m.1 y,m.2)) :=
  carrier_attained (mask_inverse n)



/- Section 5. Deriving the initial relation from an earlier shared use,
   then separating differential motion from a common change. -/

/-- If either service could answer even a single same physical word
    correctly in a previous transaction, their whole curves agree. -/
theorem earlier_use (d : Faithful D) (e : Faithful E) {m : M} {n : N}
    {q a : Bool} (first : D q m = a) (other : E q n = a) : Matched D E m n := by
  have eq := first.trans other.symm
  rw [service_form d, service_form e] at eq
  exact (orientation_matched d e _ _).mpr (by cases q <;> simpa using eq)

/-- The literal two old gates propagate an unasked-for response. -/
theorem from_backup (d : Faithful D) (e : Faithful E) (w : Reversible W)
    (h : Survives D W U) {m : M} {n : N} {q a : Bool}
    (first : D q m = a) (other : E q n = a) (s x b : Bool) :
    D (E b n) (U s x m) = W s b :=
  (cascade d e w h (earlier_use d e first other) s x b).1

/-- Any motion shared by both services cancels. -/
theorem differential (d : Faithful D) (e : Faithful E) (w : Reversible W)
    (h : Survives D W U) {V : Update N} {T : Pulse} (t : Reversible T)
    (k : Survives E T V) {m : M} {n : N} (eq : Matched D E m n)
    (s x y q : Bool) : D (E q (V s x n)) (U s y m) = W s (T s q) := by
  have em := (orientation_matched d e _ _).mp eq
  rw [pulse_form w s (T s q), pulse_form t s q]
  simp only [service_form d, service_form e, (forced_update d w).mp h,
    (forced_update e t).mp k, em]
  cases q <;> cases orientation E n <;> cases T s false <;> cases W s false <;> decide

theorem effect_iff (w : Reversible W) {T : Pulse} (t : Reversible T) (q : Bool) :
    W false (T false q) ≠ W true (T true q) ↔
    ((Nontrivial W ∧ ¬ Nontrivial T) ∨ (¬ Nontrivial W ∧ Nontrivial T)) := by
  have one : ∀ (V : Pulse), Reversible V →
      (Nontrivial V ↔ V false false ≠ V true false) :=
    fun _ v => ⟨fun h => separated v h false,fun h => ⟨false,h⟩⟩
  rw [one W w, one T t, pulse_form w false (T false q), pulse_form w true (T true q),
      pulse_form t false q, pulse_form t true q]
  cases q <;> cases W false false <;> cases W true false <;>
    cases T false false <;> cases T true false <;> decide

/-- A service could be accurate on every old obligation and still
    conceal both alternatives by making the same move on the two sides. -/
theorem differential_criterion (d : Faithful D) (e : Faithful E) (w : Reversible W)
    (h : Survives D W U) {V : Update N} {T : Pulse} (t : Reversible T)
    (k : Survives E T V) {m : M} {n : N} (eq : Matched D E m n)
    (x y x' y' q : Bool) :
    D (E q (V false x n)) (U false y m) ≠ D (E q (V true x' n)) (U true y' m) ↔
    ((Nontrivial W ∧ ¬ Nontrivial T) ∨ (¬ Nontrivial W ∧ Nontrivial T)) := by
  rw [differential d e w h t k eq, differential d e w h t k eq]
  exact effect_iff w t q

end SecondObserver

