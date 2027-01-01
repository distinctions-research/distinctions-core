module

public import Std

@[expose] public section

/-!
Observer equivalence, deterministic dynamics, and exact minimal updates.

Sources: v4 §§1–3 and 6–7, addendum §§5–6, Boolean intervals §8.
All finite hypotheses are explicit enumerations. Predicates denote sets.
-/

namespace Distinctions.Observers

variable {X Y Z Q O I J U : Type}

/-- Use a decoder only on attained codes, including when the domain is empty. -/
def Image (q : X → Q) := {c : Q // ∃ x, q x = c}

def encode (q : X → Q) (x : X) : Image q := ⟨q x, x, rfl⟩

def Retains (q : X → Q) (f : X → O) : Prop :=
  ∀ x y, q x = q y → f x = f y

def Factors (q : X → Q) (f : X → O) : Prop :=
  ∃ d : Image q → O, ∀ x, d (encode q x) = f x

/-- v4 §1. A deterministic statistic factors precisely when it is constant on fibers. -/
theorem factor_iff (q : X → Q) (f : X → O) : Factors q f ↔ Retains q f := by
  constructor
  · rintro ⟨d, hd⟩ x y hxy
    have e : encode q x = encode q y := Subtype.ext hxy
    exact (hd x).symm.trans ((congrArg d e).trans (hd y))
  · intro h
    refine ⟨fun c => f (Classical.choose c.property), ?_⟩
    intro x
    exact h _ x (Classical.choose_spec (encode q x).property)

/-- The tuple of tests is the coarsest code from which all tests can be read. -/
theorem tuple_iff (q : X → Q) (f : I → X → O) :
    Factors q (fun x i => f i x) ↔ ∀ i, Factors q (f i) := by
  constructor
  · intro h i
    apply (factor_iff _ _).mpr
    exact fun x y e => congrFun ((factor_iff _ _).mp h x y e) i
  · intro h
    apply (factor_iff _ _).mpr
    exact fun x y e => funext (fun i => (factor_iff _ _).mp (h i) x y e)

/-- v4 §2. Exact one-way messages refine the partition into equal rows. -/
theorem oneWay_iff (R : X → Y → Bool) (q : X → Q) :
    (∃ d : Image q → Y → Bool, ∀ x y, d (encode q x) y = R x y) ↔
    Retains q R := by
  rw [← factor_iff]
  constructor
  · rintro ⟨d,h⟩
    exact ⟨d, fun x => funext (h x)⟩
  · rintro ⟨d,h⟩
    exact ⟨d, fun x y => congrFun (h x) y⟩

/-- Replacement on two disjoint blocks suffices for replacement on their union. -/
theorem rows_compose (R : X → Y → Z → Bool) (a : X → I) (b : Y → J)
    (ha : Retains a R) (hb : Retains b (fun y x z => R x y z)) :
    Factors (fun p : X × Y => (a p.1, b p.2)) (fun p => R p.1 p.2) := by
  apply (factor_iff _ _).mpr
  intro p q e
  have ex : a p.1 = a q.1 := congrArg Prod.fst e
  have ey : b p.2 = b q.2 := congrArg Prod.snd e
  exact (congrFun (ha _ _ ex) p.2).trans (congrFun (hb _ _ ey) q.1)

/-- A sufficient attribute family meets every list of decision-separating attributes. -/
theorem discernibility_iff (f : I → X → O) (label : X → Y) (keep : I → Prop) :
    Retains (fun x (i : {i // keep i}) => f i.val x) label ↔
    ∀ x y, label x ≠ label y → ∃ i, keep i ∧ f i x ≠ f i y := by
  classical
  constructor
  · intro h x y hxy
    apply Classical.byContradiction
    intro hnone
    apply hxy
    apply h
    funext i
    exact Classical.byContradiction (fun e => hnone ⟨i.val, i.property, e⟩)
  · intro h x y hx
    apply Classical.byContradiction
    intro e
    obtain ⟨i, hi, ne⟩ := h x y e
    exact ne (congrFun hx ⟨i,hi⟩)

section Dynamics

def run (step : U → X → X) (x : X) : List U → X
  | [] => x
  | a :: w => run step (step a x) w

def future (step : U → X → X) (obs : X → O) (x : X) (w : List U) : O :=
  obs (run step x w)

def Stable (step : U → X → X) (obs : X → O) (q : X → Q) : Prop :=
  Retains q obs ∧ ∀ a, Retains q (fun x => q (step a x))

/-- A stable code has a decoder and a transition table on its attained image. -/
theorem stable_iff (step : U → X → X) (obs : X → O) (q : X → Q) :
    Stable step obs q ↔
    Factors q obs ∧
      ∃ next : U → Image q → Image q, ∀ a x, next a (encode q x) = encode q (step a x) := by
  constructor
  · rintro ⟨hd, ht⟩
    refine ⟨(factor_iff _ _).mpr hd, ?_⟩
    refine ⟨fun a c => encode q (step a (Classical.choose c.property)), ?_⟩
    intro a x
    apply Subtype.ext
    exact ht a _ x (Classical.choose_spec (encode q x).property)
  · rintro ⟨hd, next, hn⟩
    refine ⟨(factor_iff _ _).mp hd, ?_⟩
    intro a x y e
    have hcode : encode q x = encode q y := Subtype.ext e
    have h := (hn a x).symm.trans ((congrArg (next a) hcode).trans (hn a y))
    exact congrArg (fun c : Image q => c.val) h

/-- Future equality is itself stable. -/
theorem future_stable (step : U → X → X) (obs : X → O) :
    Stable step obs (future step obs) := by
  constructor
  · exact fun _ _ h => congrFun h []
  · intro a x y h
    funext w
    exact congrFun h (a :: w)

/-- Induction on commands proves coarseness, without a finiteness restriction. -/
theorem future_coarsest {step : U → X → X} {obs : X → O} {q : X → Q}
    (h : Stable step obs q) : Factors q (future step obs) := by
  apply (factor_iff _ _).mpr
  intro x y e
  funext w
  induction w generalizing x y with
  | nil => exact h.1 x y e
  | cons a w ih => exact ih (step a x) (step a y) (h.2 a x y e)

/-- If the next retained feature differs, it is a necessary split for any
stable code that already respects the old features. -/
theorem needed_split {step : U → X → X} {obs : X → O} {q : X → Q}
    {b : X → Y} (h : Stable step obs q) (hb : Retains q b)
    (a : U) (x y : X) (ne : b (step a x) ≠ b (step a y)) : q x ≠ q y :=
  fun eq => ne (hb _ _ (h.2 a _ _ eq))

/-- v4 §7. Only the two relevant fields constrain this family of registers. -/
def compact (a b : X → Bool) (x : X) := (a x, a x && b x)

theorem compact_exact (step : Unit → X → X) (a b : X → Bool)
    (first : ∀ x, a (step () x) = (a x && b x))
    (sticky : ∀ x, a (step () x) = true → b (step () x) = true) :
    Stable step a (compact a b) ∧ Retains (future step a) (compact a b) := by
  have update : ∀ x, compact a b (step () x) =
      ((compact a b x).2, (compact a b x).2) := by
    intro x
    have r : (a (step () x) && b (step () x)) = a (step () x) := by
      cases e : a (step () x) with
      | false => rfl
      | true => rw [sticky x e]; rfl
    unfold compact
    rw [r, first]
  constructor
  · constructor
    · exact fun _ _ e => congrArg Prod.fst e
    · intro u x y h
      cases u
      change compact a b (step () x) = compact a b (step () y)
      rw [update, update, h]
  · intro x y h
    have e : a (step () x) = a (step () y) := congrFun h [()]
    rw [first, first] at e
    have f : a x = a y := congrFun h []
    exact Prod.ext f e

end Dynamics


/-- A presentation by a finite list. Repetitions do not affect the notion. -/
def Listed (A : Type) : Prop := ∃ xs : List A, ∀ x, x ∈ xs

/-- A cardinality upper bound, stated without a choice of decidable equality. -/
def Fits (n : Nat) (g : X → Prop) : Prop :=
  ∃ xs : List X, xs.length ≤ n ∧ ∀ x, g x → x ∈ xs

theorem nodup_le_of_inclusion {xs ys : List X} (nd : xs.Nodup)
    (inc : ∀ x, x ∈ xs → x ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp nd
    have m := inc a (by simp)
    have sub : ∀ x, x ∈ l → x ∈ ys.erase a := by
      intro x hx
      have ne : x ≠ a := fun e => ha (e ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (inc x (by simp [hx]))
    have h := ih hl sub
    rw [List.length_erase_of_mem m] at h
    have p : ys.length > 0 := List.length_pos_of_mem m
    simp only [List.length_cons]
    omega

theorem fin_mem {n : Nat} (x : Fin n) : x ∈ List.finRange n := by
  have h : x.val < (List.finRange n).length := by simp
  apply List.mem_iff_getElem.mpr
  refine ⟨x.val, h, ?_⟩
  rw [List.getElem_finRange]
  exact Fin.ext rfl

theorem fin_nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj h
  rw [List.getElem_finRange,List.getElem_finRange]
  exact fun e => Nat.ne_of_lt h (congrArg Fin.val e)

theorem mapped_nodup {xs : List X} (h : xs.Nodup) (f : X → Y)
    (hf : ∀ a b, a ∈ xs → b ∈ xs → f a = f b → a = b) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij eq
    have ne := (List.pairwise_iff_getElem.mp h) i j hi hj hij
    exact ne (hf _ _ (List.getElem_mem hi) (List.getElem_mem hj) eq))

/-- v4 §§1–2. Exactly n available messages suffice iff the attained rows
have a covering list of length at most n, assuming one input is possible.
For b bits take n = 2^b. -/
theorem message_bound (f : X → Y) (x₀ : X) (n : Nat) :
    (∃ q : X → Fin n, Factors q f) ↔ Fits n (fun y => ∃ x, f x = y) := by
  classical
  constructor
  · rintro ⟨q, hq⟩
    let choose : Fin n → X := fun j =>
      if h : ∃ x, q x = j then Classical.choose h else x₀
    refine ⟨(List.finRange n).map (fun i => f (choose i)), by simp, ?_⟩
    rintro _ ⟨x,rfl⟩
    apply List.mem_map.mpr
    refine ⟨q x, fin_mem _, (factor_iff _ _).mp hq _ _ ?_⟩
    have he : ∃ y, q y = q x := ⟨_,rfl⟩
    simp only [choose, dite_eq_left he]
    exact Classical.choose_spec he
  · rintro ⟨xs, hn, hh⟩
    have he : ∀ x, ∃ i : Fin xs.length, xs.get i = f x :=
      fun x => List.mem_iff_get.mp (hh _ ⟨x,rfl⟩)
    let pos := fun x => Classical.choose (he x)
    refine ⟨fun x => ⟨(pos x).val, Nat.lt_of_lt_of_le (pos x).isLt hn⟩, ?_⟩
    apply (factor_iff _ _).mpr
    intro x y e
    have eq : pos x = pos y := Fin.ext (congrArg (@Fin.val n) e)
    exact (Classical.choose_spec (he x)).symm.trans
      ((congrArg xs.get eq).trans (Classical.choose_spec (he y)))

section Orders

/-- A relation is read from better to worse. -/
structure Strict (r : X → X → Prop) : Prop where
  irrefl : ∀ x, ¬ r x x
  trans : ∀ {a b c}, r a b → r b c → r a c

def Minimal (r : X → X → Prop) (g : X → Prop) (x : X) :=
  g x ∧ ∀ t, r t x → ¬ g t

def Survives (r : X → X → Prop) (p : X → Y) (g : Y → Prop) (v : Y) :=
  ∃ z, p z = v ∧ Minimal r (fun u => g (p u)) z

def Agrees (r : X → X → Prop) (s : Y → Y → Prop) (p : X → Y) (g : Y → Prop) :=
  ∀ v, Survives r p g v ↔ Minimal s g v

def Exact (r : X → X → Prop) (s : Y → Y → Prop) (p : X → Y) :=
  ∀ g, Agrees r s p g

def Covers (r : X → X → Prop) (s : Y → Y → Prop) (p : X → Y) :=
  ∀ z w, s w (p z) → ∃ t, r t z ∧ p t = w

def Attains (r : X → X → Prop) (s : Y → Y → Prop) (p : X → Y) :=
  ∀ v, ∃ z, p z = v ∧ ∀ w, (∃ t, r t z ∧ p t = w) ↔ s w v

def FiberMin (r : X → X → Prop) (p : X → Y) (v : Y) :=
  Minimal r (fun z => p z = v)

variable {r : X → X → Prop} {s : Y → Y → Prop} {p : X → Y}

theorem list_minimal (hr : Strict r) (l : List X) (g : X → Prop)
    (ex : ∃ z, z ∈ l ∧ g z) :
    ∃ z, z ∈ l ∧ g z ∧ ∀ t, t ∈ l → r t z → ¬ g t := by
  classical
  induction l with
  | nil => simp at ex
  | cons a l ih =>
    by_cases ne : ∃ z, z ∈ l ∧ g z
    · obtain ⟨z, hz, gz, minz⟩ := ih ne
      by_cases ha : r a z ∧ g a
      · refine ⟨a, by simp, ha.2, ?_⟩
        intro t ht ht' gt
        rcases List.mem_cons.mp ht with rfl | m
        · exact hr.irrefl _ ht'
        · exact minz t m (hr.trans ht' ha.1) gt
      · refine ⟨z, by simp [hz], gz, ?_⟩
        intro t ht ht' gt
        rcases List.mem_cons.mp ht with rfl | m
        · exact ha ⟨ht',gt⟩
        · exact minz t m ht' gt
    · obtain ⟨z,hz,gz⟩ := ex
      rcases List.mem_cons.mp hz with rfl | m
      · refine ⟨z, by simp, gz, ?_⟩
        intro t ht ht' gt
        rcases List.mem_cons.mp ht with rfl | lt
        · exact hr.irrefl _ ht'
        · exact ne ⟨_,lt,gt⟩
      · exact False.elim (ne ⟨_,m,gz⟩)

/-- Descent to a minimal element of an arbitrary nonempty fiber. -/
theorem descend (fin : Listed X) (hr : Strict r) (g : X → Prop)
    {z : X} (gz : g z) :
    ∃ u, (u = z ∨ r u z) ∧ Minimal r g u := by
  obtain ⟨l,all⟩ := fin
  obtain ⟨u,_,⟨hu,gu⟩,minu⟩ :=
    list_minimal hr l (fun t => (t = z ∨ r t z) ∧ g t) ⟨z,all z,Or.inl rfl,gz⟩
  refine ⟨u,hu,gu,?_⟩
  intro t htu gt
  apply minu t (all t) htu
  refine ⟨Or.inr ?_,gt⟩
  rcases hu with rfl | lt
  · exact htu
  · exact hr.trans htu lt

/-- Pair agreement at a single start already forces coverage there. -/
theorem pair_covers (fin : Listed X) (hr : Strict r) (hs : Strict s)
    (pairs : ∀ v w, v ≠ w → Agrees r s p (fun y => y = v ∨ y = w)) :
    Covers r s p := by
  intro z w lt
  obtain ⟨u,huz,hu⟩ := descend fin hr (fun t => p t = p z) (z := z) rfl
  apply Classical.byContradiction
  intro missing
  have sub : Survives r p (fun y => y = p z ∨ y = w) (p z) := by
    refine ⟨u,hu.1,Or.inl hu.1,?_⟩
    intro t htu goal
    rcases goal with g | g
    · exact hu.2 t htu g
    · apply missing
      refine ⟨t,?_,g⟩
      rcases huz with rfl | l
      · exact htu
      · exact hr.trans htu l
  have ne : p z ≠ w := fun h => hs.irrefl w (h ▸ lt)
  exact ((pairs (p z) w ne _).mp sub).2 w lt (Or.inr rfl)

theorem covers_sound (cov : Covers r s p) {g : Y → Prop} {v : Y}
    (h : Survives r p g v) : Minimal s g v := by
  obtain ⟨z,rfl,hz,hm⟩ := h
  refine ⟨hz,?_⟩
  intro w hw gw
  obtain ⟨t,ht,rfl⟩ := cov z w hw
  exact hm t ht gw

theorem attains_complete (att : Attains r s p) {g : Y → Prop} {v : Y}
    (h : Minimal s g v) : Survives r p g v := by
  obtain ⟨z,zv,m⟩ := att v
  refine ⟨z,zv,by change g (p z); rw [zv]; exact h.1,?_⟩
  intro t ht
  exact h.2 _ ((m _).mp ⟨t,ht,rfl⟩)

/-- T6 (v4 and addendum §5). Exactness itself forces surjectivity.
Only the detailed domain needs to have a finite presentation. -/
theorem t6 (fin : Listed X) (hr : Strict r) (hs : Strict s) :
    Exact r s p ↔ Covers r s p ∧ Attains r s p := by
  constructor
  · intro h
    have cov := pair_covers fin hr hs (p := p) (fun _ _ _ => h _)
    refine ⟨cov, ?_⟩
    intro v
    let g := fun w => ¬ s w v
    have hv : Minimal s g v := ⟨hs.irrefl _, fun _ hw nw => nw hw⟩
    obtain ⟨z,e,_,hz⟩ := (h g v).mpr hv
    refine ⟨z,e,?_⟩
    intro w
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact Classical.byContradiction (hz t ht)
    · intro hw
      exact cov z w (e.symm ▸ hw)
  · rintro ⟨cov,att⟩ g v
    exact ⟨covers_sound cov,attains_complete att⟩

/-- v4 §3. Exact maps compose pointwise. -/
theorem exact_compose {t : Z → Z → Prop} {q : Y → Z} (hp : Exact r s p)
    (hq : Exact s t q) : Exact r t (q ∘ p) := by
  intro g w
  rw [← hq g w]
  constructor
  · rintro ⟨x,hx,m⟩
    exact ⟨p x,hx,(hp (fun y => g (q y)) _).mp ⟨x,rfl,m⟩⟩
  · rintro ⟨y,hy,m⟩
    obtain ⟨x,ex,hx⟩ := (hp (fun z => g (q z)) y).mpr m
    exact ⟨x,(congrArg q ex).trans hy,hx⟩


/-- A lift's extra rival is reachable below it and does not precede the target. -/
def Rival (r : X → X → Prop) (s : Y → Y → Prop) (p : X → Y)
    (v : Y) (z : X) (w : Y) : Prop :=
  w ≠ v ∧ ¬s w v ∧ ∃ t, r t z ∧ p t = w

def Hits (r : X → X → Prop) (s : Y → Y → Prop) (p : X → Y)
    (v : Y) (b : Y → Prop) : Prop :=
  ∀ z, FiberMin r p v z → ∃ w, b w ∧ Rival r s p v z w

/-- Boolean intervals §8. A minimal abstract option is lost precisely when
the goal hits all extra-rival sets of its minimal lifts. -/
theorem loss_iff_hits {g : Y → Prop} {v : Y} (h : Minimal s g v) :
    ¬Survives r p g v ↔ Hits r s p v g := by
  constructor
  · intro miss z hz
    apply Classical.byContradiction
    intro no
    apply miss
    refine ⟨z,hz.1,?_,?_⟩
    · change g (p z)
      rw [hz.1]
      exact h.1
    intro t ht gt
    exact no ⟨p t,gt,hz.2 t ht,fun lt => h.2 _ lt gt,t,ht,rfl⟩
  · rintro hit ⟨z,e,gm,hm⟩
    have fm : FiberMin r p v z := by
      refine ⟨e,?_⟩
      intro t ht et
      apply hm t ht
      change g (p t)
      rw [show p t = v from et]
      exact h.1
    obtain ⟨w,gw,_,_,t,ht,et⟩ := hit z fm
    exact hm t ht (show g (p t) from et.symm ▸ gw)

/-- Exact threshold formulation including the case where no transversal exists. -/
theorem loss_at_most_iff (hs : Strict s) (v : Y) (m : Nat) :
    (∃ g, Fits (m+1) g ∧ Minimal s g v ∧ ¬Survives r p g v) ↔
    (∃ b, Fits m b ∧ Hits r s p v b) := by
  classical
  constructor
  · rintro ⟨g,⟨l,len,all⟩,hv,loss⟩
    have h := (loss_iff_hits hv).mp loss
    refine ⟨fun y => g y ∧ y ≠ v, ⟨l.erase v, ?_, ?_⟩, ?_⟩
    · rw [List.length_erase_of_mem (all v hv.1)]
      omega
    · rintro y ⟨gy,ne⟩
      exact (List.mem_erase_of_ne ne).mpr (all _ gy)
    · intro z hz
      obtain ⟨y,gy,riv⟩ := h z hz
      exact ⟨y,⟨gy,riv.1⟩,riv⟩
  · rintro ⟨b,⟨l,len,all⟩,hits⟩
    let g := fun y => y = v ∨ (b y ∧ ¬ s y v)
    have hv : Minimal s g v := by
      refine ⟨Or.inl rfl,?_⟩
      rintro y lt (rfl | hb)
      · exact hs.irrefl _ lt
      · exact hb.2 lt
    refine ⟨g,⟨v::l,by simpa using len,?_⟩,hv,(loss_iff_hits hv).mpr ?_⟩
    · rintro y (e | hb)
      · exact List.mem_cons.mpr (Or.inl e)
      · exact List.mem_cons.mpr (Or.inr (all _ hb.1))
    · intro z hz
      obtain ⟨y,by',riv⟩ := hits z hz
      exact ⟨y,Or.inr ⟨by',riv.2.1⟩,riv⟩

/-- One representative from each minimal lift's rival set gives a small test. -/
theorem shrink_loss (hs : Strict s) {v : Y} {m : Nat}
    (bound : Fits m (FiberMin r p v)) {g : Y → Prop} (hv : Minimal s g v)
    (lost : ¬Survives r p g v) :
    ∃ g', Fits (m+1) g' ∧ Minimal s g' v ∧ ¬Survives r p g' v := by
  classical
  obtain ⟨l,len,all⟩ := bound
  have h := (loss_iff_hits hv).mp lost
  let choose : X → Y := fun z =>
    if hz : FiberMin r p v z then Classical.choose (h z hz) else v
  apply (loss_at_most_iff hs v m).mpr
  refine ⟨fun y => y ∈ l.map choose, ⟨l.map choose,by simpa using len,fun _ e => e⟩,?_⟩
  intro z hz
  refine ⟨choose z,List.mem_map.mpr ⟨z,all z hz,rfl⟩,?_⟩
  simp only [choose,dite_eq_left hz]
  exact (Classical.choose_spec (h z hz)).2

/-- Addendum §6. Goals on at most m+1 labels suffice with at most m minimal
elements in every fiber. -/
theorem goal_size (fin : Listed X) (hr : Strict r) (hs : Strict s)
    {m : Nat} (pos : 1 ≤ m) (bound : ∀ v, Fits m (FiberMin r p v)) :
    Exact r s p ↔ ∀ g, Fits (m+1) g → Agrees r s p g := by
  constructor
  · exact fun h g _ => h g
  intro tests
  have cov : Covers r s p := by
    apply pair_covers fin hr hs
    intro v w _
    apply tests
    refine ⟨[v,w],?_,?_⟩
    · simp [pos]
    · rintro y (rfl | rfl) <;> simp
  intro g v
  refine ⟨covers_sound cov,?_⟩
  intro hv
  apply Classical.byContradiction
  intro lost
  obtain ⟨g',sz,mn,no⟩ := shrink_loss hs (bound v) hv lost
  exact no ((tests _ sz _).mpr mn)

/- The addendum's cospan example, for an arbitrary nonempty rival type. -/
namespace Sharp

inductive Detail (A : Type)
  | start
  | rival (i : A)
  | lift (i : A)

inductive Label (A : Type)
  | start
  | rival (i : A)
  | target

def collapse : Detail I → Label I
  | .start => .start
  | .rival i => .rival i
  | .lift _ => .target

def fine (x y : Detail I) :=
  (x = .start ∧ y ≠ .start) ∨ ∃ i, x = .rival i ∧ y = .lift i

def coarse (x y : Label I) := x = .start ∧ y ≠ .start

theorem fine_strict : Strict (@fine I) := by
  constructor
  · intro x
    cases x <;> simp [fine]
  · rintro a b c (⟨ea,nb⟩ | ⟨i,rfl,rfl⟩) (⟨eb,nc⟩ | ⟨j,ej,rfl⟩)
    · exact False.elim (nb eb)
    · exact Or.inl ⟨ea,by simp⟩
    · cases eb
    · cases ej

theorem coarse_strict : Strict (@coarse I) := by
  constructor
  · exact fun _ h => h.2 h.1
  · exact fun f g => False.elim (f.2 g.1)

theorem onto (i₀ : I) : Function.Surjective (@collapse I) := by
  intro y
  cases y with
  | start => exact ⟨.start,rfl⟩
  | rival i => exact ⟨.rival i,rfl⟩
  | target => exact ⟨.lift i₀,rfl⟩

theorem sharp_covers : Covers (@fine I) coarse collapse := by
  intro z w h
  obtain ⟨rfl,hz⟩ := h
  exact ⟨.start, Or.inl ⟨rfl,fun e => hz (by rw [e]; rfl)⟩, rfl⟩

theorem target_iff (g : Label I → Prop) :
    Survives fine collapse g .target ↔
      g .target ∧ ¬g .start ∧ ∃ i, ¬ g (.rival i) := by
  constructor
  · rintro ⟨z,e,hz,mz⟩
    cases z with
    | start => cases e
    | rival => cases e
    | lift i =>
      refine ⟨hz,mz .start (Or.inl ⟨rfl,by simp⟩),i,?_⟩
      exact mz (.rival i) (Or.inr ⟨i,rfl,rfl⟩)
  · rintro ⟨ht,ns,i,ni⟩
    refine ⟨.lift i,rfl,ht,?_⟩
    rintro t (⟨rfl,_⟩ | ⟨j,rfl,e⟩)
    · exact ns
    · cases e
      exact ni

theorem agrees_iff (g : Label I → Prop) :
    Agrees fine coarse collapse g ↔
      (g .target → ¬g .start → ∃ i, ¬g (.rival i)) := by
  constructor
  · intro agree ht ns
    have h : Minimal coarse g .target := by
      refine ⟨ht,?_⟩
      rintro y ⟨rfl,_⟩
      exact ns
    exact ((target_iff g).mp ((agree _).mpr h)).2.2
  intro miss v
  refine ⟨covers_sound sharp_covers,?_⟩
  intro hv
  cases v with
  | start =>
    refine ⟨.start,rfl,hv.1,?_⟩
    intro t ht
    simp [fine] at ht
  | rival i =>
    refine ⟨.rival i,rfl,hv.1,?_⟩
    intro t ht
    have e : t = .start := by simpa [fine] using ht
    rw [e]
    exact hv.2 .start ⟨rfl,by simp⟩
  | target =>
    have ns := hv.2 .start ⟨rfl,by simp⟩
    exact (target_iff g).mpr ⟨hv.1,ns,miss hv.1 ns⟩

/-- Every size m ≥ 1 occurs. The detailed and abstract orders are strict
and p is onto by the preceding lemmas. -/
theorem sharp (m : Nat) (pos : 0 < m) :
    (∀ v : Label (Fin m), Fits m (FiberMin fine collapse v)) ∧
    (∀ g : Label (Fin m) → Prop, Fits m g → Agrees fine coarse collapse g) ∧
    (∃ g : Label (Fin m) → Prop, Fits (m+1) g ∧ ¬Agrees fine coarse collapse g) := by
  let inds := List.finRange m
  constructor
  · intro v
    cases v with
    | start =>
      refine ⟨[.start],by simpa,?_⟩
      intro z h
      have e := h.1
      cases z <;> simp [collapse] at e ⊢
    | rival i =>
      refine ⟨[.rival i],by simpa,?_⟩
      intro z h
      have e := h.1
      cases z <;> simp [collapse] at e ⊢
      exact e
    | target =>
      refine ⟨inds.map Detail.lift, by simp [inds], ?_⟩
      intro z h
      have e := h.1
      cases z with
      | start => cases e
      | rival => cases e
      | lift i => exact List.mem_map.mpr ⟨i,fin_mem i,rfl⟩
  let goals : List (Label (Fin m)) := .target :: inds.map Label.rival
  have len : goals.length = m+1 := by simp [goals,inds]
  constructor
  · rintro g ⟨xs,hxs,sub⟩
    apply (agrees_iff g).mpr
    intro ht _
    apply Classical.byContradiction
    intro none
    have nd : goals.Nodup := by
      apply List.nodup_cons.mpr
      refine ⟨by simp, mapped_nodup (fin_nodup m) _ ?_⟩
      intro a b _ _ eq
      cases eq
      rfl
    have h : goals.length ≤ xs.length := by
      apply nodup_le_of_inclusion nd
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact sub _ ht
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
      exact sub _ (Classical.byContradiction (fun n => none ⟨i,n⟩))
    omega
  · refine ⟨fun y => y ∈ goals,⟨goals,Nat.le_of_eq len,fun _ h => h⟩,?_⟩
    intro yes
    have ns : Label.start ∉ goals := by simp [goals]
    obtain ⟨i,h⟩ := (agrees_iff _).mp yes (by simp [goals]) ns
    exact h (List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨i,fin_mem i,rfl⟩)))

end Sharp

end Orders


section Sequences

/-- Reachability from a nondeterministic set of current states. -/
def update (r : X → X → X → Prop) (A : X → Prop) (g : X → Prop) (y : X) :=
  ∃ x, A x ∧ Minimal (r x) g y

def project (p : X → Y) (g : X → Prop) (v : Y) :=
  ∃ x, p x = v ∧ g x

def evolve (r : X → X → X → Prop) (A : X → Prop) :
    List (X → Prop) → X → Prop
  | [] => A
  | g :: gs => evolve r (update r A g) gs

/-- v4 §3. Successive set-valued updates commute with exact projections. -/
theorem project_evolve {r : X → X → X → Prop} {s : Y → Y → Y → Prop}
    {p : X → Y} (h : ∀ x, Exact (r x) (s (p x)) p)
    (gs : List (Y → Prop)) (A : X → Prop) :
    project p (evolve r A (gs.map (fun g x => g (p x)))) =
      evolve s (project p A) gs := by
  induction gs generalizing A with
  | nil => rfl
  | cons g gs ih =>
    have step : project p (update r A (fun x => g (p x))) = update s (project p A) g := by
      funext v
      apply propext
      constructor
      · rintro ⟨z,e,x,ax,m⟩
        exact ⟨p x,⟨x,rfl,ax⟩,(h x g v).mp ⟨z,e,m⟩⟩
      · rintro ⟨_,⟨x,rfl,ax⟩,m⟩
        obtain ⟨z,e,mz⟩ := (h x g v).mpr m
        exact ⟨z,e,x,ax,mz⟩
    simp only [List.map_cons,evolve,ih,step]

end Sequences

/-- Complete enumeration of a finite product. -/
theorem listed_prod (hx : Listed X) (hy : Listed Y) : Listed (X × Y) := by
  obtain ⟨xs,ax⟩ := hx
  obtain ⟨ys,ay⟩ := hy
  refine ⟨xs.flatMap (fun x => ys.map (fun y => (x,y))), ?_⟩
  rintro ⟨x,y⟩
  exact List.mem_flatMap.mpr ⟨x,ax x,List.mem_map.mpr ⟨y,ay y,rfl⟩⟩

/-- Enumerate Boolean functions by assigning every coordinate in a list.
The construction also works for repeated names. -/
theorem listed_bits (hi : Listed I) : Listed (I → Bool) := by
  classical
  obtain ⟨l,all⟩ := hi
  have gen : ∃ fs : List (I → Bool),
      ∀ f : I → Bool, ∃ g, g ∈ fs ∧ ∀ i, i ∈ l → g i = f i := by
    clear all
    induction l with
    | nil => exact ⟨[fun _ => false],fun _ => ⟨_,List.mem_cons_self,by simp⟩⟩
    | cons a l ih =>
      obtain ⟨fs,hfs⟩ := ih
      let upd := fun (b : Bool) (g : I → Bool) j => if j = a then b else g j
      refine ⟨fs.map (upd false) ++ fs.map (upd true), ?_⟩
      intro f
      obtain ⟨g,m,eq⟩ := hfs f
      refine ⟨upd (f a) g,?_,?_⟩
      · apply List.mem_append.mpr
        cases f a
        · exact Or.inl (List.mem_map.mpr ⟨_,m,rfl⟩)
        · exact Or.inr (List.mem_map.mpr ⟨_,m,rfl⟩)
      · intro i hi
        by_cases e : i = a
        · simp [upd,e]
        · exact (ite_eq_right e).trans (eq i ((List.mem_cons.mp hi).resolve_left e))
  obtain ⟨fs,hfs⟩ := gen
  refine ⟨fs,?_⟩
  intro f
  obtain ⟨g,m,hg⟩ := hfs f
  rw [← funext (fun i => hg i (all i))]
  exact m

end Distinctions.Observers

