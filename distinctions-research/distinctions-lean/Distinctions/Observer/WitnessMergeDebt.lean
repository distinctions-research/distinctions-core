module

public import Std

@[expose] public section

/-!
# Serving merged streams from a shared summary

A profile records how many A jobs precede a cut. The second coordinate is
the cut minus the first. At most one of the two coordinates rises per tick.
The summary hypothesis keeps the *same* path of visible milestones. The
compression proof needs only that each rounded pair lies on this path.
-/
namespace Distinctions.Observer.WitnessMerge.Debt

abbrev Profile := Nat → Nat

structure Path (x : Profile) : Prop where
  bound : ∀ t, x t ≤ t
  ordered : ∀ {s t}, s ≤ t → x s ≤ x t ∧ x t ≤ x s + (t-s)

/-- The B coordinate is monotone, too. -/
theorem other {x : Profile} (hx : Path x) {s t : Nat} (h : s ≤ t) :
    s - x s ≤ t - x t := by
  have := hx.ordered h
  omega

def loss (x y : Profile) (t s : Nat) : Nat :=
  min s t - min (x t) (y s) - min (t-x t) (s-y s)

def gap (a b : Nat) : Nat := a-b+(b-a)

theorem atCut {x y : Profile} (hx : Path x) (hy : Path y) (t : Nat) :
    loss x y t t = gap (x t) (y t) := by
  have := hx.bound t
  have := hy.bound t
  unfold loss gap
  omega

theorem peak {x y : Profile} (hx : Path x) (hy : Path y) (t s : Nat) :
    loss x y t s ≤ loss x y t t := by
  have := hx.bound t
  have := hy.bound t
  have := hy.bound s
  unfold loss
  rcases Nat.le_total s t with h | h
  · have := hy.ordered h
    omega
  · have := hy.ordered h
    omega

theorem testAllCuts {x y : Profile} (hx : Path x) (hy : Path y) (n g : Nat) :
    (∀ t ≤ n, ∀ s ≤ n, loss x y t s ≤ g) ↔
      (∀ t ≤ n, gap (x t) (y t) ≤ g) := by
  constructor
  · intro h t ht
    rw [← atCut hx hy t]
    exact h t ht t ht
  · intro h t ht s _
    exact Nat.le_trans (peak hx hy t s) (by rw [atCut hx hy]; exact h t ht)

/-- A path z certifies the visible milestone order for x through cut n. -/
def Visible (q n : Nat) (z x : Profile) : Prop :=
  ∀ t ≤ n, ∃ i, z i = x t / q ∧ i - z i = (t - x t) / q

theorem divWindow {a b q : Nat} (hq : 0 < q) (h : a/q ≤ b/q) : a < b+q := by
  have c := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_of_le h)
  rw [Nat.succ_mul, Nat.mul_comm (b/q)] at c
  have := Nat.mul_div_le b q
  omega

theorem width {x y z : Profile} {n g : Nat} (hz : Path z)
    (hx : Path x) (hy : Path y)
    (u : Visible (2*g+1) n z x) (v : Visible (2*g+1) n z y) (t : Nat) (ht : t ≤ n) :
    gap (x t) (y t) ≤ 2*g := by
  obtain ⟨i, ai, bi⟩ := u t ht
  obtain ⟨j, aj, bj⟩ := v t ht
  have := hx.bound t
  have := hy.bound t
  have hq : 0 < 2*g+1 := by omega
  unfold gap
  rcases Nat.le_total i j with h | h
  · have a := (hz.ordered h).1
    have b := other hz h
    rw [ai,aj] at a
    rw [bi,bj] at b
    have := divWindow hq a
    have := divWindow hq b
    omega
  · have a := (hz.ordered h).1
    have b := other hz h
    rw [ai,aj] at a
    rw [bi,bj] at b
    have := divWindow hq a
    have := divWindow hq b
    omega

def middle (lo hi : Profile) : Profile := fun t => (lo t + hi t)/2

theorem middlePath {x y : Profile} (hx : Path x) (hy : Path y) :
    Path (middle x y) := by
  constructor
  · intro t
    have := hx.bound t
    have := hy.bound t
    unfold middle
    omega
  · intro s t h
    have := hx.ordered h
    have := hy.ordered h
    unfold middle
    omega

theorem middleError {a b c g : Nat} (hab : a ≤ b) (hbc : b ≤ c)
    (span : gap a c ≤ 2*g) : gap b ((a+c)/2) ≤ g := by
  unfold gap at *
  omega

/-! Extreme witnesses may be different histories at every cut. -/
private theorem lowest {F : Profile → Prop} (f : Profile → Nat) (j : Nat)
    (h : ∃ x, F x ∧ f x ≤ j) : ∃ x, F x ∧ ∀ y, F y → f x ≤ f y := by
  induction j with
  | zero =>
    obtain ⟨x,hx,b⟩ := h
    exact ⟨x,hx,fun _ _ => by omega⟩
  | succ j ih =>
    by_cases p : ∃ x, F x ∧ f x ≤ j
    · exact ih p
    · obtain ⟨x,hx,b⟩ := h
      refine ⟨x,hx,?_⟩
      intro y hy
      by_cases c : f y ≤ j
      · exact (p ⟨y,hy,c⟩).elim
      · omega

theorem centralHistory {F : Profile → Prop} (nonempty : ∃ x, F x)
    (paths : ∀ x, F x → Path x) (n a g : Nat) (z : Profile) (hz : Path z)
    (ends : ∀ x, F x → x n = a)
    (common : ∀ x, F x → Visible (2*g+1) n z x) :
    ∃ y, Path y ∧ y n = a ∧ ∀ x, F x → ∀ t ≤ n, ∀ s ≤ n, loss x y t s ≤ g := by
  obtain ⟨x0,h0⟩ := nonempty
  have lower (t : Nat) : ∃ x, F x ∧ ∀ y, F y → x t ≤ y t :=
    lowest (F:=F) (fun x => x t) t ⟨x0,h0,(paths x0 h0).bound t⟩
  have upper (t : Nat) : ∃ x, F x ∧ ∀ y, F y → y t ≤ x t := by
    obtain ⟨x,hx,m⟩ := lowest (F:=F) (fun y => t-y t) t ⟨x0,h0,Nat.sub_le _ _⟩
    refine ⟨x,hx,?_⟩
    intro y hy
    have h : t-x t ≤ t-y t := m y hy
    have := (paths y hy).bound t
    omega
  let l t := Classical.choose (lower t)
  let u t := Classical.choose (upper t)
  have L t : F (l t) ∧ ∀ y, F y → l t t ≤ y t := Classical.choose_spec (lower t)
  have U t : F (u t) ∧ ∀ y, F y → y t ≤ u t t := Classical.choose_spec (upper t)
  have lp t := paths (l t) (L t).1
  have up t := paths (u t) (U t).1
  have pl : Path (fun t => l t t) := by
    refine ⟨fun t => (lp t).bound t, ?_⟩
    intro s t h
    have := (lp t).ordered h
    have := (lp s).ordered h
    have := (L s).2 _ (L t).1
    have := (L t).2 _ (L s).1
    omega
  have pu : Path (fun t => u t t) := by
    refine ⟨fun t => (up t).bound t, ?_⟩
    intro s t h
    have := (up s).ordered h
    have := (up t).ordered h
    have := (U s).2 _ (U t).1
    have := (U t).2 _ (U s).1
    omega
  refine ⟨_,middlePath pl pu,?_,?_⟩
  · change (l n n + u n n)/2 = a
    rw [ends _ (L n).1,ends _ (U n).1]
    omega
  · intro x hx
    apply (testAllCuts (paths x hx) (middlePath pl pu) n g).mpr
    intro t ht
    exact middleError ((L t).2 _ hx) ((U t).2 _ hx)
      (width hz (lp t) (up t) (common _ (L t).1) (common _ (U t).1) t ht)

/-! The separated packing witnesses for the converse. True denotes A. -/
def blocks (q : Nat) (w pad : List Bool) : List Bool :=
  w.flatMap (fun a => List.replicate q a) ++ pad

def profile (w : List Bool) (t : Nat) := (w.take t).count true

theorem binaryProfile (w : List Bool) : Path (profile w) := by
  constructor
  · intro t
    unfold profile
    have a : (w.take t).count true ≤ (w.take t).length := List.count_le_length
    rw [List.length_take] at a
    omega
  · intro s t h
    have e : w.take t = w.take s ++ (w.drop s).take (t-s) := by
      rw [← List.take_add, Nat.add_sub_of_le h]
    have a : ((w.drop s).take (t-s)).count true ≤ ((w.drop s).take (t-s)).length :=
      List.count_le_length
    rw [List.length_take] at a
    unfold profile
    rw [e,List.count_append]
    omega

theorem onBlock (q : Nat) (a : Bool) (w pad : List Bool) (t : Nat) :
    profile (blocks q (a::w) pad) (q+t) =
      (if a then q else 0) + profile (blocks q w pad) t := by
  have aux : (List.replicate q a ++ blocks q w pad).take (q+t)
      = List.replicate q a ++ (blocks q w pad).take t := by
    simpa only [List.length_replicate] using
      (List.take_append (l₁:=List.replicate q a) (l₂:=blocks q w pad) t)
  unfold profile
  change (List.take (q+t) (blocks q (a::w) pad)).count true = _
  have c : blocks q (a::w) pad = List.replicate q a ++ blocks q w pad := by
    simp [blocks]
  rw [c,aux,List.count_append,List.count_replicate]
  simp

theorem packedFar (q : Nat) (w w' pad pad' : List Bool)
    (len : w.length = w'.length) (distinct : w ≠ w') :
    ∃ t, t ≤ q*w.length ∧
    gap (profile (blocks q w pad) t) (profile (blocks q w' pad') t) = q := by
  induction w generalizing w' with
  | nil =>
    cases w' <;> simp_all
  | cons a w ih =>
    cases w' with
    | nil => simp at len
    | cons b z =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      rw [List.length_cons, Nat.mul_succ]
      by_cases e : a = b
      · subst b
        have ne : w ≠ z := fun h => distinct (h ▸ rfl)
        obtain ⟨t,ht,eq⟩ := ih z len ne
        refine ⟨q+t, by omega, ?_⟩
        rw [onBlock,onBlock]
        unfold gap at *
        omega
      · refine ⟨q+0, by omega, ?_⟩
        rw [onBlock,onBlock]
        cases a <;> cases b <;> simp_all [gap,profile]

theorem cannotShare (g : Nat) (w z pad pad' : List Bool)
    (len : w.length = z.length) (distinct : w ≠ z) (n : Nat)
    (hn : (2*g+1)*w.length ≤ n) (y : Profile) (hy : Path y)
    (hx : ∀ t ≤ n, loss (profile (blocks (2*g+1) w pad)) y t t ≤ g)
    (hz : ∀ t ≤ n, loss (profile (blocks (2*g+1) z pad')) y t t ≤ g) :
    False := by
  obtain ⟨t,ht,eq⟩ := packedFar (2*g+1) w z pad pad' len distinct
  have first := hx t (by omega)
  have second := hz t (by omega)
  rw [atCut (binaryProfile _) hy] at first second
  unfold gap at *
  omega

/-! Rank lower bound from a Pascal recurrence. -/
def pascal : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | t+1, k+1 => pascal t (k+1) + pascal t k

theorem rankFloor (v : Nat → Nat → Nat) (base : ∀ t, 1 ≤ v t 0)
    (step : ∀ t k, v t (k+1) + v t k ≤ v (t+1) (k+1)) (t k : Nat) :
    pascal t k ≤ v t k := by
  induction t generalizing k with
  | zero =>
    cases k with
    | zero => exact base 0
    | succ _ => exact Nat.zero_le _
  | succ t ih =>
    cases k with
    | zero => exact base _
    | succ k =>
      rw [pascal]
      exact Nat.le_trans (Nat.add_le_add (ih _) (ih _)) (step _ _)

/-! A positive-length tape, last cell distinguished. Stored with the final
    bit exposed to the gate. The first component denotes the mixed pair's
    orientation. Forward transfers the old orientation onto the tape front. -/
def turn (e : Bool) (tape : List Bool) : Bool × List Bool :=
  match tape.reverse with
  | [] => (e, [])
  | b::r => (b, e::r.reverse)

def undo (e : Bool) : List Bool → Bool × List Bool
  | [] => (e, [])
  | b::r => (b, r ++ [e])

theorem turn_snoc (e b : Bool) (r : List Bool) :
    turn e (r ++ [b]) = (b,e::r) := by simp [turn]

theorem tapeInverse (e : Bool) (w : List Bool) :
    undo (turn e w).1 (turn e w).2 = (e,w) := by
  cases hw : w.reverse with
  | nil =>
    have h := congrArg List.reverse hw
    simp at h
    simp [h,turn,undo]
  | cons b r =>
    have h := congrArg List.reverse hw
    simp at h
    rw [h,turn_snoc]
    rfl

theorem tapeForward (e : Bool) (w : List Bool) :
    turn (undo e w).1 (undo e w).2 = (e,w) := by
  cases w with
  | nil => rfl
  | cons b r => exact turn_snoc b e r

/-! An explicit writer. Scan the actual history in chronological order.
    A milestone is emitted whenever the integer quotient increases. -/
theorem divStep {q : Nat} (hq : 0 < q) (n : Nat) :
    (n+1)/q = n/q ∨ (n+1)/q = n/q + 1 := by
  have lo := Nat.mul_div_le n q
  have hi := Nat.div_add_mod n q
  have m := Nat.mod_lt n hq
  have low : n/q ≤ (n+1)/q := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    rw [Nat.mul_comm]
    omega
  have high : (n+1)/q < n/q + 2 := by
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    rw [Nat.add_mul, Nat.mul_comm (n/q)]
    omega
  omega

/-- Input list reversed to expose its final event in a structural recursion. -/
def milestones (q : Nat) : List Bool → List Bool
  | [] => []
  | b::w =>
    if (w.count b + 1)/q = w.count b/q then milestones q w
    else milestones q w ++ [b]

theorem tallies {q : Nat} (hq : 0 < q) (w : List Bool) (b : Bool) :
    (milestones q w).count b = w.count b/q := by
  induction w with
  | nil => simp [milestones]
  | cons a w ih =>
    rw [milestones, List.count_cons]
    by_cases h : a = b
    · subst a
      rcases divStep hq (w.count b) with h | h
      · simp [h,ih]
      · simp [h,ih,List.count_cons]
    · split <;> simp [ih,h,List.count_cons]

theorem along (q : Nat) (w v : List Bool) :
    ∃ r, milestones q (v ++ w) = milestones q w ++ r := by
  induction v with
  | nil => exact ⟨[],by simp⟩
  | cons a v ih =>
    obtain ⟨r,hr⟩ := ih
    rw [List.cons_append,milestones]
    split
    · exact ⟨r,hr⟩
    · exact ⟨r ++ [a], by rw [hr,List.append_assoc]⟩

theorem counts (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [List.count_cons] <;> omega

def summary (q : Nat) (w : List Bool) := milestones q w.reverse

theorem summaryVisible {q : Nat} (hq : 0 < q) (w : List Bool) :
    Visible q w.length (profile (summary q w)) (profile w) := by
  intro t ht
  obtain ⟨r,h⟩ := along q (w.take t).reverse (w.drop t).reverse
  rw [← List.reverse_append, List.take_append_drop] at h
  refine ⟨(milestones q (w.take t).reverse).length, ?_⟩
  unfold profile summary
  rw [h,List.take_left]
  have z := tallies hq (w.take t).reverse true
  have y := tallies hq (w.take t).reverse false
  rw [List.count_reverse] at z y
  have l := counts (w.take t)
  rw [List.length_take,Nat.min_eq_left ht] at l
  have m := counts (milestones q (w.take t).reverse)
  have x : t-(w.take t).count true = (w.take t).count false := by omega
  rw [x]
  exact ⟨z,by omega⟩

/-! Realize any bounded profile by a chronological word. -/
def build (x : Profile) : Nat → List Bool
  | 0 => []
  | n+1 => build x n ++ [decide (x n < x (n+1))]

theorem buildLength (x : Profile) (n : Nat) : (build x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [build,ih]

theorem buildCount {x : Profile} (hx : Path x) (n : Nat) :
    (build x n).count true = x n := by
  induction n with
  | zero =>
    have := hx.bound 0
    exact (Nat.eq_zero_of_le_zero this).symm
  | succ n ih =>
    have := hx.ordered (Nat.le_succ n)
    have bridge : x n.succ = x (n+1) := rfl
    rw [build,List.count_append,ih]
    by_cases h : x n < x (n+1)
    · simp [h] <;> omega
    · simp [h] <;> omega

theorem buildProfile {x : Profile} (hx : Path x) (n t : Nat) (h : t ≤ n) :
    profile (build x n) t = x t := by
  induction n with
  | zero =>
    have ht : t = 0 := by omega
    subst t
    exact buildCount hx 0
  | succ n ih =>
    by_cases e : t ≤ n
    · unfold profile
      rw [build,List.take_append_of_le_length (by rw [buildLength]; exact e)]
      exact ih e
    · have ht : t = n+1 := by omega
      subst t
      unfold profile
      rw [List.take_of_length_le (by rw [buildLength]; exact Nat.le_refl _)]
      exact buildCount hx _

/-- One output word covers the entire fiber of the actual writer. -/
theorem commonService (g : Nat) (w : List Bool) :
    ∃ service : List Bool, service.length = w.length ∧ service.count true = w.count true ∧
    ∀ u : List Bool, u.length = w.length → u.count true = w.count true →
      summary (2*g+1) u = summary (2*g+1) w →
      ∀ t ≤ w.length, ∀ s ≤ w.length, loss (profile u) (profile service) t s ≤ g := by
  let F : Profile → Prop := fun x => ∃ u : List Bool,
    x = profile u ∧ u.length = w.length ∧ u.count true = w.count true ∧
    summary (2*g+1) u = summary (2*g+1) w
  have ne : ∃ x, F x := ⟨_,w,rfl,rfl,rfl,rfl⟩
  have paths : ∀ x, F x → Path x := by
    rintro _ ⟨u,rfl,_⟩
    exact binaryProfile u
  have ends : ∀ x, F x → x w.length = w.count true := by
    rintro _ ⟨u,rfl,len,ct,_⟩
    unfold profile
    rw [List.take_of_length_le (Nat.le_of_eq len),ct]
  have common : ∀ x, F x → Visible (2*g+1) w.length (profile (summary (2*g+1) w)) x := by
    rintro _ ⟨u,rfl,len,_,eq⟩
    rw [← eq,← len]
    exact summaryVisible (by omega) u
  obtain ⟨y,hy,he,serv⟩ := centralHistory ne paths _ _ _ _ (binaryProfile _) ends common
  refine ⟨build y w.length,buildLength _ _,(buildCount hy _).trans he,?_⟩
  intro u len ct eq t ht s hs
  have ok := serv (profile u) ⟨u,rfl,len,ct,eq⟩ t ht s hs
  unfold loss
  rw [buildProfile hy _ _ hs]
  exact ok

end Distinctions.Observer.WitnessMerge.Debt
