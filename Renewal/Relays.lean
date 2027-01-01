module

public import Std

@[expose] public section

/-!
# Reversible relay closure on classical word ports

Finite counting core of Opposite.md, with only Lean Std.
K i a is a nonnegative integer weight for receipt tuple i under
emission tuple a. Rational probability tables have a common denominator d.
The desired permutation is written backwards, a = P i. This avoids
any division and any reindexing of sums.

The main result 'cycle_bound' compares the total successful weight, times
q^k, to the calibration weight for a routing of n slots written as n-k
transpositions. Each slot only needs local reversible relays built from a
transitive list of q alphabet permutations, e.g. modular translations.
We do not formalize the operational applicability of these relays, the
quantum proof, or probability limits.
-/

namespace Relays

variable {X Y A V B : Type}

def tot (xs : List X) (g : X → Nat) := (xs.map g).sum

theorem tot_add (xs : List X) (f g : X → Nat) :
    tot xs (fun x => f x + g x) = tot xs f + tot xs g := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    simp only [tot, List.map_cons, List.sum_cons] at *
    omega

theorem tot_const (xs : List X) (d : Nat) :
    tot xs (fun _ => d) = xs.length * d := by
  simp [tot, List.map_const', List.sum_replicate_nat]

theorem tot_switch (xs : List X) (ys : List Y) (f : X → Y → Nat) :
    tot xs (fun x => tot ys (f x)) =
      tot ys (fun y => tot xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = tot ys (fun _ => 0)
    rw [tot_const, Nat.mul_zero]
  | cons x xs ih =>
    change tot ys (f x) + tot xs (fun x => tot ys (f x)) =
      tot ys (fun y => f x y + tot xs (fun z => f z y))
    rw [tot_add, ih]

theorem tot_mono (xs : List X) (f g : X → Nat)
    (p : ∀ x, x ∈ xs → f x ≤ g x) : tot xs f ≤ tot xs g := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    exact Nat.add_le_add (p x (by simp))
      (ih (fun y h => p y (by simp [h])))

theorem member_le (xs : List X) (f : X → Nat) (x : X) (hx : x ∈ xs) :
    f x ≤ tot xs f := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    change f x ≤ f a + tot xs f
    rcases List.mem_cons.mp hx with h | h
    · rw [h]
      omega
    · have := ih h
      omega

def score (xs : List X) (K : X → X → Nat) (P : X → X) :=
  tot xs (fun i => K i (P i))

theorem cover_bound (xs : List X) (K : X → X → Nat)
    (P : X → X) (rs : List (X → X)) (d : Nat)
    (cover : ∀ i, ∃ r ∈ rs, r i = P i)
    (normal : ∀ r ∈ rs, score xs K r ≤ d) :
    score xs K P ≤ rs.length * d := by
  calc
    score xs K P ≤ tot xs (fun i => tot rs (fun r => K i (r i))) := by
      apply tot_mono
      intro i _
      obtain ⟨r, hr, eq⟩ := cover i
      rw [← eq]
      exact member_le rs (fun s => K i (s i)) r hr
    _ = tot rs (fun r => score xs K r) :=
      tot_switch xs rs (fun i r => K i (r i))
    _ ≤ tot rs (fun _ => d) := tot_mono rs _ _ normal
    _ = _ := tot_const rs d

-- Single opposed pair. Only matched inverse relays are needed.
def pairRelay (f g : B → A → A) (s : B) (i : A × A) : A × A :=
  (f s i.1, g s i.2)

theorem pair_bound (xs : List (A × A)) (K : A × A → A × A → Nat)
    (d : Nat) (ss : List B) (f g : B → A → A)
    (inv : ∀ s x, g s (f s x) = x)
    (reach : ∀ x y, ∃ s ∈ ss, f s x = y)
    (normal : ∀ s ∈ ss, score xs K (pairRelay f g s) ≤ d) :
    score xs K Prod.swap ≤ ss.length * d := by
  rw [← List.length_map (pairRelay f g) (as := ss)]
  apply cover_bound
  · rintro ⟨x,y⟩
    obtain ⟨s, hs, e⟩ := reach x y
    refine ⟨pairRelay f g s, List.mem_map.mpr ⟨s,hs,rfl⟩, ?_⟩
    simp [pairRelay, ← e, inv]
  · intro r h
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    exact normal s hs

-- Local reversible means each port has its own reversible single-letter map.
abbrev Word (V A : Type) := V → A

def LocalRev (r : Word V A → Word V A) : Prop :=
  ∀ v, ∃ f g : A → A, (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
      ∀ i, r i v = f (i v)

theorem local_id : LocalRev (id : Word V A → Word V A) := by
  intro v
  exact ⟨id,id,fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem local_comp (r t : Word V A → Word V A) (hr : LocalRev r) (ht : LocalRev t) :
    LocalRev (r ∘ t) := by
  intro v
  obtain ⟨f,g,h1,h2,h3⟩ := hr v
  obtain ⟨u,w,h4,h5,h6⟩ := ht v
  refine ⟨f ∘ u,w ∘ g,?_,?_,?_⟩
  · intro x
    simp [h1,h4]
  · intro x
    simp [h2,h5]
  · intro i
    simp [h3,h6]

variable [DecidableEq V]

def switchAt (p : V × V) (i : Word V A) (v : V) :=
  if v = p.1 then i p.2 else if v = p.2 then i p.1 else i v

def lane (f g : B → A → A) (p : V × V) (s : B) (i : Word V A) (v : V) :=
  if p.1 = p.2 then i v else
  if v = p.1 then f s (i v) else if v = p.2 then g s (i v) else i v

theorem lane_local (f g : B → A → A)
    (inv : ∀ s x, g s (f s x) = x) (rev : ∀ s x, f s (g s x) = x)
    (p : V × V) (s : B) : LocalRev (lane f g p s) := by
  intro v
  by_cases same : p.1 = p.2
  · exact ⟨id,id,fun _ => rfl, fun _ => rfl, fun _ => by simp [lane,same]⟩
  by_cases left : v = p.1
  · exact ⟨f s,g s,inv s,rev s,fun i => by simp [lane,same,left]⟩
  by_cases right : v = p.2
  · exact ⟨g s,f s,rev s,inv s,fun i => by simp only [lane, ite_eq_right same, ite_eq_right left, ite_eq_left right]⟩
  exact ⟨id,id,fun _ => rfl, fun _ => rfl, fun i => by simp [lane,same,left,right]⟩

theorem lane_cover (ss : List B) (f g : B → A → A)
    (inv : ∀ s x, g s (f s x) = x)
    (reach : ∀ x y, ∃ s ∈ ss, f s x = y)
    (p : V × V) (i : Word V A) :
    ∃ s ∈ ss, lane f g p s i = switchAt p i := by
  obtain ⟨s, hs, e⟩ := reach (i p.1) (i p.2)
  refine ⟨s,hs,?_⟩
  have r : g s (i p.2) = i p.1 := by rw [← e, inv]
  funext v
  by_cases same : p.1 = p.2
  · by_cases h : v = p.2
    · simp [lane,switchAt,same,h]
    · simp [lane,switchAt,same,h]
  by_cases h : v = p.1
  · simp [lane,switchAt,same,h,e]
  by_cases k : v = p.2
  · simp only [lane, switchAt, ite_eq_right same, ite_eq_right h, ite_eq_left k]
    rw [k,r]
  simp [lane,switchAt,same,h,k]


-- A routing decomposition is a word of transpositions.  The relay used
-- to simulate a swap may depend on the fixed receipt vector in the counting
-- proof.  No operational protocol is choosing a relay after seeing both ends.
def route : List (V × V) → Word V A → Word V A
  | [] => id
  | p :: ps => switchAt p ∘ route ps

def family (ss : List B) (f g : B → A → A) :
    List (V × V) → List (Word V A → Word V A)
  | [] => [id]
  | p :: ps => (family ss f g ps).flatMap
      (fun t => ss.map (fun s => lane f g p s ∘ t))

theorem family_size (ss : List B) (f g : B → A → A) (ps : List (V × V)) :
    (family ss f g ps).length = ss.length ^ ps.length := by
  induction ps with
  | nil => simp [family]
  | cons p ps ih =>
    simp only [family,List.length_flatMap,List.length_map,List.map_const',
      List.sum_replicate_nat, ih, List.length_cons, Nat.pow_succ]

theorem family_local (ss : List B) (f g : B → A → A)
    (inv : ∀ s x, g s (f s x) = x) (rev : ∀ s x, f s (g s x) = x)
    (ps : List (V × V)) :
    ∀ r ∈ family ss f g ps, LocalRev r := by
  induction ps with
  | nil =>
    intro r h
    have : r = id := by simpa [family] using h
    rw [this]
    exact local_id
  | cons p ps ih =>
    intro r h
    rw [family] at h
    obtain ⟨t, ht, hmap⟩ := List.mem_flatMap.mp h
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hmap
    exact local_comp _ _ (lane_local f g inv rev p s) (ih t ht)

theorem family_covers (ss : List B) (f g : B → A → A)
    (inv : ∀ s x, g s (f s x) = x)
    (reach : ∀ x y, ∃ s ∈ ss, f s x = y)
    (ps : List (V × V)) (i : Word V A) :
    ∃ r ∈ family ss f g ps, r i = route ps i := by
  induction ps with
  | nil => exact ⟨id,by simp [family],rfl⟩
  | cons p ps ih =>
    obtain ⟨t, ht, et⟩ := ih
    obtain ⟨s, hs, es⟩ := lane_cover ss f g inv reach p (route ps i)
    refine ⟨lane f g p s ∘ t,?_,?_⟩
    · rw [family]
      exact List.mem_flatMap.mpr ⟨t,ht,List.mem_map.mpr ⟨s,hs,rfl⟩⟩
    · rw [Function.comp_apply,et,es]
      rfl

-- k = number of slots minus number of transpositions.  For a disjoint
-- union of cycles of lengths l_1,...,l_k use sum (l_i - 1) transpositions.
-- Normalization only on the generated family already suffices.  This variant
-- does not assume the alphabet permutations form a group.
theorem family_bound (ss : List B) (f g : B → A → A)
    (inv : ∀ s x, g s (f s x) = x)
    (reach : ∀ x y, ∃ s ∈ ss, f s x = y)
    (ps : List (V × V)) (xs : List (Word V A))
    (K : Word V A → Word V A → Nat) (d : Nat)
    (norm : ∀ r ∈ family ss f g ps, score xs K r ≤ d) :
    score xs K (route ps) ≤ ss.length ^ ps.length * d := by
  rw [← family_size ss f g ps]
  exact cover_bound xs K (route ps) _ d (family_covers ss f g inv reach ps) norm

def mass (xs : List X) (K : X → X → Nat) :=
  tot xs (fun a => tot xs (fun i => K i a))

theorem mass_exact (xs : List X) (K : X → X → Nat) (d : Nat)
    (h : ∀ a ∈ xs, tot xs (fun i => K i a) = d) :
    mass xs K = xs.length * d := by
  unfold mass
  rw [← tot_const xs d]
  unfold tot
  exact congrArg List.sum (List.map_congr_left h)

theorem cycle_bound (ss : List B) (f g : B → A → A)
    (inv : ∀ s x, g s (f s x) = x) (rev : ∀ s x, f s (g s x) = x)
    (reach : ∀ x y, ∃ s ∈ ss, f s x = y)
    (ps : List (V × V)) (xs : List (Word V A))
    (K : Word V A → Word V A → Nat) (d k : Nat)
    (size : xs.length = ss.length ^ (k + ps.length))
    (calibration : ∀ a ∈ xs, tot xs (fun i => K i a) = d)
    (norm : ∀ r, LocalRev r → score xs K r ≤ d) :
    ss.length ^ k * score xs K (route ps) ≤ mass xs K := by
  have h := family_bound ss f g inv reach ps xs K d
    (fun r hr => norm r (family_local ss f g inv rev ps r hr))
  rw [mass_exact xs K d calibration,size,Nat.pow_add,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h

-- Pair bound expressed as a fraction of the uniform calibration mass.
theorem pair_fraction (xs : List (A × A)) (K : A × A → A × A → Nat)
    (d : Nat) (ss : List B) (f g : B → A → A)
    (inv : ∀ s x, g s (f s x) = x)
    (reach : ∀ x y, ∃ s ∈ ss, f s x = y)
    (size : xs.length = ss.length * ss.length)
    (calibration : ∀ a ∈ xs, tot xs (fun i => K i a) = d)
    (normal : ∀ s ∈ ss, score xs K (pairRelay f g s) ≤ d) :
    ss.length * score xs K Prod.swap ≤ mass xs K := by
  rw [mass_exact xs K d calibration, size, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (pair_bound xs K d ss f g inv reach normal)

-- Group agreement follows by contradiction if opposite order would enable
-- both relay sets yet the actual score exceeds the bound.
theorem same_direction (s t : Bool) (xs : List (A × A))
    (K : A × A → A × A → Nat) (d : Nat) (ss : List B) (f g : B → A → A)
    (inv : ∀ z x, g z (f z x) = x)
    (reach : ∀ x y, ∃ z ∈ ss, f z x = y)
    (size : xs.length = ss.length * ss.length)
    (calib : ∀ a ∈ xs, tot xs (fun i => K i a) = d)
    (closure : s ≠ t → ∀ z ∈ ss, score xs K (pairRelay f g z) ≤ d)
    (service : mass xs K < ss.length * score xs K Prod.swap) :
    s = t := by
  by_cases he : s = t
  · exact he
  exact False.elim (Nat.not_lt_of_ge
    (pair_fraction xs K d ss f g inv reach size calib (closure he)) service)


-- Probability-level interpretation for an exhaustive list of distinct trials.
-- The graph event is exactly the corresponding score whenever P maps xs to xs.

theorem singleton_tot [DecidableEq X] (xs : List X) (g : X → Nat) (x : X)
    (nodup : xs.Nodup) (present : x ∈ xs) :
    tot xs (fun y => if y = x then g y else 0) = g x := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    have h := List.nodup_cons.mp nodup
    change (if a = x then g a else 0) +
      tot xs (fun y => if y = x then g y else 0) = g x
    by_cases ha : a = x
    · subst a
      have z : (xs.map (fun y => if y = x then g y else 0)) =
          xs.map (fun _ => 0) := by
        apply List.map_congr_left
        intro y hy
        have ne : y ≠ x := by
          intro eq
          exact h.1 (eq ▸ hy)
        simp [ne]
      unfold tot
      rw [z,List.map_const',List.sum_replicate_nat]
      simp
    · have mem : x ∈ xs := (List.mem_cons.mp present).resolve_left (Ne.symm ha)
      rw [ite_eq_right ha, Nat.zero_add, ih h.2 mem]

def event (xs : List X) (K : X → X → Nat) (ok : X → X → Bool) :=
  tot xs (fun i => tot xs (fun a => if ok i a then K i a else 0))

theorem graph_score [DecidableEq X] (xs : List X) (K : X → X → Nat)
    (P : X → X) (nodup : xs.Nodup) (closed : ∀ i ∈ xs, P i ∈ xs) :
    event xs K (fun i a => decide (a = P i)) = score xs K P := by
  unfold event score
  simp only [decide_eq_true_eq]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  exact singleton_tot xs (K i) (P i) nodup (closed i hi)

theorem two_marginals (xs : List X) (K : X → X → Nat)
    (p q : X → X → Bool) :
    event xs K p + event xs K q ≤
      mass xs K + event xs K (fun i a => p i a && q i a) := by
  unfold event mass
  rw [← tot_switch xs xs K, ← tot_add, ← tot_add]
  apply tot_mono
  intro i _
  rw [← tot_add, ← tot_add]
  apply tot_mono
  intro a _
  cases hp : p i a <;> cases hq : q i a <;> simp [hp,hq]

theorem pair_marginals [DecidableEq A] (xs : List (A × A))
    (K : A × A → A × A → Nat) (d : Nat) (ss : List B) (f g : B → A → A)
    (inv : ∀ s x, g s (f s x) = x)
    (reach : ∀ x y, ∃ s ∈ ss, f s x = y)
    (size : xs.length = ss.length * ss.length)
    (nodup : xs.Nodup) (closed : ∀ i ∈ xs, Prod.swap i ∈ xs)
    (calibration : ∀ a ∈ xs, tot xs (fun i => K i a) = d)
    (normal : ∀ s ∈ ss, score xs K (pairRelay f g s) ≤ d) :
    ss.length * (event xs K (fun i a => decide (a.1 = i.2)) +
                 event xs K (fun i a => decide (a.2 = i.1))) ≤
      (ss.length + 1) * mass xs K := by
  have b := two_marginals xs K (fun i a => decide (a.1 = i.2))
    (fun i a => decide (a.2 = i.1))
  have same : (fun i a : A × A => decide (a.1 = i.2) && decide (a.2 = i.1)) =
      (fun i a : A × A => decide (a = Prod.swap i)) := by
    funext i a
    rcases i with ⟨x,y⟩
    rcases a with ⟨z,w⟩
    simp
  rw [same, graph_score xs K Prod.swap nodup closed] at b
  apply Nat.le_trans (Nat.mul_le_mul_left ss.length b)
  rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_left (pair_fraction xs K d ss f g inv reach size calibration normal) _

-- Compile each nonempty cycle [v_0,...,v_(r-1)] into r-1 adjacent swaps.
-- The count does not require disjointness.  Disjoint simple cycles are the
-- case in which the list of occurrences also enumerates distinct slots.
def chain : List V → List (V × V)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a,b) :: chain (b :: rest)

omit [DecidableEq V] in
theorem chain_count (a : V) (vs : List V) : (chain (a :: vs)).length = vs.length := by
  induction vs generalizing a with
  | nil => rfl
  | cons b vs ih =>
    simp [chain, ih]

def compile (cs : List (V × List V)) : List (V × V) :=
  cs.flatMap (fun c => chain (c.1 :: c.2))

def slots (cs : List (V × List V)) := tot cs (fun c => c.2.length + 1)

omit [DecidableEq V] in
theorem compile_count (cs : List (V × List V)) :
    slots cs = cs.length + (compile cs).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (c.2.length + 1) + slots cs =
      (cs.length + 1) + (chain (c.1 :: c.2) ++ compile cs).length
    rw [List.length_append,chain_count,ih]
    omega

theorem network_fraction (ss : List B) (f g : B → A → A)
    (inv : ∀ s x, g s (f s x) = x) (rev : ∀ s x, f s (g s x) = x)
    (reach : ∀ x y, ∃ s ∈ ss, f s x = y)
    (cs : List (V × List V)) (xs : List (Word V A))
    (K : Word V A → Word V A → Nat) (d : Nat)
    (size : xs.length = ss.length ^ slots cs)
    (calibration : ∀ a ∈ xs, tot xs (fun i => K i a) = d)
    (norm : ∀ r, LocalRev r → score xs K r ≤ d) :
    ss.length ^ cs.length * score xs K (route (compile cs)) ≤ mass xs K := by
  rw [compile_count] at size
  exact cycle_bound ss f g inv rev reach (compile cs) xs K d cs.length size calibration norm


-- Verify that the compiled target really rotates each simple disjoint cycle.
theorem route_append (es fs : List (V × V)) (i : Word V A) :
    route (es ++ fs) i = route es (route fs i) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.cons_append, route, Function.comp_apply, ih]

omit [DecidableEq V] in
theorem not_cons {v a : V} {vs : List V} (h : v ∉ a :: vs) :
    v ≠ a ∧ v ∉ vs := by
  simp only [List.mem_cons, not_or] at h
  exact h

theorem chain_outside (a : V) (vs : List V) (i : Word V A)
    (v : V) (away : v ∉ a :: vs) : route (chain (a :: vs)) i v = i v := by
  induction vs generalizing a with
  | nil => rfl
  | cons b vs ih =>
    have h := not_cons away
    have h' := not_cons h.2
    change switchAt (a,b) (route (chain (b :: vs)) i) v = i v
    simp only [switchAt, ite_eq_right h.1, ite_eq_right h'.1]
    exact ih b h.2

theorem rotate (a : V) (vs : List V) (i : Word V A)
    (simple : (a :: vs).Nodup) :
    ∃ (body : List A) (z : A), (a :: vs).map i = body ++ [z] ∧
      (a :: vs).map (route (chain (a :: vs)) i) = z :: body := by
  induction vs generalizing a with
  | nil => exact ⟨[],i a,rfl,rfl⟩
  | cons b vs ih =>
    obtain ⟨no,simpTail⟩ := List.nodup_cons.mp simple
    have nb := List.nodup_cons.mp simpTail
    obtain ⟨body,z,hin,hout⟩ := ih b simpTail
    refine ⟨i a :: body,z,?_,?_⟩
    · rw [List.map_cons, hin]
      rfl
    have heads := List.cons.inj hout
    have back := chain_outside b vs i a no
    have ba : b ≠ a := Ne.symm (not_cons no).1
    let t := route (chain (b :: vs)) i
    have rest : vs.map (switchAt (a,b) t) = vs.map t := by
      apply List.map_congr_left
      intro v hv
      have ha : v ≠ a := by
        intro e
        exact (not_cons no).2 (e ▸ hv)
      have hb : v ≠ b := by
        intro e
        exact nb.1 (e ▸ hv)
      simp [switchAt,ha,hb]
    change switchAt (a,b) t a :: switchAt (a,b) t b ::
      vs.map (switchAt (a,b) t) = z :: i a :: body
    rw [rest]
    have aa : switchAt (a,b) t a = z := by
      simp only [switchAt, ite_eq_left rfl]
      exact heads.1
    have bb : switchAt (a,b) t b = i a := by
      simp only [switchAt, ite_eq_right ba, ite_eq_left rfl]
      exact back
    rw [aa,bb,show vs.map t = body from heads.2]

def vertices (cs : List (V × List V)) := cs.flatMap (fun c => c.1 :: c.2)

theorem outside_network (cs : List (V × List V)) (v : V) (i : Word V A)
    (away : v ∉ vertices cs) : route (compile cs) i v = i v := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change v ∉ (c.1 :: c.2) ++ vertices cs at away
    have h₁ : v ∉ c.1 :: c.2 := fun h => away (List.mem_append.mpr (Or.inl h))
    have h₂ : v ∉ vertices cs := fun h => away (List.mem_append.mpr (Or.inr h))
    change route (chain (c.1 :: c.2) ++ compile cs) i v = i v
    rw [route_append, chain_outside c.1 c.2 _ v h₁]
    exact ih h₂

theorem network_rotates (cs : List (V × List V)) (i : Word V A)
    (disjoint : (vertices cs).Nodup) (c : V × List V) (present : c ∈ cs) :
    ∃ (body : List A) (z : A), (c.1 :: c.2).map i = body ++ [z] ∧
      (c.1 :: c.2).map (route (compile cs) i) = z :: body := by
  induction cs with
  | nil => contradiction
  | cons e cs ih =>
    change ((e.1 :: e.2) ++ vertices cs).Nodup at disjoint
    have parts := List.pairwise_append.mp disjoint
    have h₁ : (e.1 :: e.2).Nodup := parts.1
    have h₂ : (vertices cs).Nodup := parts.2.1
    have sep : ∀ v ∈ e.1 :: e.2, v ∉ vertices cs := by
      intro v hv h
      exact parts.2.2 v hv v h rfl
    let t := route (compile cs) i
    have split : route (compile (e :: cs)) i = route (chain (e.1 :: e.2)) t :=
      route_append _ _ i
    rw [split]
    rcases List.mem_cons.mp present with same | later
    · subst c
      obtain ⟨body,z,hi,ho⟩ := rotate e.1 e.2 t h₁
      refine ⟨body,z,?_,ho⟩
      have eq : (e.1 :: e.2).map t = (e.1 :: e.2).map i := by
        apply List.map_congr_left
        intro v hv
        exact outside_network cs v i (sep v hv)
      rw [← eq,hi]
    · obtain ⟨body,z,hi,ho⟩ := ih h₂ later
      refine ⟨body,z,hi,?_⟩
      rw [← ho]
      apply List.map_congr_left
      intro v hv
      have hc : v ∈ vertices cs := List.mem_flatMap.mpr ⟨c,later,hv⟩
      exact chain_outside e.1 e.2 t v (fun h => sep v h hc)


-- Binary example with no abstract transitivity hypothesis.
def twoBits : List (Bool × Bool) :=
  [(false,false),(false,true),(true,false),(true,true)]

def bitShift (s x : Bool) : Bool := s ^^ x

theorem bitReach (x y : Bool) :
    ∃ s ∈ [false,true], bitShift s x = y := by
  refine ⟨x ^^ y,?_,?_⟩
  · cases x <;> cases y <;> simp
  · cases x <;> cases y <;> rfl

theorem bitInverts (s x : Bool) : bitShift s (bitShift s x) = x := by
  cases s <;> cases x <;> rfl

theorem bit_joint (K : Bool × Bool → Bool × Bool → Nat) (d : Nat)
    (cal : ∀ a, tot twoBits (fun i => K i a) = d)
    (closure : ∀ s, score twoBits K (pairRelay bitShift bitShift s) ≤ d) :
    2 * event twoBits K (fun i a => decide (a = Prod.swap i)) ≤ mass twoBits K := by
  have cover : ∀ i ∈ twoBits, Prod.swap i ∈ twoBits := by
    rintro ⟨x,y⟩ _
    cases x <;> cases y <;> decide
  rw [graph_score twoBits K Prod.swap (by decide) cover]
  exact pair_fraction twoBits K d [false,true] bitShift bitShift bitInverts bitReach
    rfl (fun a _ => cal a) (fun s _ => closure s)

theorem bit_marginals (K : Bool × Bool → Bool × Bool → Nat) (d : Nat)
    (cal : ∀ a, tot twoBits (fun i => K i a) = d)
    (closure : ∀ s, score twoBits K (pairRelay bitShift bitShift s) ≤ d) :
    2 * (event twoBits K (fun i a => decide (a.1 = i.2)) +
         event twoBits K (fun i a => decide (a.2 = i.1))) ≤ 3 * mass twoBits K := by
  have cover : ∀ i ∈ twoBits, Prod.swap i ∈ twoBits := by
    rintro ⟨x,y⟩ _
    cases x <;> cases y <;> decide
  exact pair_marginals twoBits K d [false,true] bitShift bitShift bitInverts
    bitReach rfl (by decide) cover (fun a _ => cal a) (fun s _ => closure s)

def passive (i a : Bool × Bool) : Nat := if i = Prod.swap a then 1 else 0
def source (i a : Bool × Bool) : Nat := if i = (false,a.1) then 1 else 0

theorem passive_calibration (a : Bool × Bool) :
    tot twoBits (fun i => passive i a) = 1 := by
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem passive_fails (s : Bool) :
    score twoBits passive (pairRelay bitShift bitShift s) = 2 := by
  cases s <;> decide

theorem source_calibration (a : Bool × Bool) :
    tot twoBits (fun i => source i a) = 1 := by
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem source_normal (s : Bool) :
    score twoBits source (pairRelay bitShift bitShift s) = 1 := by
  cases s <;> decide

theorem source_sharp :
    2 * event twoBits source (fun i a => decide (a = Prod.swap i)) = mass twoBits source ∧
    2 * (event twoBits source (fun i a => decide (a.1 = i.2)) +
         event twoBits source (fun i a => decide (a.2 = i.1))) =
    3 * mass twoBits source := by decide

end Relays
