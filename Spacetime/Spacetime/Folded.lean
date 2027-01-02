module

public import Std

@[expose] public section

/-! One collision, with an exact path on bit observables. Only standard Lean. -/
namespace Folded

inductive Name | d | a | b | c deriving DecidableEq, Repr
inductive Lane | A | B | C deriving DecidableEq, Repr
open Name Lane

/-- Swap the two symbols throughout if there are exactly two, idle otherwise. -/
def F (x y z : Name) : Name × Name × Name :=
  if x = y then (z,z,x)
  else if y = z then (y,x,x)
  else if x = z then (y,x,y)
  else (x,y,z)

def flip (x y z : Name) := if x = y then z else if x = z then y else x

theorem involution (x y z : Name) : let (u,v,w) := F x y z; F u v w = (x,y,z) := by
  cases x <;> cases y <;> cases z <;> decide

theorem one_pair (x y : Name) : F x y y = (y,x,x) := by
  cases x <;> cases y <;> decide

theorem two_names (x y z : Name) (h : y ≠ z) :
    F x y z = if x = y ∨ x = z then (flip x y z,z,y) else (x,y,z) := by
  cases x <;> cases y <;> cases z <;> first | exact (h rfl).elim | decide

theorem fixed_pair (x y z : Name) :
    let (_,v,w) := F x y z
    (v = w ↔ y = z) ∧ (y ≠ z → (v = y ∧ w = z) ∨ (v = z ∧ w = y)) := by
  cases x <;> cases y <;> cases z <;> decide

theorem insensitive (x y z : Name) : (F x y z).1 = (F x z y).1 := by
  cases x <;> cases y <;> cases z <;> decide

def bit : Name → Lane → Bool
  | d, _ | a, A | b, B | c, C => false
  | _, _ => true

theorem parity (x : Name) : (bit x A ^^ bit x B) = bit x C := by
  cases x <;> decide

theorem injective (x y : Name) (h : ∀ l, bit x l = bit y l) : x = y := by
  have h₁ := h A
  have h₂ := h B
  cases x <;> cases y <;> simp_all [bit]

def leftLane : Lane → Lane | A => B | B => A | C => C
def rightLane : Lane → Lane | A => A | B => C | C => B

theorem left_F (x : Name) (l : Lane) :
    bit (F x a b).1 l = bit x (leftLane l) := by cases x <;> cases l <;> decide

theorem right_F (x : Name) (l : Lane) :
    bit (F x b c).1 l = bit x (rightLane l) := by cases x <;> cases l <;> decide

theorem left_eligible (x : Name) : F x a b ≠ (x,a,b) ↔ bit x C = true := by
  cases x <;> decide

theorem right_eligible (x : Name) : F x b c ≠ (x,b,c) ↔ bit x A = true := by
  cases x <;> decide

/-- The order of the lifted vertices. C ascends, B descends, A ascends. -/
def pos (n i : Nat) : Lane → Nat
  | C => i
  | B => 2*n-1-i
  | A => 2*n+i

theorem pos_lt (n i : Nat) (hi : i < n) (l : Lane) : pos n i l < 3*n := by
  cases l <;> simp [pos] <;> omega

theorem pos_inj (n i j : Nat) (hi : i < n) (hj : j < n) (l m : Lane)
    (h : pos n i l = pos n j m) : i = j ∧ l = m := by
  cases l <;> cases m <;> simp [pos] at * <;> omega

theorem pos_surj (n t : Nat) (ht : t < 3*n) :
    ∃ i l, i < n ∧ pos n i l = t := by
  by_cases h : t < n
  · exact ⟨t, C, h, rfl⟩
  by_cases k : t < 2*n
  · exact ⟨2*n-1-t, B, by omega, by simp [pos]; omega⟩
  · exact ⟨t-2*n, A, by omega, by simp [pos]; omega⟩

abbrev Word := Nat → Name

def observe (n : Nat) (w : Word) (t : Nat) : Bool :=
  if t < n then bit (w t) C
  else if t < 2*n then bit (w (2*n-1-t)) B
  else bit (w (t-2*n)) A

theorem read_pos (n i : Nat) (hi : i < n) (w : Word) (l : Lane) :
    observe n w (pos n i l) = bit (w i) l := by
  cases l with
  | C => simp [pos, observe, hi]
  | A =>
    simp [pos, observe, show ¬2*n+i<n by omega, show ¬2*n+i<2*n by omega]
  | B =>
    simp [pos, observe, show ¬2*n-1-i < n by omega, show 2*n-1-i < 2*n by omega,
          show 2*n-1-(2*n-1-i) = i by omega]

theorem ends (n : Nat) (hn : 0 < n) (w : Word) :
    (F (w 0) a b ≠ (w 0,a,b) ↔ observe n w 0 = true) ∧
    (F (w (n-1)) b c ≠ (w (n-1),b,c) ↔ observe n w (3*n-1) = true) := by
  have h : 3*n-1 = pos n (n-1) A := by simp [pos]; omega
  rw [h, read_pos n (n-1) (by omega), left_eligible, right_eligible]
  simp [observe, hn]

inductive Contact
  | left | right | bulk (i : Nat)
  deriving DecidableEq, Repr
open Contact

def Legal (n : Nat) : Contact → Prop
  | left | right => 0 < n
  | bulk i => i+1 < n

/-- At each interior contact x meets a pair (y,y). Their new readings are
the resulting singleton and either member of the resulting equal pair. -/
def applyF (n : Nat) (w : Word) : Contact → Word
  | left => fun j => if j = 0 then (F (w 0) a b).1 else w j
  | right => fun j => if j = n-1 then (F (w (n-1)) b c).1 else w j
  | bulk i =>
    let t := F (w i) (w (i+1)) (w (i+1))
    fun j => if j = i then t.1 else if j = i+1 then t.2.1 else w j

def exchange (i j : Nat) :=
  if j = i then i+1 else if j = i+1 then i else j

theorem bulk_F (n : Nat) (w : Word) (i j : Nat) :
    applyF n w (bulk i) j = w (exchange i j) := by
  simp only [applyF, one_pair, exchange]
  by_cases h : j = i
  · simp [h]
  · by_cases g : j = i+1 <;> simp [h,g]

/-- The three lifted exchanges caused by one bulk event occur together. -/
def move (n : Nat) : Contact → Nat → Nat
  | left => exchange (2*n-1)
  | right => exchange (n-1)
  | bulk i => fun t => exchange (2*n+i) (exchange (2*n-2-i) (exchange i t))

theorem exchange_far (i j : Nat) (h : j < i ∨ i+1 < j) : exchange i j = j := by
  simp [exchange, show j ≠ i by omega, show j ≠ i+1 by omega]

theorem bulk_move (n i j : Nat) (hi : i+1 < n) (hj : j < n) (l : Lane) :
    move n (bulk i) (pos n j l) = pos n (exchange i j) l := by
  have hx : exchange i j < n := by
    by_cases h : j = i
    · simp [exchange,h,hi]
    by_cases g : j = i+1 <;> simp [exchange,h,g] <;> omega
  cases l with
  | C =>
    simp only [move, pos]
    rw [exchange_far (2*n-2-i) (exchange i j) (by omega), exchange_far (2*n+i) _ (by omega)]
  | A =>
    simp only [move, pos]
    rw [exchange_far i _ (by omega), exchange_far (2*n-2-i) _ (by omega)]
    by_cases h : j = i
    · simp [h,exchange,Nat.add_assoc]
    by_cases g : j = i+1
    · simp [g,exchange,Nat.add_assoc]
    rw [exchange_far _ (2*n+j) (by omega), exchange_far _ j (by omega)]
  | B =>
    simp only [move, pos]
    rw [exchange_far i _ (by omega)]
    have hb : exchange (2*n-2-i) (2*n-1-j) = 2*n-1-exchange i j := by
      by_cases h : j = i
      · rw [show 2*n-1-j = (2*n-2-i)+1 by omega]
        simp [h,exchange] <;> omega
      by_cases g : j = i+1
      · rw [show 2*n-1-j = (2*n-2-i) by omega]
        simp [g,exchange] <;> omega
      rw [exchange_far _ (2*n-1-j) (by omega), exchange_far _ j (by omega)]
    rw [hb, exchange_far _ _ (by omega)]


theorem wall_left (n j : Nat) (hj : j < n) (l : Lane) :
    move n left (pos n j l) = pos n j (if j = 0 then leftLane l else l) := by
  by_cases h : j = 0
  · subst j
    have hu : 2*n-1+1 = 2*n := by omega
    cases l <;> simp [move, pos, exchange, leftLane, hu, show 2*n ≠ 2*n-1 by omega,
                       show 0 ≠ 2*n-1 by omega, show 0 ≠ 2*n by omega]
  · simp only [move, ite_eq_right h]
    cases l <;> simp only [pos] <;> rw [exchange_far _ _ (by omega)]

theorem wall_right (n j : Nat) (hj : j < n) (l : Lane) :
    move n right (pos n j l) = pos n j (if j = n-1 then rightLane l else l) := by
  by_cases h : j = n-1
  · subst j
    have hu : n-1+1 = n := by omega
    cases l <;> simp [move, pos, exchange, rightLane, hu, show n ≠ n-1 by omega,
      show 2*n-1-(n-1)=n by omega, show 2*n+(n-1) ≠ n by omega,
      show 2*n ≠ 0 by omega]
  · simp only [move, ite_eq_right h]
    cases l <;> simp only [pos] <;> rw [exchange_far _ _ (by omega)]

theorem exchange_lt (i j n : Nat) (hi : i+1 < n) (hj : j < n) :
    exchange i j < n := by
  by_cases h : j = i
  · simp [exchange,h,hi]
  by_cases g : j = i+1 <;> simp [exchange,h,g] <;> omega

theorem lift (n : Nat) (w : Word) (e : Contact) (he : Legal n e)
    (t : Nat) (ht : t < 3*n) :
    observe n (applyF n w e) t = observe n w (move n e t) := by
  obtain ⟨j,l,hj,rfl⟩ := pos_surj n t ht
  rw [read_pos n j hj]
  cases e with
  | left =>
    rw [wall_left n j hj, read_pos n j hj]
    by_cases h : j = 0 <;> simp [applyF, h, left_F]
  | right =>
    rw [wall_right n j hj, read_pos n j hj]
    by_cases h : j = n-1 <;> simp [applyF, h, right_F]
  | bulk i =>
    rw [bulk_move n i j he hj, read_pos n _ (exchange_lt _ _ n he hj), bulk_F]

theorem move_lt (n : Nat) (e : Contact) (he : Legal n e)
    (t : Nat) (ht : t < 3*n) : move n e t < 3*n := by
  obtain ⟨j,l,hj,rfl⟩ := pos_surj n t ht
  cases e with
  | left =>
    rw [wall_left n j hj]
    exact pos_lt n j hj _
  | right =>
    rw [wall_right n j hj]
    exact pos_lt n j hj _
  | bulk i =>
    rw [bulk_move n i j he hj]
    exact pos_lt n _ (exchange_lt i j n he hj) _

def run (n : Nat) (w : Word) (es : List Contact) := es.foldl (applyF n) w


theorem trace_lt (n : Nat) (es : List Contact) (h : ∀ e ∈ es, Legal n e)
    (t : Nat) (ht : t < 3*n) : es.foldr (move n) t < 3*n := by
  induction es with
  | nil => exact ht
  | cons e es ih =>
    exact move_lt n e (h e (by simp)) _ (ih (fun a ha => h a (by simp [ha])))

theorem trace_lift (n : Nat) (es : List Contact) (w : Word) (h : ∀ e ∈ es, Legal n e)
    (t : Nat) (ht : t < 3*n) :
    observe n (run n w es) t = observe n w (es.foldr (move n) t) := by
  induction es generalizing w with
  | nil => rfl
  | cons e es ih =>
    have hs : ∀ a ∈ es, Legal n a := fun a ha => h a (by simp [ha])
    show observe n (run n (applyF n w e) es) t =
        observe n w (move n e (es.foldr (move n) t))
    rw [ih _ hs, lift n _ e (h e (by simp)) _ (trace_lt n es hs t ht)]


/-- The set of left indices of the ordinary path edges owned by a contact. -/
def Owns (n t : Nat) : Contact → Prop
  | left => t = 2*n-1
  | right => t = n-1
  | bulk i => t = i ∨ t = 2*n-2-i ∨ t = 2*n+i

theorem unique_owner (n t : Nat) (ht : t+1 < 3*n) :
    ∃ e, Legal n e ∧ Owns n t e ∧ ∀ e', Legal n e' → Owns n t e' → e' = e := by
  have uniq : ∀ e e', Legal n e → Owns n t e → Legal n e' → Owns n t e' → e' = e := by
    intro e e'
    cases e <;> cases e' <;> simp [Owns, Legal] <;> omega
  have ex : ∃ e, Legal n e ∧ Owns n t e := by
    by_cases h : t+1 < n
    · exact ⟨bulk t, h, Or.inl rfl⟩
    by_cases g : t = n-1
    · exact ⟨right, show 0<n by omega, g⟩
    by_cases p : t+1 < 2*n
    · exact ⟨bulk (2*n-2-t), show 2*n-2-t+1 < n by omega,
          Or.inr (Or.inl (show t=2*n-2-(2*n-2-t) by omega))⟩
    by_cases k : t = 2*n-1
    · exact ⟨left, show 0<n by omega, k⟩
    exact ⟨bulk (t-2*n), show t-2*n+1<n by omega,
          Or.inr (Or.inr (show t=2*n+(t-2*n) by omega))⟩
  obtain ⟨e,he,ho⟩ := ex
  exact ⟨e,he,ho,fun e' => uniq e e' he ho⟩

theorem bulk_split (n i t : Nat) (hi : i+1<n) :
    move n (bulk i) t =
      if t < n then exchange i t else
      if t < 2*n then exchange (2*n-2-i) t else exchange (2*n+i) t := by
  by_cases h : t < n
  · have hx := exchange_lt i t n hi h
    simp only [move, ite_eq_left h]
    rw [exchange_far (2*n-2-i) _ (by omega), exchange_far _ _ (by omega)]
  by_cases k : t < 2*n
  · have hx := exchange_lt (2*n-2-i) t (2*n) (by omega) k
    simp only [move, ite_eq_right h, ite_eq_left k]
    rw [exchange_far i t (by omega), exchange_far (2*n+i) _ (by omega)]
  · simp only [move, ite_eq_right h, ite_eq_right k]
    rw [exchange_far i t (by omega), exchange_far (2*n-2-i) _ (by omega)]

theorem ex_step (i t : Nat) :
    (exchange i t = t+1 ↔ t = i) ∧
    (exchange i t + 1 = t ↔ t = i+1) ∧
    (exchange i t = t ∨ t = i ∨ t = i+1) := by
  by_cases h : t=i
  · simp [h, exchange] <;> omega
  by_cases k : t=i+1
  · simp [k, exchange] <;> omega
  · simp [exchange,h,k]

theorem path_step (n : Nat) (e : Contact) (he : Legal n e) (t : Nat) :
    (move n e t = t+1 ↔ Owns n t e) ∧
    (move n e t + 1 = t ↔ 0<t ∧ Owns n (t-1) e) ∧
    (move n e t = t ∨ move n e t = t+1 ∨ move n e t + 1 = t) := by
  cases e with
  | left =>
    have h := ex_step (2*n-1) t
    simp only [move, Owns]
    omega
  | right =>
    have h := ex_step (n-1) t
    simp only [move, Owns]
    omega
  | bulk i =>
    have hi : i+1<n := he
    rw [bulk_split n i t hi]
    simp only [Owns]
    by_cases h : t < n
    · simp only [ite_eq_left h]
      have hh := ex_step i t
      omega
    by_cases k : t < 2*n
    · simp only [ite_eq_right h, ite_eq_left k]
      have hh := ex_step (2*n-2-i) t
      omega
    · simp only [ite_eq_right h, ite_eq_right k]
      have hh := ex_step (2*n+i) t
      omega

instance ownsDec (n t : Nat) (e : Contact) : Decidable (Owns n t e) := by
  cases e <;> simp only [Owns] <;> infer_instance

/-- Integer-valued bit, to give a concrete linear-generator statement. -/
def value (n : Nat) (w : Word) (t : Nat) : Int := if observe n w t then 1 else 0

def plusRate (n t : Nat) (r : Contact → Int) (e : Contact) :=
  if Owns n t e then r e else 0

def minusRate (n t : Nat) (r : Contact → Int) (e : Contact) :=
  if 0 < t ∧ Owns n (t-1) e then r e else 0

theorem edge_delta (n t : Nat) (ht : t < 3*n) (w : Word)
    (r : Contact → Int) (e : Contact) (he : Legal n e) :
    r e * (value n (applyF n w e) t - value n w t) =
      plusRate n t r e * (value n w (t+1) - value n w t) +
      minusRate n t r e * (value n w (t-1) - value n w t) := by
  have h : value n (applyF n w e) t = value n w (move n e t) := by
    simp only [value, lift n w e he t ht]
  rw [h]
  obtain ⟨p,q,m⟩ := path_step n e he t
  rcases m with k | k | k
  · have a : ¬ Owns n t e := fun ha => by have := p.mpr ha; omega
    have b : ¬ (0<t ∧ Owns n (t-1) e) := fun hb => by have := q.mpr hb; omega
    simp [plusRate,minusRate,a,b,k]
  · have a := p.mp k
    have b : ¬ (0<t ∧ Owns n (t-1) e) := fun hb => by have := q.mpr hb; omega
    simp [plusRate,minusRate,a,b,k]
  · have a : ¬ Owns n t e := fun ha => by have := p.mpr ha; omega
    have b := q.mp k
    have d : move n e t = t-1 := by omega
    simp [plusRate,minusRate,a,b,d]

/-- Generator on one observation, for any finite list of legal contacts.
Each bulk event supplies its rate to three edges. -/
theorem generator (n t : Nat) (ht : t < 3*n) (w : Word)
    (r : Contact → Int) (es : List Contact) (h : ∀ e ∈ es, Legal n e) :
    (es.map (fun e => r e * (value n (applyF n w e) t - value n w t))).sum =
      (es.map (plusRate n t r)).sum * (value n w (t+1) - value n w t) +
      (es.map (minusRate n t r)).sum * (value n w (t-1) - value n w t) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := h e (by simp)
    have hs : ∀ a ∈ es, Legal n a := fun a ha => h a (by simp [ha])
    simp only [List.map_cons, List.sum_cons, edge_delta n t ht w r e he, ih hs, Int.add_mul]
    omega

theorem no_top_edge (n : Nat) (hn : 0<n) (e : Contact) (he : Legal n e) :
    ¬ Owns n (3*n-1) e := by
  cases e <;> simp only [Owns,Legal] at * <;> omega

theorem opposite_pair (x y : Name) : F y y x = (x,x,y) := by
  cases x <;> cases y <;> decide

theorem reverse_left (x : Name) : F x b a ≠ (x,b,a) ↔ bit x C = true := by
  cases x <;> decide
theorem reverse_right (x : Name) : F x c b ≠ (x,c,b) ↔ bit x A = true := by
  cases x <;> decide


theorem speed (n : Nat) (es : List Contact) (h : ∀ e ∈ es, Legal n e)
    (t : Nat) :
    es.foldr (move n) t ≤ t + es.length ∧ t ≤ es.foldr (move n) t + es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := h e (by simp)
    have hs := ih (fun a ha => h a (by simp [ha]))
    have m := (path_step n e he (es.foldr (move n) t)).2.2
    simp only [List.foldr_cons,List.length_cons]
    omega

/-- Trace the signal backwards through a contact word, from output position s.
There is exactly one length-k word reaching input position s+k. -/
theorem unique_fastest (n s k : Nat) (ht : s+k < 3*n) :
    ∃ es : List Contact, (∀ e ∈ es, Legal n e) ∧ es.length = k ∧
      es.foldr (move n) s = s+k ∧
      ∀ xs : List Contact, (∀ e ∈ xs, Legal n e) → xs.length = k →
        xs.foldr (move n) s = s+k → xs = es := by
  induction k with
  | zero =>
    refine ⟨[], by simp, rfl, rfl, ?_⟩
    intro xs _ hx _
    exact List.eq_nil_of_length_eq_zero hx
  | succ k ih =>
    obtain ⟨es,hes,hlen,hmv,hu⟩ := ih (by omega)
    obtain ⟨e,he,ho,heu⟩ := unique_owner n (s+k) (by omega)
    have fwd := (path_step n e he (s+k)).1.mpr ho
    refine ⟨e::es, ?_, by simp [hlen], ?_, ?_⟩
    · simp [he]; exact hes
    · simp only [List.foldr_cons,hmv,fwd,Nat.add_succ]
    · rintro (_ | ⟨x,xs⟩) hl hk hv
      · simp at hk
      have hx := hl x (by simp)
      have hs : ∀ a ∈ xs, Legal n a := fun a ha => hl a (by simp [ha])
      simp only [List.length_cons] at hk
      simp only [List.foldr_cons] at hv
      have bound := (speed n xs hs s).1
      have step := (path_step n x hx (xs.foldr (move n) s)).2.2
      have key : xs.foldr (move n) s = s+k := by omega
      have owner : Owns n (s+k) x := by
        apply (path_step n x hx (s+k)).1.mp
        rw [key] at hv
        exact hv
      rw [heu x hx owner, hu xs hs (by omega) key]



#print axioms involution
#print axioms one_pair
#print axioms opposite_pair
#print axioms two_names
#print axioms fixed_pair
#print axioms insensitive
#print axioms parity
#print axioms injective
#print axioms left_F
#print axioms right_F
#print axioms ends
#print axioms reverse_left
#print axioms reverse_right
#print axioms pos_inj
#print axioms pos_surj
#print axioms bulk_F
#print axioms lift
#print axioms trace_lift
#print axioms unique_owner
#print axioms path_step
#print axioms no_top_edge
#print axioms generator
#print axioms speed
#print axioms unique_fastest

end Folded
