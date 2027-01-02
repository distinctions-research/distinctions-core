module

public import Init

@[expose] public section

/-
Strict local reattachment on a material path, independent of the alphabet.
Body labels are proof variables. No rule tests them. All four cases require
two distinct names and give the bodywise F update before reattachment.
-/

namespace Renewal
variable {B N : Type}
abbrev Row (B N : Type) := List (B × N)

inductive Step : Row B N → Row B N → Prop where
  | leftRev {a b : N} {x y z : B} {t : Row B N} (h : a ≠ b) :
      Step ((x,a)::(y,a)::(z,b)::t) ((z,a)::(y,b)::(x,b)::t)
  | leftRot {a b : N} {x y z : B} {t : Row B N} (h : a ≠ b) :
      Step ((x,a)::(y,a)::(z,b)::t) ((z,a)::(x,b)::(y,b)::t)
  | rightRev {a b : N} {x y z : B} {t : Row B N} (h : a ≠ b) :
      Step ((x,a)::(y,b)::(z,b)::t) ((z,a)::(y,a)::(x,b)::t)
  | rightRot {a b : N} {x y z : B} {t : Row B N} (h : a ≠ b) :
      Step ((x,a)::(y,b)::(z,b)::t) ((y,a)::(z,a)::(x,b)::t)
  | keep {u v : Row B N} {q : B × N} (s : Step u v) : Step (q::u) (q::v)

theorem Step.inverse {u v : Row B N} (s : Step u v) : Step v u := by
  induction s with
  | leftRev h => exact .rightRev h
  | rightRev h => exact .leftRev h
  | leftRot h => exact .rightRot h
  | rightRot h => exact .leftRot h
  | keep _ ih => exact .keep ih

inductive Reach : Row B N → Row B N → Prop where
  | refl {u} : Reach u u
  | move {u v w} (s : Step u v) (p : Reach v w) : Reach u w

theorem Reach.inverse {u v : Row B N} (p : Reach u v) : Reach v u := by
  suffices ∀ w, Reach u w → Reach v w from this u .refl
  induction p with
  | refl => exact fun _ q => q
  | move s _ ih => exact fun w q => ih w (.move s.inverse q)

theorem Reach.trans {u v w : Row B N} (p : Reach u v) (q : Reach v w) : Reach u w := by
  induction p with
  | refl => exact q
  | move s _ ih => exact .move s (ih q)

theorem Reach.prefix (l : Row B N) {u v : Row B N} (p : Reach u v) :
    Reach (l ++ u) (l ++ v) := by
  induction l with
  | nil => exact p
  | cons a l ih =>
    change Reach (a::(l++u)) (a::(l++v))
    generalize l ++ u = u', l ++ v = v' at ih ⊢
    induction ih with
    | refl => exact .refl
    | move s _ ih => exact .move (.keep s) ih

variable {a b c d : N} {x y z w v r : B} {t : Row B N}

/-- Two different strict outcomes exchange the source pair and restore all names. -/
theorem pairSwap (h : a ≠ b) :
    Reach ((x,a)::(y,a)::(z,b)::t) ((y,a)::(x,a)::(z,b)::t) :=
  .move (.leftRev h) (.move (.rightRot h) .refl)

def five (a b c : N) (x y z w v : B) (t : Row B N) : Row B N :=
  (x,a)::(y,a)::(z,a)::(w,b)::(v,c)::t

theorem loopBC (h : a ≠ b) :
    Reach (five a b c x y z w v t) (five a b c x z y w v t) :=
  .move (.keep (.leftRev h)) (.move (.keep (.rightRot h)) .refl)

theorem loopAD (h : a ≠ b) :
    Reach (five a b c x y z w v t) (five a b c w y z x v t) :=
  .move (.keep (.leftRev h))
    (.move (.leftRev h) (.move (.rightRot h) (.move (.keep (.rightRev h)) .refl)))

theorem loopACE (h : a ≠ b) (g : b ≠ c) :
    Reach (five a b c x y z w v t) (five a b c v y x w z t) :=
  .move (.keep (.leftRev h))
    (.move (.leftRev h)
      (.move (.keep (.keep (.leftRev g)))
        (.move (.rightRev h)
          (.move (.keep (.keep (.rightRev g)))
            (.move (.keep (.rightRev h)) .refl)))))

/-- Extra hole. Only pivots 2 and 1 act. The incoming sixth body remains sixth. -/
theorem slideZero (h : a ≠ b) :
    Reach (five a b c x y z w v ((r,d)::t)) ((z,a)::five b c d w x y v r t) :=
  .move (.keep (.leftRev h)) (.move (.leftRev h) .refl)

/-- Extra agreement. Only pivots 4 and 3 act. The incoming sixth body goes to rank 4. -/
theorem slideOne (h : a ≠ b) (g : b ≠ c) :
    Reach (five a b c x y z w v ((r,c)::t)) ((x,a)::five a b c y v r z w t) :=
  .move (.keep (.keep (.keep (.rightRev g))))
    (.move (.keep (.keep (.rightRev h))) .refl)


theorem loopAB (h : a ≠ b) (g : b ≠ c) :
    Reach (five a b c x y z w v t) (five a b c y x z w v t) :=
  (loopACE h g).trans ((loopBC h).trans (loopACE h g).inverse)

theorem loopAC (h : a ≠ b) (g : b ≠ c) :
    Reach (five a b c x y z w v t) (five a b c z y x w v t) :=
  (loopAB h g).trans ((loopBC h).trans (loopAB h g))

theorem loopCD (h : a ≠ b) (g : b ≠ c) :
    Reach (five a b c x y z w v t) (five a b c x y w z v t) :=
  (loopAD h).trans ((loopAC h g).trans (loopAD h))

theorem loopAE (h : a ≠ b) (g : b ≠ c) :
    Reach (five a b c x y z w v t) (five a b c v y z w x t) :=
  (loopACE h g).trans ((loopAC h g).trans (loopACE h g).inverse)

theorem loopDE (h : a ≠ b) (g : b ≠ c) :
    Reach (five a b c x y z w v t) (five a b c x y z v w t) :=
  (loopAD h).trans ((loopAE h g).trans (loopAD h))

private theorem permByExchanges {xs ys : List B} (p : xs.Perm ys)
    (f : List B → Row B N)
    (h : ∀ (l : List B) (x y : B) (r : List B), (l ++ x :: y :: r).length = xs.length →
      Reach (f (l ++ x :: y :: r)) (f (l ++ y :: x :: r))) :
    Reach (f xs) (f ys) := by
  induction p generalizing f with
  | nil => exact .refl
  | cons x _ ih =>
      apply ih (fun s => f (x::s))
      intro l a b r eq
      apply h (x::l) a b r
      simp [eq]
  | swap x y l => exact h [] y x l rfl
  | trans q _ ih jh =>
      apply (ih f h).trans
      apply jh
      intro l a b r eq
      exact h l a b r (eq.trans q.length_eq.symm)

/-- Every permutation on a 1100 block is realized by strict events on this block.
The prefix and suffix are unchanged. The case a = c needs no special treatment. -/
theorem fullFive (h : a ≠ b) (g : b ≠ c) {xs ys : List B}
    (len : xs.length = 5) (p : xs.Perm ys) (pre post : Row B N) :
    Reach (pre ++ (xs.zip [a,a,a,b,c] ++ post))
          (pre ++ (ys.zip [a,a,a,b,c] ++ post)) := by
  apply Reach.prefix
  apply permByExchanges p (fun s => s.zip [a,a,a,b,c] ++ post)
  intro l X Y r eq
  rw [len] at eq
  simp only [List.length_append, List.length_cons] at eq
  cases l with
  | nil =>
      obtain ⟨u,v,w,rfl⟩ : ∃ u v w, r = [u,v,w] := by
        cases r <;> simp_all
        rename_i r
        cases r <;> simp_all
        rename_i r
        cases r <;> simp_all
      exact loopAB h g
  | cons u l =>
      cases l with
      | nil =>
          obtain ⟨v,w,rfl⟩ : ∃ v w, r = [v,w] := by
            cases r <;> simp_all
            rename_i r
            cases r <;> simp_all
            rw [← List.length_eq_zero_iff]
            omega
          exact loopBC h
      | cons v l =>
          cases l with
          | nil =>
              obtain ⟨w,rfl⟩ : ∃ w, r = [w] := by
                cases r <;> simp_all
                rw [← List.length_eq_zero_iff]
                omega
              exact loopCD h g
          | cons w l =>
              have el : l = [] := by simp only [List.length_cons] at eq; simpa using
                (show l.length = 0 by omega)
              have er : r = [] := by simp only [List.length_cons] at eq; simpa using
                (show r.length = 0 by omega)
              subst l r
              exact loopDE h g



private theorem afterZero (x y w v r : B) (l : List B) :
    (w::x::y::v::r::l).Perm (x::y::w::v::r::l) :=
  (List.perm_append_comm (l₁:=[w]) (l₂:=[x,y])).append_right (v::r::l)

private theorem afterOne (y z w v r : B) (l : List B) :
    (y::v::r::z::w::l).Perm (y::z::w::v::r::l) :=
  .cons y ((List.perm_append_comm (l₁:=[v,r]) (l₂:=[z,w])).append_right l)

private theorem atLeastThree {s : List B} (h : 3 ≤ s.length) :
    ∃ i j k t, s = i::j::k::t := by
  cases s with
  | nil => contradiction
  | cons i s =>
    cases s with
    | nil => contradiction
    | cons j s =>
      cases s with
      | nil => contradiction
      | cons k t => exact ⟨i,j,k,t,rfl⟩

/-- A 1100 prefix suffices to permute an arbitrarily long remainder, leaving
all names at their starting ranks. The proof slides, acts, then slides back. -/
theorem fullWindow (h : a ≠ b) (g : b ≠ c) (ns : List N) {xs ys : List B}
    (len : xs.length = ns.length + 5) (p : xs.Perm ys) :
    Reach (xs.zip (a::a::a::b::c::ns)) (ys.zip (a::a::a::b::c::ns)) := by
  induction ns generalizing a b c xs ys with
  | nil => simpa using fullFive h g len p [] []
  | cons d ns ih =>
    apply permByExchanges p (fun s => s.zip (a::a::a::b::c::d::ns))
    intro l X Y R eq
    rw [len] at eq
    cases l with
    | nil =>
      obtain ⟨z,w,v,s,rfl⟩ := atLeastThree (s:=R) (by simp at eq; omega)
      exact loopAB h g
    | cons x l =>
      cases l with
      | nil =>
        obtain ⟨w,v,r,s,rfl⟩ := atLeastThree (s:=R) (by simp at eq; omega)
        exact loopBC h
      | cons y l =>
        cases l with
        | nil =>
          cases R with
          | nil => simp at eq
          | cons v s => exact loopCD h g
        | cons z L =>
          have len' : (L ++ X::Y::R).length = ns.length + 3 := by
            simp at eq ⊢
            omega
          have perm := (List.Perm.swap Y X R).append_left L
          have len'' := perm.length_eq.symm.trans len'
          obtain ⟨w,v,r,S,e⟩ := atLeastThree (s:=L ++ X::Y::R) (by omega)
          obtain ⟨w',v',r',S',e'⟩ := atLeastThree (s:=L ++ Y::X::R) (by omega)
          change Reach ((x::y::z::(L ++ X::Y::R)).zip _)
                       ((x::y::z::(L ++ Y::X::R)).zip _)
          rw [e, e'] at perm ⊢
          rw [e] at len'
          simp at len'
          by_cases hc : c = d
          · subst d
            have p' := (afterOne y z w v r S).trans
              ((perm.cons z |>.cons y).trans (afterOne y z w' v' r' S').symm)
            have H := ih h g (by simp [len']) p'
            exact (slideOne h g).trans
              ((H.prefix [(x,a)]).trans (slideOne h g).inverse)
          · have p' := (afterZero x y w v r S).trans
              ((perm.cons y |>.cons x).trans (afterZero x y w' v' r' S').symm)
            have H := ih g hc (by simp [len']) p'
            exact (slideZero h).trans
              ((H.prefix [(z,a)]).trans (slideZero h).inverse)


/-- Adjacent strict bit swaps cannot fire at i,j,i in succession.
After the first two exchanges, local bits (x,y,z) become (y,z,x). -/
theorem noReturn {x y z : Bool} (first : x ≠ y) (second : x ≠ z) : y = z := by
  cases x <;> cases y <;> cases z <;> simp_all

/-- For disjoint active edges, the return remains enabled. -/
theorem disjointReturn {x y z w : Bool} (f : x ≠ y) (g : z ≠ w) :
    (x ≠ y) ∧ (z ≠ w) ∧ (y ≠ x) := ⟨f,g,Ne.symm f⟩

/-- Swapping a neighbor's unequal bits toggles this edge's active indicator. -/
theorem toggle {x y z : Bool} (h : y ≠ z) : (x ≠ z) ↔ ¬ (x ≠ y) := by
  cases x <;> cases y <;> cases z <;> simp_all


section Prep


/-- True on equality. -/
def agreements [DecidableEq N] : List N → List Bool
  | a::b::t => decide (a = b) :: agreements (b::t)
  | _ => []

private def Allows (B : Type) (s t : List N) : Prop :=
  s.length = t.length ∧ ∀ xs : List B, xs.length = s.length →
    ∃ ys, xs.Perm ys ∧ Reach (xs.zip s) (ys.zip t)

private theorem Allows.refl (B : Type) (s : List N) : Allows B s s :=
  ⟨rfl, fun xs _ => ⟨xs, .refl _, .refl⟩⟩

private theorem Allows.cons {s t : List N} (a : N) (f : Allows B s t) :
    Allows B (a::s) (a::t) := by
  refine ⟨by simp [f.1], ?_⟩
  rintro (_|⟨x,xs⟩) h
  · simp at h
  · obtain ⟨ys,p,q⟩ := f.2 xs (by simpa using h)
    exact ⟨x::ys, p.cons x, q.prefix [(x,a)]⟩

private theorem Allows.trans {s t w : List N} (f : Allows B s t) (g : Allows B t w) :
    Allows B s w := by
  refine ⟨f.1.trans g.1, ?_⟩
  intro xs len
  obtain ⟨ys,p,q⟩ := f.2 xs len
  obtain ⟨zs,u,v⟩ := g.2 ys (p.length_eq.symm.trans (len.trans f.1))
  exact ⟨zs,p.trans u,q.trans v⟩

private theorem reverseThree {x y z : B} {l : List B} :
    (x::y::z::l).Perm (z::y::x::l) :=
  (List.Perm.swap y x _).trans ((List.Perm.cons y (.swap z x l)).trans (.swap z y _))

private theorem Allows.left {s : List N} (h : a ≠ b) :
    Allows B (a::a::b::s) (a::b::b::s) := by
  refine ⟨rfl, ?_⟩
  intro xs hlen
  obtain ⟨x,y,z,t,rfl⟩ := atLeastThree (s:=xs) (by simp [hlen])
  exact ⟨z::y::x::t,reverseThree,.move (.leftRev h) .refl⟩

private theorem Allows.right {s : List N} (h : a ≠ b) :
    Allows B (a::b::b::s) (a::a::b::s) := by
  refine ⟨rfl, ?_⟩
  intro xs hlen
  obtain ⟨x,y,z,t,rfl⟩ := atLeastThree (s:=xs) (by simp [hlen])
  exact ⟨z::y::x::t,reverseThree,.move (.rightRev h) .refl⟩

variable [DecidableEq N]

private theorem seek (B : Type) {bs cs : List Bool} (p : bs.Perm cs)
    {s : List N} (h : agreements s = bs) :
    ∃ t, agreements t = cs ∧ t.head? = s.head? ∧ Allows B s t := by
  induction p generalizing s with
  | nil => exact ⟨s,h,rfl,.refl B s⟩
  | trans _ _ ih jh =>
      obtain ⟨t,u,v,f⟩ := ih h
      obtain ⟨w,u',v',g⟩ := jh u
      exact ⟨w,u',v'.trans v,f.trans g⟩
  | cons x _ ih =>
      rcases s with _|⟨a,_|⟨b,s⟩⟩ <;> try contradiction
      simp only [agreements,List.cons.injEq] at h
      obtain ⟨t,u,v,f⟩ := ih h.2
      cases t with
      | nil => contradiction
      | cons b' t =>
        simp only [List.head?_cons,Option.some.injEq] at v
        subst b'
        exact ⟨a::b::t,by rw [agreements,h.1,u],rfl,f.cons a⟩
  | swap x y l =>
      rcases s with _|⟨a,_|⟨b,_|⟨c,s⟩⟩⟩ <;> simp [agreements] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      by_cases f : a = b
      · subst b
        by_cases g : a = c
        · subst c
          exact ⟨a::a::a::s,rfl,rfl,.refl B _⟩
        · exact ⟨a::c::c::s,by simp [agreements,g],rfl,.left g⟩
      · by_cases g : b = c
        · subst c
          exact ⟨a::a::b::s,by simp [agreements,f],rfl,.right f⟩
        · exact ⟨a::b::c::s,by simp [agreements,f,g],rfl,.refl B _⟩


private theorem gather {l : List Bool} (h : 2 ≤ l.count true) (g : 2 ≤ l.count false) :
    ∃ t, l.Perm (true :: true :: false :: false :: t) := by
  refine ⟨List.replicate (l.count true - 2) true ++
    List.replicate (l.count false - 2) false, List.perm_iff_count.mpr ?_⟩
  intro bit
  cases bit <;> simp [List.count_replicate] <;> omega

/-- All material permutations at the initial name word, with strict encounters
only. The starting word can have its two agreements and two holes anywhere. -/
theorem arbitraryRows {ns : List N} {xs ys : List B}
    (ones : 2 ≤ (agreements ns).count true) (zeros : 2 ≤ (agreements ns).count false)
    (len : xs.length = ns.length) (p : xs.Perm ys) :
    Reach (xs.zip ns) (ys.zip ns) := by
  obtain ⟨tail,ord⟩ := gather ones zeros
  obtain ⟨t,ht,_,f⟩ := seek B ord (s:=ns) rfl
  rcases t with _|⟨a,_|⟨u,_|⟨v,_|⟨b,_|⟨c,t⟩⟩⟩⟩⟩ <;> simp [agreements] at ht
  obtain ⟨e1,e2,g1,g2,_⟩ := ht
  subst u v
  obtain ⟨xs',px,qx⟩ := f.2 xs len
  obtain ⟨ys',py,qy⟩ := f.2 ys (p.length_eq.symm.trans len)
  have len' := px.length_eq.symm.trans (len.trans f.1)
  have step := fullWindow g1 g2 t (by simpa using len') (px.symm.trans (p.trans py))
  exact qx.trans (step.trans qy.inverse)

end Prep
end Renewal
