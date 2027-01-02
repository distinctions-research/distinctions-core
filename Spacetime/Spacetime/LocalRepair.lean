module

public import Spacetime.G23
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card

/-!
# Exact transport distance in the binary neighbor model

For distinct endpoints at distance d, even realizing their joint flip on a
single chosen state costs at least 2(d+1) moves. A word of this length works
on all states. Neither the start nor the finish has to be at all hubs.
Every longer even length can also be realized. No odd length can.
The bound concerns words in the generators, independently of amplitudes.
-/

@[expose] public section
namespace G23.Transport

open Finset
variable {V : Type} [DecidableEq V] (G : Graph V)

def arms (s : State V) : V → Bool := fun x => (s x).1

def bit (v : Bool) : ZMod 2 := if v then 1 else 0

/-- Read the first bits and the parity of a finite set of second bits. -/
def read (S : Finset V) (s : State V) :=
  (arms s, ∑ x ∈ S, bit (s x).2)

theorem pair_read (S : Finset V) (i j : V) (s : State V) :
    read S (pair i j s) = (arms s, (read S s).2 + bit (decide (i ∈ S)) +
      bit (decide (j ∈ S))) := by
  have add (a b c : Bool) : bit (a ^^ (b ^^ c)) = bit a + bit b + bit c := by
    revert a b c
    decide
  have sum (k : V) : (∑ x ∈ S, bit (decide (x = k))) = bit (decide (k ∈ S)) := by
    simp [bit]
  change (arms s, ∑ x ∈ S, bit ((s x).2 ^^ (decide (x = i) ^^ decide (x = j)))) =
    (arms s, (∑ x ∈ S, bit (s x).2) + _ + _)
  simp only [add, sum_add_distrib, sum]

theorem run_pair (i j : V) (s : State V) (w : List V) :
    run G (pair i j s) w = pair i j (run G s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih =>
    change run G (T G k (pair i j s)) w = pair i j (run G (T G k s) w)
    rw [show T G k (pair i j s) = pair i j (T G k s) from central G k s _, ih]

theorem swap (S : Finset V) (i j : V) (s : State V) (v : List V)
    (edge : G.edge i j = true → (i ∈ S ↔ j ∈ S)) :
    read S (run G (T G j (T G i s)) v) = read S (run G (T G i (T G j s)) v) := by
  by_cases h : i = j
  · subst j; rfl
  have e := square G i j h (T G i (T G j s))
  rw [involution, involution] at e
  rw [e]
  split
  next he =>
    rw [run_pair, pair_read]
    have heq : decide (i ∈ S) = decide (j ∈ S) := by simp [edge he]
    rw [heq, add_assoc, show ∀ x, bit x + bit x = 0 by decide, add_zero]
    rfl
  next => rfl

/-- Slide an occurrence across a prefix. Every interchanged pair is
either nonadjacent or contributes an even number of flips on this cut. -/
theorem slide (S : Finset V) (i : V) (s : State V) (u v : List V)
    (clean : ∀ j ∈ u, G.edge i j = true → (i ∈ S ↔ j ∈ S)) :
    read S (run G (T G i s) (u ++ v)) =
      read S (run G (T G i (run G s u)) v) := by
  induction u generalizing s with
  | nil => rfl
  | cons j u ih =>
    exact (swap G S i j s (u ++ v) (clean j (by simp))).trans
      (ih (T G j s) (fun k hk => clean k (by simp [hk])))

theorem absent (s : State V) (x : V) (w : List V) (hx : x ∉ w) :
    arms (run G s w) x = arms s x := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih =>
    simp only [List.mem_cons, not_or] at hx
    change arms (run G (T G i s) w) x = _
    rw [ih _ hx.2]
    simp [arms,T,hx.1]

/-- Every closed arm word uses each visited vertex at least twice in
aggregate, and conserves second-bit parity on every cut it never crosses. -/
theorem closed (S : Finset V) (s : State V) (w : List V)
    (restored : arms (run G s w) = arms s)
    (clean : ∀ i ∈ w, ∀ j ∈ w, G.edge i j = true → (i ∈ S ↔ j ∈ S)) :
    2 * w.toFinset.card ≤ w.length ∧ read S (run G s w) = read S s ∧ w.length % 2 = 0 := by
  induction w using WellFounded.induction (measure (fun w : List V => w.length)).wf with
  | h w ih =>
    cases w with
    | nil => simp [run]
    | cons i w =>
      have hi : i ∈ w := by
        by_contra h
        have eq := congrFun restored i
        change arms (run G (T G i s) w) i = _ at eq
        rw [absent G _ _ _ h] at eq
        simp [arms,T] at eq
      obtain ⟨u,v,rfl⟩ := List.append_of_mem hi
      have eq := slide G S i s u (i :: v) (fun j hj => clean i (by simp) j (by simp [hj]))
      change read S (run G s (i :: (u ++ i :: v))) =
        read S (run G (T G i (T G i (run G s u))) v) at eq
      rw [involution, show run G (run G s u) v = run G s (u ++ v) by
        simp only [run,List.foldl_append]] at eq
      have short : arms (run G s (u ++ v)) = arms s :=
        (congrArg Prod.fst eq).symm.trans restored
      have sub (x : V) (h : x ∈ u ++ v) : x ∈ i :: (u ++ i :: v) := by
        simp only [List.mem_cons, List.mem_append] at *
        exact h.elim (fun hx => .inr (.inl hx)) fun hx => .inr (.inr (.inr hx))
      obtain ⟨len, parity, even⟩ := ih (u ++ v)
        (by change (u ++ v).length < (i :: (u ++ i :: v)).length; simp) short
        (fun j hj k hk => clean j (sub j hj) k (sub k hk))
      refine ⟨?_, eq.trans parity,
        by simp only [List.length_cons,List.length_append] at even ⊢; omega⟩
      have sets : (i :: (u ++ i :: v)).toFinset = insert i (u ++ v).toFinset := by
        ext x
        simp
      rw [sets]
      have bound := card_insert_le i (u ++ v).toFinset
      simp only [List.length_append,List.length_cons] at len ⊢
      omega

variable {G} {i j : V} {w : List V} {s : State V}

/-- A word transporting the pair must cross *each* separating cut by
an edge with both endpoints used by the word. -/
theorem cross_cut (hit : run G s w = pair i j s) (S : Finset V)
    (hi : i ∈ S) (hj : j ∉ S) :
    ∃ x ∈ w, ∃ y ∈ w, G.edge x y = true ∧ x ∈ S ∧ y ∉ S := by
  by_contra bad
  have no (x) (hx : x ∈ w) (y) (hy : y ∈ w) (h : G.edge x y = true) (h' : x ∈ S) :
      y ∈ S := by
    by_contra hy'
    exact bad ⟨x,hx,y,hy,h,h',hy'⟩
  have a : arms (run G s w) = arms s := by rw [hit]; rfl
  have q := (closed G S s w a (fun x hx y hy h =>
    ⟨no x hx y hy h, no y hy x hx ((G.symmetric y x).trans h)⟩)).2.1
  rw [hit,pair_read] at q
  have b := congrArg Prod.snd q
  simp [hi,hj,bit] at b

/-- A lower bound on distance suffices. Each new distance layer must
contain at least one fresh center used by the word. -/
theorem shortest_lower {d : ℕ} (ne : i ≠ j) (hit : run G s w = pair i j s)
    (dist : ∀ k, Path G i j k → d ≤ k) :
    2 * (d + 1) ≤ w.length := by
  classical
  have hi : i ∈ w := by
    obtain ⟨x,hx,_,_,_,mem,_⟩ := cross_cut hit {i} (by simp) (by simp [ne.symm])
    rwa [← mem_singleton.mp mem]
  let within (n : ℕ) (x : V) := ∃ k ≤ n, Path G i x k
  let B (n : ℕ) := w.toFinset.filter (within n)
  have center (n : ℕ) : i ∈ B n :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr hi, 0, Nat.zero_le _, .here _⟩
  have grow (n : ℕ) (hn : n < d) : (B n).card < (B (n+1)).card := by
    have outside : j ∉ B n := by
      intro hj
      obtain ⟨k,hk,p⟩ := (mem_filter.mp hj).2
      exact (Nat.not_lt_of_ge (dist k p)) (hk.trans_lt hn)
    obtain ⟨x,_,y,hy,e,hx,out⟩ := cross_cut hit (B n) (center n) outside
    refine card_lt_card ⟨?_,?_⟩
    · intro z hz
      obtain ⟨mem,k,hk,p⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem,k,Nat.le_succ_of_le hk,p⟩
    · intro sub
      obtain ⟨k,hk,p⟩ := (mem_filter.mp hx).2
      exact out (sub (mem_filter.mpr ⟨List.mem_toFinset.mpr hy, k+1, Nat.succ_le_succ hk,
        Path.step p e⟩))
  have count (n : ℕ) (hn : n ≤ d) : n + 1 ≤ (B n).card := by
    induction n with
    | zero => exact card_pos.mpr ⟨i,center _⟩
    | succ n ih => exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (grow n hn))
  have a : arms (run G s w) = arms s := by rw [hit]; rfl
  have len := (closed G ∅ s w a (by simp)).1
  have bound : d + 1 ≤ w.toFinset.card :=
    (count d le_rfl).trans (card_le_card (filter_subset _ _))
  omega

/-- Keep the last arm open. Extending the path by one edge then needs
only two extra letters. Chords and repeated vertices are allowed. -/
theorem open_end {d : ℕ} (p : Path G i j d) :
    ∃ u : List V, u.length = 2*d + 1 ∧
      ∀ s : State V, T G j (run G s u) = pair i j s := by
  induction p with
  | here =>
    refine ⟨[i],rfl,fun s => ?_⟩
    change T G i (T G i s) = _
    rw [involution]
    funext x
    simp [pair, mask]
  | @step j k n _ e ih =>
    obtain ⟨u,hu,q⟩ := ih
    have h : j ≠ k := fun eq => by subst k; simp [G.loopless] at e
    refine ⟨u ++ [k,j],by simp [hu]; omega,fun s => ?_⟩
    unfold run
    rw [List.foldl_append]
    change T G k (T G j (T G k (run G s u))) = _
    have t := square G j k h (T G j (run G s u))
    rw [involution, ite_eq_left e, q s, chain] at t
    exact t

theorem shorter_word {d : ℕ} (p : Path G i j d) :
    ∃ u : List V, u.length = 2*(d+1) ∧
      ∀ s : State V, run G s u = pair i j s := by
  obtain ⟨u,l,q⟩ := open_end p
  refine ⟨u ++ [j], by simp [l]; omega, fun s => ?_⟩
  unfold run
  rw [List.foldl_append]
  exact q s

theorem sharp {d : ℕ} (ne : i ≠ j) (p : Path G i j d) (dist : ∀ k, Path G i j k → d ≤ k)
    (s : State V) :
    IsLeast {n : ℕ | ∃ w : List V, w.length = n ∧ run G s w = pair i j s} (2*(d+1)) := by
  obtain ⟨w,h,q⟩ := shorter_word p
  refine ⟨⟨w,h,q s⟩,?_⟩
  rintro _ ⟨u,rfl,hu⟩
  exact shortest_lower ne hu dist

/-- One successful run forces a joining path, even if connectivity and
the graph distance were unknown. -/
theorem extract_path (ne : i ≠ j) (hit : run G s w = pair i j s) :
    ∃ d, Path G i j d ∧ 2 * (d + 1) ≤ w.length := by
  by_contra bad
  have dist (k) (pk : Path G i j k) : w.length / 2 ≤ k := by
    have h : ¬2 * (k + 1) ≤ w.length := fun hk => bad ⟨k,pk,hk⟩
    omega
  have lower := shortest_lower ne hit dist
  omega

/-- Exact-length criterion. The padding is supplied by involutions and
the resulting word is independent of the input state. -/
theorem realize {d n : ℕ} (p : Path G i j d) (bound : 2*(d+1) ≤ n) (even : n % 2 = 0) :
    ∃ u : List V, u.length = n ∧ ∀ t : State V, run G t u = pair i j t := by
  suffices h : ∀ m : ℕ, ∃ u : List V, u.length = 2 * (d + 1) + 2 * m ∧
      ∀ t : State V, run G t u = pair i j t by
    obtain ⟨u,l,q⟩ := h (n/2 - (d+1))
    exact ⟨u,by omega,q⟩
  intro m
  induction m with
  | zero => simpa using shorter_word p
  | succ m ih =>
    obtain ⟨u,l,q⟩ := ih
    refine ⟨i :: i :: u,by simp [l]; omega,fun t => ?_⟩
    change run G (T G i (T G i t)) u = _
    rw [involution,q]

theorem exact_length {n : ℕ} (ne : i ≠ j) (s : State V) :
    (∃ w : List V, w.length = n ∧ run G s w = pair i j s) ↔
      n % 2 = 0 ∧ ∃ d, Path G i j d ∧ 2 * (d + 1) ≤ n := by
  constructor
  · rintro ⟨w,rfl,hit⟩
    have a : arms (run G s w) = arms s := by rw [hit]; rfl
    exact ⟨(closed G ∅ s w a (by simp)).2.2, extract_path ne hit⟩
  · rintro ⟨even,d,p,bound⟩
    obtain ⟨u,l,q⟩ := realize p bound even
    exact ⟨u,l,q s⟩

end G23.Transport
