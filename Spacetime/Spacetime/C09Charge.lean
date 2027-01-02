module

public import Init

@[expose] public section

/-!
# Recursion C09 — the signed path quotient
All positions in the formal file are zero-based. The first position has frame +1.
Arithmetic and the observation lemmas apply to integer lists. The connected
class theorem uses precisely the two letters +1 and -1.
-/

namespace Distinctions.Recursion.C09

def Q : List Int → Int
  | [] => 0
  | x :: xs => x - Q xs

def frame (n : Nat) (z : Int) : Int := if n % 2 = 0 then z else -z

theorem frame_succ (n : Nat) (z : Int) :
    frame (n+1) z = -frame n z := by
  unfold frame
  split <;> split <;> omega

theorem frame_twice (n : Nat) (z : Int) : frame n (frame n z) = z := by
  unfold frame
  split <;> omega

theorem Q_append (p s : List Int) :
    Q (p ++ s) = Q p + frame p.length (Q s) := by
  induction p with
  | nil => simp [Q, frame]
  | cons a p ih =>
    simp only [List.cons_append, Q, List.length_cons, ih, frame_succ]
    omega

theorem Q_reverse (w : List Int) :
    Q w.reverse = -frame w.length (Q w) := by
  induction w with
  | nil => simp [Q, frame]
  | cons a w ih =>
    rw [List.reverse_cons, Q_append, List.length_reverse, ih, List.length_cons, frame_succ]
    simp only [Q]
    unfold frame
    split <;> omega

theorem Q_reverse_odd (w : List Int) (odd : w.length % 2 = 1) :
    Q w.reverse = Q w := by
  simp [Q_reverse, frame, odd]

theorem Q_pair (p s : List Int) (a : Int) :
    Q (p ++ a :: a :: s) = Q (p ++ s) := by
  rw [Q_append, Q_append]
  have e : Q (a :: a :: s) = Q s := by simp only [Q]; omega
  rw [e]

theorem Q_flip (p s : List Int) (a b : Int) :
    Q (p ++ a :: a :: s) = Q (p ++ b :: b :: s) := by
  rw [Q_pair, Q_pair]

theorem Q_insert (p s : List Int) (b : Int) :
    Q (p ++ frame p.length b :: s) = Q (p ++ 0 :: s) + b := by
  rw [Q_append, Q_append]
  simp only [Q]
  unfold frame
  split <;> omega

theorem Q_split (l r : List Int) (c : Int) (odd : l.length % 2 = 1) :
    Q l + Q r = Q (l ++ c :: r) + c := by
  rw [Q_append]
  simp only [Q, frame, odd]
  split <;> omega

/-- The center and insertion gap are separate, specified by one factorization
of the completed word and a second factorization with the inserted letter.
Masking the new letter by 0 and omitting the center's contribution leaves 1. -/
theorem daughter_sum (p s l r : List Int) (c b : Int)
    (odd : l.length % 2 = 1)
    (joined : p ++ frame p.length b :: s = l ++ c :: r)
    (prepared : Q (p ++ 0 :: s) + c = 1) :
    Q l + Q r = 1 + b := by
  rw [Q_split l r c odd, ← joined, Q_insert]
  omega

theorem midpoint_decode (p s : List Int) (b : Int)
    (fresh : b = 1 ∨ b = -1) (arm : Q (p ++ 0 :: s) % 4 = 0) :
    (Q (p ++ b :: s) % 4 = 1 ↔ frame p.length b = 1) := by
  have h := Q_insert p s (frame p.length b)
  rw [frame_twice] at h
  unfold frame at *
  split at h <;> split <;> omega

def Sign (x : Int) : Prop := x = 1 ∨ x = -1

def Signed (w : List Int) : Prop := ∀ x ∈ w, Sign x

theorem signed_cons {x : Int} {w : List Int} :
    Signed (x :: w) ↔ Sign x ∧ Signed w := by
  simp [Signed]

theorem signed_append {u v : List Int} :
    Signed (u ++ v) ↔ Signed u ∧ Signed v := by
  simp [Signed, or_imp, forall_and]

/-- End creation/retirement and the actual two-letter conversion in the
interior. A conversion may have identical input and output (a stutter). -/
inductive Reach : List Int → List Int → Prop where
  | refl (w) : Reach w w
  | symm {u v} : Reach u v → Reach v u
  | trans {u v w} : Reach u v → Reach v w → Reach u w
  | left (s : List Int) (a : Int) : Sign a → Reach (a :: a :: s) s
  | right (p : List Int) (a : Int) : Sign a → Reach (p ++ [a,a]) p
  | flip (p s : List Int) (a b : Int) : Sign a → Sign b →
      Reach (p ++ a :: a :: s) (p ++ b :: b :: s)

theorem Reach.charge {u v : List Int} (h : Reach u v) : Q u = Q v := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | left => simp only [Q]; omega
  | right p a _ => simpa using Q_pair p [] a
  | flip p s a b _ _ => exact Q_flip p s a b

theorem Reach.signed {u v : List Int} (h : Reach u v) : Signed u ↔ Signed v := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | left s a ha => simp [signed_cons, ha]
  | right p a ha => simp [signed_append, signed_cons, ha, show Signed [] by simp [Signed]]
  | flip p s a b ha hb => simp [signed_append, signed_cons, ha, hb]

/-- No interior erasure primitive. The two conversions xaa → xxx → aax
move a removable pair one place toward an end. -/
theorem bubble (p w s : List Int) (a : Int) (ha : Sign a) (hw : Signed w) :
    Reach (p ++ w ++ a :: a :: s) (p ++ a :: a :: (w ++ s)) := by
  induction w generalizing p with
  | nil => simp only [List.append_nil, List.nil_append]; exact .refl _
  | cons x w ih =>
    obtain ⟨hx, hw⟩ := signed_cons.mp hw
    have i := ih (p ++ [x]) hw
    have j := Reach.flip (p ++ [x]) (w ++ s) a x ha hx
    have k := Reach.flip p (x :: (w ++ s)) x a hx ha
    simp only [List.append_assoc, List.cons_append, List.nil_append] at *
    exact i.trans (j.trans k)

theorem erase_inside (p s : List Int) (a : Int) (ha : Sign a) (hp : Signed p) :
    Reach (p ++ a :: a :: s) (p ++ s) := by
  have h := bubble [] p s a ha hp
  simp only [List.nil_append] at h
  exact h.trans (.left _ _ ha)

def zig (a : Int) : Nat → List Int
  | 0 => []
  | n+1 => a :: zig (-a) n

def normal (z : Int) : List Int :=
  if z > 0 then zig 1 z.natAbs else zig (-1) z.natAbs

theorem normal_nat (n : Nat) : normal n = zig 1 n := by
  cases n with
  | zero => simp [normal, zig]
  | succ n =>
    have h : (↑(n+1) : Int) > 0 := by omega
    rw [normal, ite_eq_left h]
    rfl

theorem normal_neg_nat (n : Nat) : normal (-↑n) = zig (-1) n := by
  rw [normal, ite_eq_right (by omega)]
  simp

theorem normal_length (z : Int) : (normal z).length = z.natAbs := by
  have hz (a : Int) (n : Nat) : (zig a n).length = n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => simp [zig, ih]
  unfold normal
  split <;> exact hz _ _

theorem normal_charge (z : Int) : Q (normal z) = z := by
  have hz (n : Nat) : Q (zig 1 n) = n ∧ Q (zig (-1) n) = -(n : Int) := by
    induction n with
    | zero => constructor <;> rfl
    | succ n ih =>
      simp only [zig, Q, Int.neg_neg, ih.1, ih.2]
      omega
  by_cases h : z ≥ 0
  · let n := z.natAbs
    have e : z = ↑n := by unfold n; omega
    rw [e, normal_nat]
    exact (hz _).1
  · let n := z.natAbs
    have e : z = -↑n := by unfold n; omega
    rw [e, normal_neg_nat]
    exact (hz _).2

theorem prepend_normal (p : List Int) (a z : Int) (hp : Signed p) (ha : Sign a) :
    Reach (p ++ a :: normal z) (p ++ normal (a-z)) := by
  rcases ha with rfl | rfl
  · by_cases h : z > 0
    · let n := z.natAbs - 1
      have h1 : z = ↑(n+1) := by unfold n; omega
      have h2 : 1-z = -↑n := by unfold n; omega
      rw [h2, h1, normal_nat, normal_neg_nat, zig]
      exact erase_inside p _ 1 (.inl rfl) hp
    · let n := z.natAbs
      have h1 : z = -↑n := by unfold n; omega
      have h2 : 1-z = ↑(n+1) := by unfold n; omega
      rw [h2, h1, normal_neg_nat, normal_nat, zig]
      exact .refl _
  · by_cases h : z < 0
    · let n := z.natAbs - 1
      have h1 : z = -↑(n+1) := by unfold n; omega
      have h2 : -1-z = ↑n := by unfold n; omega
      rw [h2, h1, normal_neg_nat, normal_nat, zig, Int.neg_neg]
      exact erase_inside p _ (-1) (.inr rfl) hp
    · let n := z.natAbs
      have h1 : z = ↑n := by unfold n; omega
      have h2 : -1-z = -↑(n+1) := by unfold n; omega
      rw [h2, h1, normal_nat, normal_neg_nat, zig, Int.neg_neg]
      exact .refl _

theorem reduce_suffix (p w : List Int) (hp : Signed p) (hw : Signed w) :
    Reach (p ++ w) (p ++ normal (Q w)) := by
  induction w generalizing p with
  | nil => exact .refl _
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := signed_cons.mp hw
    have hp' : Signed (p ++ [a]) := signed_append.mpr ⟨hp, signed_cons.mpr ⟨ha, by simp [Signed]⟩⟩
    have i := ih (p ++ [a]) hp' hw
    simp only [List.append_assoc, List.cons_append, List.nil_append] at i
    exact i.trans (prepend_normal p a (Q w) hp ha)

theorem reduce (w : List Int) (hw : Signed w) : Reach w (normal (Q w)) := by
  simpa using reduce_suffix [] w (by simp [Signed]) hw

theorem connected_iff (u v : List Int) (hu : Signed u) (hv : Signed v) :
    Reach u v ↔ Q u = Q v := by
  constructor
  · exact Reach.charge
  · intro eq
    have h := reduce u hu
    rw [eq] at h
    exact h.trans (reduce v hv).symm

theorem minimum_length {u v : List Int} (hv : Signed v) (h : Reach u v) :
    (normal (Q u)).length ≤ v.length := by
  rw [normal_length, h.charge]
  clear h
  induction v with
  | nil => exact Nat.le_refl _
  | cons a v ih =>
    obtain ⟨ha, hv⟩ := signed_cons.mp hv
    have i := ih hv
    rcases ha with rfl | rfl <;> simp only [Q, List.length_cons] <;> omega

theorem extreme_words (w : List Int) (hw : Signed w) :
    (Q w = ↑w.length → w = zig 1 w.length) ∧
    (Q w = -↑w.length → w = zig (-1) w.length) := by
  induction w with
  | nil => constructor <;> intro <;> rfl
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := signed_cons.mp hw
    have b := minimum_length hw (Reach.refl w)
    rw [normal_length] at b
    obtain ⟨pos, neg⟩ := ih hw
    unfold Sign at ha
    simp only [Q, List.length_cons, zig, Int.neg_neg]
    constructor
    · intro h
      have a1 : a = 1 := by omega
      exact List.cons.injEq _ _ _ _ |>.mpr ⟨a1,neg (by omega)⟩
    · intro h
      have a1 : a = -1 := by omega
      exact List.cons.injEq _ _ _ _ |>.mpr ⟨a1,pos (by omega)⟩

theorem unique_minimum {u v : List Int} (hv : Signed v) (h : Reach u v)
    (eq : v.length = (normal (Q u)).length) : v = normal (Q u) := by
  rw [h.charge, normal_length] at eq
  rw [h.charge]
  obtain ⟨pos, neg⟩ := extreme_words v hv
  by_cases nz : Q v ≥ 0
  · have e : Q v = ↑v.length := by omega
    rw [e, normal_nat]
    exact pos e
  · have e : Q v = -↑v.length := by omega
    rw [e, normal_neg_nat]
    exact neg e

/-! Staggered daughter coordinates concatenate without the missing central
letter. Each physical daughter starts with frame +1 because the removed
letter was in zero-based odd position. -/

def stagger : List Int → List Int
  | [] => []
  | a :: w => a :: (stagger w).map (fun z => -z)

theorem sum_opposite (w : List Int) : (w.map (fun z => -z)).sum = -w.sum := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem stagger_sum (w : List Int) : (stagger w).sum = Q w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [stagger, List.sum_cons, sum_opposite, ih, Q]
    omega

theorem stagger_length (w : List Int) : (stagger w).length = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [stagger, ih]

theorem stagger_signed (w : List Int) (hw : Signed w) : Signed (stagger w) := by
  induction w with
  | nil => exact hw
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := signed_cons.mp hw
    refine signed_cons.mpr ⟨ha, ?_⟩
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    rcases ih hw x hx with rfl | rfl <;> simp [Sign]

/-- In staggered coordinates an inverse history records the two sides of
the insertion gap. Equal strings from distinct gaps retain their distinct
split points. No missing center letter is counted. -/
abbrev Gap := List Int × List Int

def extend (a : Int) (g : Gap) : Gap := (a :: g.1, g.2)

def histories (b : Int) : List Int → List Gap
  | [] => []
  | a :: w =>
    let t := (histories b w).map (extend a)
    if a = b then ([], w) :: t else t

theorem histories_iff (b : Int) (w p s : List Int) :
    (p,s) ∈ histories b w ↔ w = p ++ b :: s := by
  induction w generalizing p with
  | nil => cases p <;> simp [histories]
  | cons a w ih =>
    by_cases h : a = b
    · subst a
      cases p with
      | nil => simp [histories, List.mem_map, extend, eq_comm]
      | cons x p =>
        simp [histories, List.mem_map, extend, ih, and_comm, and_assoc]
    · cases p with
      | nil => simp [histories, h, List.mem_map, extend]
      | cons x p =>
        simp [histories, h, List.mem_map, extend, ih, and_comm, and_assoc]

theorem histories_nodup (b : Int) (w : List Int) : (histories b w).Nodup := by
  induction w with
  | nil => simp [histories]
  | cons a w ih =>
    have hn : ((histories b w).map (extend a)).Nodup := by
      apply List.Pairwise.map (extend a) _ ih
      intro x y ne eq
      cases x
      cases y
      simp [extend] at eq
      exact ne (by simp [eq])
    rw [histories]
    dsimp only
    split
    · rw [List.nodup_cons]
      exact ⟨by simp [List.mem_map, extend], hn⟩
    · exact hn

theorem histories_count (b : Int) (w : List Int) :
    (histories b w).length = w.count b := by
  induction w with
  | nil => simp [histories]
  | cons a w ih =>
    by_cases h : a = b
    · subst a
      simp [histories, ih]
    · simp only [histories, h, ↓reduceIte, List.length_map, ih, List.count_cons_of_ne h]

theorem admissible_history (b : Int) (w p s : List Int)
    (hw : Signed w) (hs : w.sum = 1+b) :
    (p,s) ∈ histories b w ↔
    w = p ++ b :: s ∧ Signed (p ++ s) ∧ (p ++ s).sum = 1 := by
  rw [histories_iff]
  constructor
  · intro eq
    subst w
    simp only [signed_append, signed_cons] at hw
    simp only [List.sum_append, List.sum_cons] at hs
    exact ⟨rfl, signed_append.mpr ⟨hw.1, hw.2.2⟩, by rw [List.sum_append]; omega⟩
  · exact And.left

theorem signed_counts (w : List Int) (hw : Signed w) :
    (w.count 1 : Int) + (w.count (-1) : Int) = w.length ∧
    (w.count 1 : Int) - (w.count (-1) : Int) = w.sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := signed_cons.mp hw
    have h := ih hw
    rcases ha with rfl | rfl <;>
      simp only [List.count_cons, List.length_cons, List.sum_cons] <;>
      simp <;> omega

theorem insertion_multiplicity (ℓ : Nat) (w : List Int) (b : Int)
    (hw : Signed w) (hb : Sign b) (hl : w.length = 2*ℓ) (hs : w.sum = 1+b) :
    (histories b w).length = if b = 1 then ℓ+1 else ℓ := by
  rw [histories_count]
  have h := signed_counts w hw
  rcases hb with rfl | rfl <;> split <;> omega

theorem daughter_multiplicity (ℓ : Nat) (l r : List Int) (b : Int)
    (hl : Signed l) (hr : Signed r) (hb : Sign b)
    (nl : l.length = ℓ) (nr : r.length = ℓ) (sum : Q l + Q r = 1+b) :
    (histories b (stagger l ++ stagger r)).length = if b = 1 then ℓ+1 else ℓ := by
  apply insertion_multiplicity ℓ _ b _ hb
  · simp only [List.length_append, stagger_length, nl, nr]
    omega
  · simp only [List.sum_append, stagger_sum, sum]
  · exact signed_append.mpr ⟨stagger_signed l hl, stagger_signed r hr⟩

theorem stagger_involution (w : List Int) : stagger (stagger w) = w := by
  have comm (v : List Int) :
      stagger (v.map (fun z => -z)) = (stagger v).map (fun z => -z) := by
    induction v with
    | nil => rfl
    | cons x v ih =>
      simp only [List.map_cons, stagger, ih]
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp [stagger, comm, ih, List.map_map, Function.comp_def]

theorem histories_complete (p s : List Int) (b : Int)
    (old : Signed (p ++ s)) (charge : (p ++ s).sum = 1) (hb : Sign b) :
    Signed (p ++ b :: s) ∧ (p ++ b :: s).sum = 1+b ∧
      (p,s) ∈ histories b (p ++ b :: s) := by
  rw [signed_append] at old
  refine ⟨signed_append.mpr ⟨old.1, signed_cons.mpr ⟨hb, old.2⟩⟩, ?_, ?_⟩
  · rw [List.sum_append] at charge
    rw [List.sum_append, List.sum_cons]
    omega
  · exact (histories_iff _ _ _ _).mpr rfl

end Distinctions.Recursion.C09

open Distinctions.Recursion.C09

/- Axiom audit for all named proofs. -/
#print axioms frame_succ
#print axioms frame_twice
#print axioms Q_append
#print axioms Q_reverse
#print axioms Q_reverse_odd
#print axioms Q_pair
#print axioms Q_flip
#print axioms Q_insert
#print axioms Q_split
#print axioms daughter_sum
#print axioms midpoint_decode
#print axioms signed_cons
#print axioms signed_append
#print axioms Reach.charge
#print axioms Reach.signed
#print axioms bubble
#print axioms erase_inside
#print axioms normal_nat
#print axioms normal_neg_nat
#print axioms normal_length
#print axioms normal_charge
#print axioms prepend_normal
#print axioms reduce_suffix
#print axioms reduce
#print axioms connected_iff
#print axioms minimum_length
#print axioms extreme_words
#print axioms unique_minimum
#print axioms sum_opposite
#print axioms stagger_sum
#print axioms stagger_length
#print axioms stagger_signed
#print axioms histories_iff
#print axioms histories_nodup
#print axioms histories_count
#print axioms admissible_history
#print axioms signed_counts
#print axioms insertion_multiplicity
#print axioms daughter_multiplicity
#print axioms stagger_involution
#print axioms histories_complete
