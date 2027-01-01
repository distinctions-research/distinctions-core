module

public import Std

@[expose] public section

/- The Shape of a Shared Past. Selected algebraic and counting lemmas.
   The geometric covering hypotheses and code classification are on paper. -/
namespace Archive

def parity : List Bool → Bool
 | [] => false
 | x :: xs => x ^^ parity xs

theorem join (xs ys : List Bool) :
    parity (xs ++ ys) = (parity xs ^^ parity ys) := by
  induction xs with
  | nil => simp [parity]
  | cons x xs ih =>
    simp only [List.cons_append,parity,ih]
    cases x <;> cases parity xs <;> cases parity ys <;> rfl

def internal : List Bool → List Bool
  | [] => []
  | x :: xs => x :: x :: internal xs

theorem readCut (x : Bool) (xs : List Bool) :
    parity (x :: internal xs) = x := by
  have h : parity (internal xs) = false := by
    induction xs with
    | nil => rfl
    | cons a as ih =>
      simp only [internal,parity,ih]
      cases a <;> rfl
  simp [parity,h]

def hit {α : Type} [DecidableEq α] (a b v : α) : Bool :=
  decide (a = v) ^^ decide (b = v)

def boundary {α : Type} [DecidableEq α] (a : α) : List α → α → Bool
 | [], _ => false
 | b :: bs, v => hit a b v ^^ boundary b bs v

def finish {α : Type} (a : α) : List α → α
 | [] => a
 | b :: bs => finish b bs

theorem pathEnds {α : Type} [DecidableEq α] (a : α) (xs : List α) (v : α) :
    boundary a xs v = hit a (finish a xs) v := by
  induction xs generalizing a with
  | nil => simp [boundary,hit,finish] <;> rfl
  | cons b bs ih =>
    simp only [boundary,ih,hit,finish]
    by_cases h : a = v <;> by_cases k : b = v <;> by_cases e : finish b bs = v <;> simp [h,k,e]

def slide (x u v : Bool) := (x, u ^^ x, v ^^ x)

theorem reattach (x u v : Bool) :
    slide x (u ^^ x) v = (x,u,v ^^ x) := by
  cases x <;> cases u <;> rfl

theorem undo (x u v : Bool) :
    slide x (u ^^ x) (v ^^ x) = (x,u,v) := by
  cases x <;> cases u <;> cases v <;> rfl

theorem conservation (x u v : Bool) :
    (x ^^ ((u ^^ x) ^^ (v ^^ x))) = (x ^^ (u ^^ v)) := by
  cases x <;> cases u <;> cases v <;> rfl

def lift (x y z : Bool) := y ^^ x ^^ z
theorem telescope (x y z w : Bool) :
    lift z (lift x y z) w = lift x y w := by
  cases x <;> cases y <;> cases z <;> cases w <;> rfl

theorem cancelMirror (x y z : Bool) :
    lift x (y ^^ (x ^^ z)) z = y := by
  cases x <;> cases y <;> cases z <;> rfl

-- Count changed labels from an injection into a path plus two ball lists.
theorem lengthOfCover {α : Type} [DecidableEq α] (p q : List α)
    (nd : p.Nodup) (c : ∀ a ∈ p, a ∈ q) : p.length ≤ q.length := by
  induction p generalizing q with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨no, nd'⟩ := List.nodup_cons.mp nd
    have h := c x (by simp)
    have hq : 0 < q.length := List.length_pos_of_mem h
    have d : ∀ a ∈ xs, a ∈ q.erase x := by
      intro a ha
      have e : a ≠ x := fun eq => no (eq ▸ ha)
      exact (List.mem_erase_of_ne e).mpr (c a (by simp [ha]))
    have bound := ih (q.erase x) nd' d
    rw [List.length_erase_of_mem h] at bound
    simp only [List.length_cons]
    omega

theorem oneStep {α : Type} [DecidableEq α]
    (p q s t : List α) (b : Nat) (nd : p.Nodup)
    (cover : ∀ a ∈ p, a ∈ q ++ s ++ t)
    (hs : s.length ≤ b) (ht : t.length ≤ b) :
    p.length ≤ q.length + 2*b := by
  have h := lengthOfCover _ _ nd cover
  simp only [List.length_append] at h
  omega

theorem speed (d : Nat → Nat) (b : Nat)
    (step : ∀ t, d t ≤ d (t+1) + 2*b) (t : Nat) :
    d 0 ≤ d t + t*(2*b) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := step t
    rw [Nat.succ_mul]
    omega

theorem pack (j l d b : Nat) (positive : 0 < j) (long : d + 2*b < l)
    (cover : j*l ≤ j*d + j*(2*b)) : False := by
  rw [← Nat.mul_add] at cover
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left long positive)) cover

-- Online repair of a slow rank x using K possible healthy shapes.
def emit (e x L K : Nat) := ((e*L+x)%K, (e*L+x)/K)
def recover (a q L K : Nat) := ((a+K*q)/L,(a+K*q)%L)
theorem recoverSlow (e x L K : Nat) (hx : x < L) :
    recover (emit e x L K).1 (emit e x L K).2 L K = (e,x) := by
  have hl : 0 < L := by omega
  simp only [recover,emit,Nat.mod_add_div]
  rw [Nat.mul_comm e L, Nat.add_comm (L * e) x, Nat.add_mul_div_left _ _ hl,
      Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx, Nat.zero_add]

theorem noOverflow (x L K : Nat) (hx : x < L) (fits : L ≤ K) :
    emit 0 x L K = (x,0) := by
  have h := Nat.lt_of_lt_of_le hx fits
  simp [emit,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]

-- Complete encounter. The coarse index and the inherited word are unchanged.
-- h is the number of fast fine indices. j was the old fine index.
def serve (h y j : Nat) : Nat × Nat × Bool :=
  if y < h then (y,j,false) else (j,y-h,true)

def unserve (h a e : Nat) (d : Bool) : Nat × Nat :=
  if d then (h+e,a) else (a,e)

theorem invertServe (h y j : Nat) :
    let z := serve h y j
    unserve h z.1 z.2.1 z.2.2 = (y,j) := by
  by_cases h1 : y < h
  · simp [serve,h1,unserve]
  · simp [serve,h1,unserve,Nat.add_sub_of_le (Nat.le_of_not_lt h1)]

theorem flagTrue (h y j : Nat) (hj : j < h) :
    (serve h y j).2.2 = true ↔ (serve h y j).1 ≠ y := by
  by_cases h1 : y < h
  · simp [serve,h1]
  · have ne : j ≠ y := by omega
    simp [serve,h1,ne]

def bump (M t : Nat) (f : Bool) := if f then (t+1)%M else t
def unbump (M y : Nat) (f : Bool) :=
  if f then (if y = 0 then M-1 else y-1) else y

theorem shockInverse (M t : Nat) (f : Bool) (ht : t < M) :
    unbump M (bump M t f) f = t := by
  cases f
  · rfl
  · by_cases last : t+1=M
    · simp [bump,unbump,last]
      omega
    · have small : t+1 < M := by omega
      simp [bump,unbump,Nat.mod_eq_of_lt small]

end Archive
