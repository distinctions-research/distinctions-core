module

public import Std

@[expose] public section

/-!
A finite alphabet of two species. The name of an A is its rank from
the right among A's, that of B its rank from the left among B's.
Names are for the invariant proof only. Reversible work sees the
physical central bond. No offer order or first-passage rule is assumed.
-/
namespace ReturnHome.Crossing
inductive Species where | A | B
open Species
abbrev Word := List Species

def cnt (s : Species) : Word → Nat
  | [] => 0
  | x::xs => (match s,x with | A,A | B,B => 1 | _,_ => 0) + cnt s xs

theorem counts (w : Word) : cnt A w + cnt B w = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp only [cnt, List.length_cons] <;> omega

theorem cnt_append (s : Species) (u v : Word) :
    cnt s (u++v) = cnt s u + cnt s v := by
  induction u with
  | nil => simp [cnt]
  | cons a u ih => simp only [List.cons_append,cnt,ih,Nat.add_assoc]

abbrev Name := Species × Nat

/-- Reserve a further A's at right and b B's at left. -/
def mark (a b : Nat) : Word → List Name
  | [] => []
  | A::xs => (A,a + cnt A xs + 1) :: mark a b xs
  | B::xs => (B,b + 1) :: mark a (b+1) xs

theorem mark_append (l r : Word) (a b : Nat) :
    mark a b (l++r) = mark (a+cnt A r) b l ++ mark a (b+cnt B l) r := by
  induction l generalizing b with
  | nil => simp [mark,cnt]
  | cons x l ih =>
    cases x <;> simp only [List.cons_append,mark,cnt_append,cnt,ih]
    · rw [show a + (cnt A l + cnt A r) = a + cnt A r + cnt A l by omega,
        Nat.zero_add]
    · rw [show b + (1 + cnt B l) = b + 1 + cnt B l by omega]

def ab (l r : Word) : Word := l ++ A::B::r
def ba (l r : Word) : Word := l ++ B::A::r
def ir (r : Word) := cnt A r + 1
def jl (l : Word) := cnt B l + 1
def pre (l r : Word) := mark (1 + cnt A r) 0 l
def post (l r : Word) := mark 0 (cnt B l + 1) r

theorem mark_ab (l r : Word) :
    mark 0 0 (ab l r) =
      pre l r ++ (A,ir r)::(B,jl l)::post l r := by
  rw [ab,mark_append]
  simp only [mark,cnt,Nat.zero_add,pre,ir,jl,post]

theorem mark_ba (l r : Word) :
    mark 0 0 (ba l r) =
      pre l r ++ (B,jl l)::(A,ir r)::post l r := by
  rw [ba,mark_append]
  simp only [mark,cnt,Nat.zero_add,pre,ir,jl,post]

theorem preserved (s : Species) (l r : Word) :
    cnt s (ab l r) = cnt s (ba l r) := by
  cases s <;> simp only [ab,ba,cnt_append,cnt,Nat.zero_add]

def bond (n : Nat) (l : Word) : Int := ((l.length + 1 : Nat) : Int) - n

theorem fixed_bond (n : Nat) (l r : Word) (ha : cnt A (ab l r) = n) :
    bond n l = (jl l : Int) - (ir r : Int) := by
  have := counts l
  simp only [ab,cnt_append,cnt] at ha
  unfold bond jl ir
  omega

def q (n : Nat) (w : Word) := cnt A (w.drop n)

theorem change (n : Nat) (l r : Word) :
    q n (ba l r) = q n (ab l r) + (if n = l.length + 1 then 1 else 0) := by
  induction l generalizing n with
  | nil =>
    cases n with
    | zero => simp [q,ab,ba,cnt]
    | succ n =>
      cases n with
      | zero => simp [q,ab,ba,cnt,Nat.add_comm]
      | succ n => simp [q,ab,ba]
  | cons x l ih =>
    cases n with
    | zero =>
      simp only [q,List.drop_zero,preserved,Nat.ne_of_lt (Nat.zero_lt_succ _), ite_false,Nat.add_zero]
    | succ n =>
      simpa only [q,ab,ba,List.cons_append,List.drop_succ_cons,List.length_cons,
        Nat.succ.injEq] using ih n

theorem centered (n : Nat) (l r : Word) (h : n = l.length+1) :
    q n (ab l r) = cnt A r ∧ q n (ba l r) = cnt A r + 1 := by
  have p : q n (ab l r) = cnt A r := by
    rw [q,ab,h,← List.drop_drop,List.drop_left]
    simp [cnt]
  exact ⟨p,by rw [change,p,ite_eq_left h]⟩

theorem pair_before (n : Nat) (l r : Word)
    (ha : cnt A (ab l r) = n) (h : n = l.length+1) :
    ir r = q n (ab l r) + 1 ∧ jl l = q n (ab l r) + 1 := by
  have hh := fixed_bond n l r ha
  rw [(centered n l r h).1]
  unfold bond ir at *
  omega

theorem pair_after (n : Nat) (l r : Word)
    (ha : cnt A (ba l r) = n) (h : n = l.length+1) :
    ir r = q n (ba l r) ∧ jl l = q n (ba l r) := by
  rw [change,ite_eq_left h]
  exact pair_before n l r ((preserved A l r).trans ha) h


theorem q_bound (n : Nat) (w : Word) (ha : cnt A w = n) : q n w ≤ n := by
  have h : ∀ (k : Nat) (z : Word), cnt A (z.drop k) ≤ cnt A z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro z
      cases z with
      | nil => simp
      | cons x l =>
        have g := ih l
        cases x <;> simp only [List.drop_succ_cons,cnt] <;> omega
  unfold q; have := h n w; omega

def source (n : Nat) : Word := List.replicate n A ++ List.replicate n B
def target (n : Nat) : Word := List.replicate n B ++ List.replicate n A

theorem replica (n : Nat) :
    cnt A (List.replicate n A) = n ∧ cnt A (List.replicate n B) = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp [List.replicate_succ,cnt,ih,Nat.add_comm]

theorem endpoints (n : Nat) :
    cnt A (source n) = n ∧ cnt A (target n) = n ∧
    q n (source n) = 0 ∧ q n (target n) = n := by
  have drop : ∀ x y : Species, (List.replicate n x ++ List.replicate n y).drop n =
      List.replicate n y := by
    intro x y
    simp
  simp [source,target,q,cnt_append,replica,drop]

variable {X : Type}

/-- A family of gates indexed by the matched ranks, including a two-sided
inverse. All of the payload banks and arbitrary work can live in X. -/
structure Gate (X : Type) where
  f : Nat → X → X
  g : Nat → X → X
  gf : ∀ i x, g i (f i x) = x
  fg : ∀ i x, f i (g i x) = x

def run (G : Gate X) (x : X) : Nat → X
  | 0 => x
  | k+1 => G.f (k+1) (run G x k)

def transfer (n : Nat) (l r : Word) (F : Nat → X → X) (x : X) : X :=
  if n = l.length + 1 then F (ir r) x else x

theorem fwd (G : Gate X) (n : Nat) (l r : Word) (x : X) :
    transfer n l r G.f (run G x (q n (ab l r))) = run G x (q n (ba l r)) := by
  by_cases h : n = l.length+1
  · rw [transfer,ite_eq_left h,(centered n l r h).1,(centered n l r h).2,run]
    rfl
  · simp [transfer,change,h]

theorem bwd (G : Gate X) (n : Nat) (l r : Word) (x : X) :
    transfer n l r G.g (run G x (q n (ba l r))) = run G x (q n (ab l r)) := by
  by_cases h : n = l.length+1
  · rw [transfer,ite_eq_left h,(centered n l r h).1,(centered n l r h).2,run,ir,G.gf]
  · simp [transfer,change,h]

/-- Each appended edge can go either way. There is no stopping rule. -/
inductive Walk (G : Gate X) (n : Nat) (x : X) : Word → X → Prop where
  | start : Walk G n x (source n) x
  | right {l r y} : Walk G n x (ab l r) y →
      Walk G n x (ba l r) (transfer n l r G.f y)
  | left {l r y} : Walk G n x (ba l r) y →
      Walk G n x (ab l r) (transfer n l r G.g y)

theorem all_walks (G : Gate X) (n : Nat) (x y : X) (w : Word)
    (p : Walk G n x w y) : cnt A w = n ∧ y = run G x (q n w) := by
  induction p with
  | start => exact ⟨(endpoints n).1, by rw [(endpoints n).2.2.1,run]⟩
  | right _ ih => exact ⟨(preserved A _ _).symm.trans ih.1,by rw [ih.2,fwd]⟩
  | left _ ih => exact ⟨(preserved A _ _).trans ih.1,by rw [ih.2,bwd]⟩

theorem agree (G : Gate X) (n : Nat) (x y z : X) (v w : Word)
    (p : Walk G n x v y) (s : Walk G n x w z) (h : q n v = q n w) : y = z := by
  rw [(all_walks G n x y v p).2,(all_walks G n x z w s).2,h]

theorem closed (G : Gate X) (n : Nat) (x y : X)
    (p : Walk G n x (source n) y) : y = x := by
  rw [(all_walks G n x y _ p).2,(endpoints n).2.2.1,run]

theorem complete (G : Gate X) (n : Nat) (x y : X)
    (p : Walk G n x (target n) y) : y = run G x n := by
  rw [(all_walks G n x y _ p).2,(endpoints n).2.2.2]

#print axioms counts
#print axioms cnt_append
#print axioms mark_append
#print axioms mark_ab
#print axioms mark_ba
#print axioms preserved
#print axioms fixed_bond
#print axioms change
#print axioms centered
#print axioms pair_before
#print axioms pair_after
#print axioms q_bound
#print axioms replica
#print axioms endpoints
#print axioms fwd
#print axioms bwd
#print axioms all_walks
#print axioms agree
#print axioms closed
#print axioms complete
end ReturnHome.Crossing
