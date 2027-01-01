module

public import HitBudget

@[expose] public section

/-!
# Why fourteen Boolean probes cannot fix a table

In the ordered basis c,x,y,z the distinguished entry is (0,1).
Fix it to zero and allow the other fifteen entries to vary independently.
A Boolean transcript of length at most fourteen cannot distinguish all
these tables. For linear probes, taking a difference preserves the fixed
entry and makes every answer zero.
-/
namespace ProbeBudget
open HitBudget

abbrev Index := Fin 4
abbrev Table := Index → Index → Bool
abbrev Probe := Table → Bool

def encode (bs : List Bool) : Table := fun i j =>
  let k := 4*i.val+j.val
  if k = 1 then false else bs[k-1]?.getD false

theorem fixed (bs : List Bool) : encode bs 0 1 = false := rfl

theorem faithful {a b : List Bool} (ha : a.length = 15) (hb : b.length = 15)
    (same : encode a = encode b) : a = b := by
  apply List.ext_getElem (ha.trans hb.symm)
  intro i hi hj
  let k := if i=0 then 0 else i+1
  have bound : k < 16 := by unfold k; split <;> omega
  let r : Index := ⟨k/4, by omega⟩
  let s : Index := ⟨k%4, by omega⟩
  have eq := congrFun (congrFun same r) s
  have n : 4*r.val+s.val = k := by simp only [r,s]; omega
  have nk : k ≠ 1 := by unfold k; split <;> omega
  have q : k-1 = i := by unfold k; split <;> omega
  simpa only [encode,n,ite_eq_right nk,q,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj,Option.getD_some] using eq

/-- A fixed-length transcript can include answers to adaptively selected
questions. It need not be additive or arise from evaluating a form. -/
theorem collision {n : Nat} (short : n ≤ 14) (record : Table → List Bool)
    (len : ∀ t, (record t).length = n) :
    ∃ a b : Table, a 0 1 = false ∧ b 0 1 = false ∧ a ≠ b ∧ record a = record b := by
  apply Classical.byContradiction
  intro no
  let f := fun bs => record (encode bs)
  have nd : ((words 15).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (words_distinct 15)
    intro a b ha hb ne eq
    have diff : encode a ≠ encode b :=
      fun e => ne (faithful ((words_exact _ _).mp ha) ((words_exact _ _).mp hb) e)
    exact no ⟨_,_,fixed a,fixed b,diff,eq⟩
  have count := GrowingPath.count_subset _ (words n) nd (by
    intro y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
    exact (words_exact _ _).mpr (len _))
  rw [List.length_map,words_count,words_count] at count
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_of_lt (by decide : 1 < 2)
    (show n < 15 by omega)) count

def add (a b : Table) : Table := fun i j => a i j ^^ b i j
def Linear (p : Probe) : Prop := ∀ a b, p (add a b) = (p a ^^ p b)

theorem kernel (ps : List Probe) (short : ps.length ≤ 14)
    (linear : ∀ p ∈ ps, Linear p) :
    ∃ a : Table, a 0 1 = false ∧ (∃ i j, a i j = true) ∧ ∀ p ∈ ps, p a = false := by
  obtain ⟨a,b,ha,hb,ne,same⟩ := collision short
    (fun t => ps.map (fun p : Probe => p t)) (fun _ => List.length_map _)
  refine ⟨add a b,by simp [add,ha,hb],?_,?_⟩
  · apply Classical.byContradiction
    intro no
    apply ne
    funext i j
    have q : (a i j ^^ b i j) ≠ true := fun h => no ⟨i,j,h⟩
    exact (show ∀ x y : Bool, (x ^^ y) ≠ true → x = y by decide) _ _ q
  · intro p hp
    have eq : p a = p b := List.map_eq_map_iff.mp same p hp
    rw [linear p hp,eq,Bool.xor_self]

abbrev Vec := Index → Bool
def plus (u v : Vec) : Vec := fun i => u i ^^ v i
def basis (i : Index) : Vec := fun j => decide (i=j)

def dot (u v : Vec) : Bool :=
  (u 0 && v 0) ^^ (u 1 && v 1) ^^ (u 2 && v 2) ^^ (u 3 && v 3)

theorem dot_swap (u v : Vec) : dot u v = dot v u := by
  simp only [dot,Bool.and_comm]

theorem xor_shuffle (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide +revert

theorem dot_add (u v w : Vec) : dot u (plus v w) = (dot u v ^^ dot u w) := by
  have dist : ∀ a b c : Bool, (a && (b ^^ c)) = ((a && b) ^^ (a && c)) := by decide
  simp only [dot,plus,dist]
  rw [xor_shuffle (u 0 && v 0) (u 0 && w 0),xor_shuffle _ _ (u 2 && v 2) (u 2 && w 2),
    xor_shuffle _ _ (u 3 && v 3) (u 3 && w 3)]

theorem dot_basis (i : Index) (v : Vec) : dot (basis i) v = v i := by
  have q : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide +revert
  rcases q with rfl|rfl|rfl|rfl <;> simp [dot,basis]

/-- The ordered evaluation uᵀ A v over the two-element field. -/
def eval (u v : Vec) : Probe := fun a => dot u (fun i => dot v (a i))

theorem entry (i j : Index) (a : Table) : eval (basis i) (basis j) a = a i j := by
  rw [eval,dot_basis,dot_basis]

theorem add_left (u v w : Vec) (a : Table) :
    eval (plus u v) w a = (eval u w a ^^ eval v w a) := by
  unfold eval
  rw [dot_swap,dot_add,dot_swap _ u,dot_swap _ v]

theorem add_right (u v w : Vec) (a : Table) :
    eval u (plus v w) a = (eval u v a ^^ eval u w a) := by
  have h : (fun i => dot (plus v w) (a i)) =
      plus (fun i => dot v (a i)) (fun i => dot w (a i)) := by
    funext i
    rw [dot_swap,dot_add,dot_swap _ v,dot_swap _ w]
    rfl
  unfold eval
  rw [h,dot_add]

theorem linear_eval (u v : Vec) : Linear (eval u v) := by
  intro a b
  have h : (fun i => dot v (add a b i)) =
      plus (fun i => dot v (a i)) (fun i => dot v (b i)) := by
    funext i
    exact dot_add v (a i) (b i)
  unfold eval
  rw [h,dot_add]

theorem missed_form (ps : List (Vec × Vec)) (short : ps.length ≤ 14) :
    ∃ a : Table, eval (basis 0) (basis 1) a = false ∧
      (∃ i j, eval (basis i) (basis j) a = true) ∧
      ∀ p ∈ ps, eval p.1 p.2 a = false := by
  let query := fun p : Vec × Vec => eval p.1 p.2
  have k := kernel (ps.map query) (by simpa) (by
    intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact linear_eval _ _)
  obtain ⟨a,fix,⟨i,j,w⟩,quiet⟩ := k
  exact ⟨a,by rw [entry,fix],⟨i,j,by rw [entry,w]⟩,
    fun p hp => quiet (query p) (List.mem_map_of_mem hp)⟩

end ProbeBudget
