module

public import ProbeBudget
public import Comparison

@[expose] public section

/-!
# The minimum number of ordered neutral tests is fifteen

The upper bound holds for reversible actions on any state type.
For the lower bound, one bit suffices as a customer. Any list of at
most fourteen tests admits a nonzero bilinear flip that escapes them,
obeys both triangle laws and both inverse laws, and cannot be generated
by the integer pairing.
-/
namespace ProbeSharp
open Mistake EffectPower

def total (u : V) := u.a+u.b+u.c+u.d
def bit (n : Int) := decide (n%2 = 1)

def vec (u : V) : ProbeBudget.Vec := fun i =>
  let w := coords u (total u / 2)
  bit (if i = 0 then w.a else if i = 1 then w.b else if i = 2 then w.c else w.d)

theorem even {u : V} (hu : Root u) : total u % 2 = 0 := by
  have all : roots.all (fun v => decide (total v % 2 = 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all u hu)

theorem bit_add (i j : Int) : bit (i+j) = (bit i ^^ bit j) := by
  unfold bit
  by_cases a : i%2=1 <;> by_cases b : j%2=1 <;>
    simp [a,b] <;> omega

theorem bit_neg (i : Int) : bit (-i) = bit i := by
  simp [bit] <;> omega

theorem project {u v : V} (hu : Root u) (hv : Root v) :
    vec (plus u v) = ProbeBudget.plus (vec u) (vec v) := by
  have a := even hu
  have b := even hv
  funext i
  simp only [vec,ProbeBudget.plus,← bit_add,coords]
  congr 1
  simp only [total,plus] at *
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem opposite {u : V} (hu : Root u) : vec (neg u) = vec u := by
  have a := even hu
  funext i
  simp only [vec,coords]
  conv => rhs; rw [← bit_neg]
  congr 1
  simp only [total,neg] at *
  split <;> try omega
  split <;> try omega
  split <;> omega

def axis (i : ProbeBudget.Index) : V :=
  if i = 0 then c else if i = 1 then x else if i = 2 then y else z

theorem axis_root (i : ProbeBudget.Index) : Root (axis i) := by decide +revert
theorem axis_bits (i : ProbeBudget.Index) : vec (axis i) = ProbeBudget.basis i := by
  funext j
  revert i j
  decide +kernel

def toggle (b : Bool) : Bool → Bool := fun s => s ^^ b
def action (a : ProbeBudget.Table) (u v : V) := toggle (ProbeBudget.eval (vec u) (vec v) a)

theorem toggle_sum (b c : Bool) : toggle (b ^^ c) = toggle b ⋄ toggle c := by
  funext s
  exact (Bool.xor_assoc _ _ _).symm

theorem toggle_zero : toggle false = id := by funext s; simp [toggle]

theorem toggle_rev (b : Bool) : Inverse (toggle b) (toggle b) := by
  constructor <;> rw [← toggle_sum,Bool.xor_self,toggle_zero]

structure Compatible {S : Type} (op : V → V → S → S) : Prop where
  revL : ∀ u v, Root u → Root v → Inverse (op u v) (op (neg u) v)
  revR : ∀ u v, Root u → Root v → Inverse (op u v) (op u (neg v))
  splitL : ∀ u v w, Root u → Root v → Root w → Root (plus u v) →
    op (plus u v) w = op u w ⋄ op v w
  splitR : ∀ u v w, Root u → Root v → Root w → Root (plus v w) →
    op u (plus v w) = op u v ⋄ op u w

theorem compatible (a : ProbeBudget.Table) : Compatible (action a) where
  revL u v ru _ := by unfold action; rw [opposite ru]; exact toggle_rev _
  revR u v _ rv := by unfold action; rw [opposite rv]; exact toggle_rev _
  splitL u v w ru rv _ _ := by
    unfold action
    rw [project ru rv,ProbeBudget.add_left,toggle_sum]
  splitR u v w _ rv rw' _ := by
    unfold action
    rw [project rv rw',ProbeBudget.add_right,toggle_sum]

def Sufficient (ps : List (V × V)) (S : Type) :=
  ∀ op : V → V → S → S, Compatible op → (∀ u v, (u,v) ∈ ps → op u v = id) →
    ∃ p q : S → S, Inverse p q ∧
      ∀ u v, Root u → Root v → op u v = power p q (dot u v)

theorem fifteen (S : Type) : Sufficient tests S := by
  intro op h quiet
  let d : Rule S := ⟨op,h.revL,h.revR,h.splitL,h.splitR,quiet⟩
  exact ⟨d.unit,d.minus,d.invertible,fun _ _ a b => d.root_table a b⟩

def bridge (i : ProbeBudget.Index) := if i = 0 then x else c

theorem link (i j : ProbeBudget.Index) :
    let u := axis i
    let v := axis j
    let t := bridge i
    dot u v = -1 ∨
      (Root t ∧ Root (plus v t) ∧ dot u t = -1 ∧
        (dot u (plus v t) = -1 ∨ (dot u (plus v t) = 1 ∧ Root (neg (plus v t))))) := by
  revert i j
  decide +kernel

theorem adjacent (op : V → V → Bool → Bool) (ok : Compatible op)
    (i j : ProbeBudget.Index) (live : op (axis i) (axis j) ≠ id) :
    ∃ u v, Root u ∧ Root v ∧ dot u v = -1 ∧ op u v ≠ id := by
  apply Classical.byContradiction
  intro no
  have silent (u v : V) (ru : Root u) (rv : Root v) (d : dot u v = -1) : op u v = id :=
    Classical.byContradiction (fun ne => no ⟨u,v,ru,rv,d,ne⟩)
  apply live
  have a := axis_root i
  have b := axis_root j
  rcases link i j with d|⟨rt,rs,f,g⟩
  · exact silent _ _ a b d
  have eq := ok.splitR _ _ _ a b rt rs
  rw [silent _ _ a rt f,right] at eq
  rw [← eq]
  rcases g with d|⟨d,rn⟩
  · exact silent _ _ a rs d
  · have inv := (ok.revR _ _ a rs).forward
    rw [silent _ _ a rn (by rw [dot_negR,d]),right] at inv
    exact inv

/-- The escaping action is silent at (c,x) yet active at another
ordered pair with exactly the same integer dot product. -/
theorem escape (ps : List (V × V)) (short : ps.length ≤ 14) :
    ∃ op : V → V → Bool → Bool, Compatible op ∧
      (∀ u v, (u,v) ∈ ps → op u v = id) ∧ op c x = id ∧
      ∃ u v, Root u ∧ Root v ∧ dot u v = -1 ∧ op u v ≠ id := by
  let toPair := fun p : V × V => (vec p.1,vec p.2)
  obtain ⟨a,h0,⟨i,j,hij⟩,quiet⟩ :=
    ProbeBudget.missed_form (ps.map toPair) (by simpa)
  have quiet' : ∀ u v, (u,v) ∈ ps → action a u v = id := by
    intro u v hv
    have h : ProbeBudget.eval (vec u) (vec v) a = false :=
      quiet (toPair (u,v)) (List.mem_map_of_mem hv)
    rw [action,h,toggle_zero]
  have k : action a c x = id := by
    change action a (axis 0) (axis 1) = id
    rw [action,axis_bits,axis_bits,h0,toggle_zero]
  refine ⟨_,compatible a,quiet',k,adjacent _ (compatible a) i j ?_⟩
  rw [action,axis_bits,axis_bits,hij]
  exact fun t => Bool.false_ne_true (congrFun t false).symm

/-- The lower bound even allows arbitrary ordered pairs in the test list.
The conclusion is only required on the 24 roots. -/
theorem fourteen (ps : List (V × V)) (short : ps.length ≤ 14) :
    ¬ Sufficient ps Bool := by
  intro works
  obtain ⟨op,h,silent,k,u,v,ru,rv,d,live⟩ := escape ps short
  obtain ⟨p,q,_,law⟩ := works op h silent
  apply live
  rw [law _ _ ru rv,d,rev]
  exact (show op c x = q from law c x (by decide) (by decide)).symm.trans k

/-- Exact optimality for a fixed list of identity tests under both
inverse and triangle laws, with no symmetry assumption on the action. -/
theorem minimum :
    tests.length = 15 ∧ (∀ S : Type, Sufficient tests S) ∧
    ∀ ps, Sufficient ps Bool → 15 ≤ ps.length := by
  refine ⟨neutral.1,fifteen,?_⟩
  intro ps h
  by_cases k : ps.length ≤ 14
  · exact False.elim (fourteen ps k h)
  · omega

/-! An adaptive verifier must still take at least fifteen contacts
when every answer says the operation is the identity. -/
inductive Test
  | finish : Bool → Test
  | ask : V → V → Test → Test → Test

def Test.run (op : V → V → Bool → Bool) : Test → Bool
  | .finish accepted => accepted
  | .ask u v yes no =>
    if op u v false = false ∧ op u v true = true then yes.run op else no.run op

def Test.path : Test → List (V × V)
  | .finish _ => []
  | .ask u v yes _ => (u,v)::yes.path

theorem same_path (t : Test) (op : V → V → Bool → Bool)
    (quiet : ∀ u v, (u,v) ∈ t.path → op u v = id) :
    t.run op = t.run (fun _ _ => id) := by
  induction t with
  | finish _ => rfl
  | ask u v yes no ih _ =>
    have q := quiet u v (by simp [Test.path])
    have tail := ih (fun i j h => quiet i j (List.mem_cons_of_mem (u,v) h))
    simp only [Test.run,q,id_eq,and_self,ite_true,tail]

theorem adaptive (t : Test) (accept : t.run (fun _ _ => id) = true)
    (valid : ∀ op : V → V → Bool → Bool, Compatible op → t.run op = true →
      ∃ p q : Bool → Bool, Inverse p q ∧
        ∀ u v, Root u → Root v → op u v = power p q (dot u v)) :
    15 ≤ t.path.length := by
  apply minimum.2.2
  intro op h quiet
  exact valid op h ((same_path t op quiet).trans accept)

end ProbeSharp
