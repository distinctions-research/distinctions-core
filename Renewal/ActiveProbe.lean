module

public import ProbeSharp

@[expose] public section

/-!
# The contact bound still holds with a working reference

The verifier can start with a known active comparison. We follow
the actual path for the parity customer, including all negative answers.
The perturbation agrees as a map on every query along this path.
-/
namespace ProbeSharp
open Mistake EffectPower

def parity (u v : V) := toggle (bit (dot u v))

def changed (a : ProbeBudget.Table) (u v : V) :=
  toggle (bit (dot u v) ^^ ProbeBudget.eval (vec u) (vec v) a)

theorem legitimate (a : ProbeBudget.Table) : Compatible (changed a) where
  revL u v ru _ := by
    unfold changed
    rw [opposite ru,dot_neg,bit_neg]
    exact toggle_rev _
  revR u v _ rv := by
    unfold changed
    rw [opposite rv,dot_negR,bit_neg]
    exact toggle_rev _
  splitL u v w ru rv _ _ := by
    unfold changed
    rw [project ru rv,ProbeBudget.add_left,dot_add,bit_add,
      ProbeBudget.xor_shuffle,toggle_sum _ (_ ^^ _)]
  splitR u v w _ rv rw' _ := by
    unfold changed
    rw [project rv rw',ProbeBudget.add_right,dot_addR,bit_add,
      ProbeBudget.xor_shuffle,toggle_sum _ (_ ^^ _)]

theorem honest : Compatible parity where
  revL u v _ _ := by unfold parity; rw [dot_neg,bit_neg]; exact toggle_rev _
  revR u v _ _ := by unfold parity; rw [dot_negR,bit_neg]; exact toggle_rev _
  splitL u v w _ _ _ _ := by unfold parity; rw [dot_add,bit_add,toggle_sum]
  splitR u v w _ _ _ _ := by unfold parity; rw [dot_addR,bit_add,toggle_sum]

theorem parity_law (u v : V) :
    parity u v = power (!·) (!·) (dot u v) := by
  suffices ∀ i : Int, toggle (bit i) = power (!·) (!·) i from this _
  intro i
  have p : toggle (bit 1) = (!·) := by funext b; cases b <;> rfl
  have t (k : Nat) : toggle (bit k) = iter (!·) k := by
    induction k with
    | zero => exact toggle_zero
    | succ k ih =>
      rw [Int.natCast_succ,Int.add_comm,bit_add,toggle_sum,p,ih]; rfl
  cases i with
  | ofNat n => exact t n
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1:Nat):Int) by omega,bit_neg]
    exact t (n+1)


def Test.activePath : Test → List (V × V)
  | .finish _ => []
  | .ask u v yes no => (u,v)::(if parity u v false = false ∧ parity u v true = true
      then yes.activePath else no.activePath)

theorem agree (t : Test) (op : V → V → Bool → Bool)
    (h : ∀ u v, (u,v) ∈ t.activePath → op u v = parity u v) :
    t.run op = t.run parity := by
  induction t with
  | finish _ => rfl
  | ask u v yes no ih jh =>
    have e := h u v (by simp [Test.activePath])
    simp only [Test.run,e]
    split <;> rename_i g
    · apply ih
      intro i j h'
      exact h i j (by rw [Test.activePath,ite_eq_left g]; exact List.mem_cons_of_mem _ h')
    · apply jh
      intro i j h'
      exact h i j (by rw [Test.activePath,ite_eq_right g]; exact List.mem_cons_of_mem _ h')

theorem working_escape (t : Test) (short : t.activePath.length ≤ 14) :
    ∃ op, Compatible (S:=Bool) op ∧ t.run op = t.run parity ∧ op c x = (!·) ∧
      ∃ u v, Root u ∧ Root v ∧ dot u v = -1 ∧ op u v = id := by
  let f := fun p : V × V => (vec p.1,vec p.2)
  obtain ⟨a,h0,⟨i,j,hij⟩,quiet⟩ :=
    ProbeBudget.missed_form (t.activePath.map f) (by simpa)
  refine ⟨changed a,legitimate a,agree _ _ ?_,?_,?_⟩
  · intro u v h
    have q : ProbeBudget.eval (vec u) (vec v) a = false :=
      quiet (f (u,v)) (List.mem_map_of_mem h)
    simp [changed,q,parity]
  · change changed a (axis 0) (axis 1) = _
    rw [changed,axis_bits,axis_bits,h0]
    funext s; cases s <;> rfl
  · obtain ⟨u,v,ru,rv,d,live⟩ := adjacent _ (compatible a) i j (by
      rw [action,axis_bits,axis_bits,hij]
      exact fun h => Bool.false_ne_true (congrFun h false).symm)
    refine ⟨u,v,ru,rv,d,?_⟩
    rw [changed,d]
    cases e : ProbeBudget.eval (vec u) (vec v) a with
    | false => exact False.elim (live (by rw [action,e,toggle_zero]))
    | true => exact toggle_zero


/-- The verifier may assume that c,x flips the bit even before it
starts counting queries. Rejection of every constant action is allowed. -/
theorem adaptive_live (t : Test) (accept : t.run parity = true)
    (valid : ∀ op, Compatible (S:=Bool) op → op c x = (!·) → t.run op = true →
      ∃ p q, Inverse p q ∧ ∀ u v, Root u → Root v → op u v = power p q (dot u v)) :
    15 ≤ t.activePath.length := by
  apply Classical.byContradiction
  intro h
  obtain ⟨op,ok,e,w,u,v,ru,rv,d,miss⟩ := working_escape t (by omega)
  obtain ⟨p,q,_,law⟩ := valid op ok w (e.trans accept)
  have k : q = (!·) := (show op c x = q from law c x (by decide) (by decide)).symm.trans w
  rw [law _ _ ru rv,d,rev,k] at miss
  exact Bool.false_ne_true (congrFun miss false).symm

end ProbeSharp
