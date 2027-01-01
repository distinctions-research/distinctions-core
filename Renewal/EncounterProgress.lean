module

public import Encounter

@[expose] public section

/-! The obstruction on one side gives an earlier descent whose
opposite side is automatically clear. -/
namespace BoundedEncounter

theorem find_one {w : Word} {k : Nat} (p : lag w = some k) :
    ∃ u, w = List.replicate k false ++ true :: u := by
  induction w generalizing k with
  | nil => simp [lag] at p
  | cons x w ih =>
    cases x with
    | true =>
      simp [lag] at p
      subst k
      exact ⟨w,rfl⟩
    | false =>
      cases e : lag w with
      | none => simp [lag,bump,e] at p
      | some n =>
        simp [lag,bump,e] at p
        obtain ⟨u,hu⟩ := ih e
        subst k
        exact ⟨u,by rw [hu,List.replicate_succ,List.cons_append]⟩

theorem obstacle {h : Nat} {l : Word} (size : 2 ≤ h) (bad : ¬clear h l) :
    ∃ q z, l = q ++ true :: false :: false :: z := by
  unfold clear at bad
  cases e : lag l.reverse with
  | none => simp [e,bump,pass] at bad
  | some n =>
    simp [e,bump,pass] at bad
    obtain ⟨u,hu⟩ := find_one e
    have k := congrArg List.reverse hu
    rw [List.reverse_reverse,List.reverse_append,List.reverse_replicate,List.reverse_cons,
      List.append_assoc] at k
    obtain ⟨m,hm⟩ : ∃ m : Nat, n=m+2 := ⟨n-2,by omega⟩
    rw [hm,List.replicate_succ,List.replicate_succ] at k
    exact ⟨u.reverse,List.replicate m false,k⟩

def enabled (h : Nat) (w : Word) :=
  ∃ l r, w = down l r ∧ clear h l ∧ clear h (mirror r)

theorem instant {h : Nat} (size : 2 ≤ h) (z : Word) :
    clear h (mirror (false :: z)) := by
  simp [clear,mirror,lag,bump,pass,List.map_reverse]
  omega

theorem earlier {h : Nat} (size : 2 ≤ h) (l r : Word)
    (bad : ¬clear h l) :
    ∃ q z, down l r = down q z ∧ q.length < l.length ∧ clear h (mirror z) := by
  obtain ⟨q,z,e⟩ := obstacle size bad
  subst l
  refine ⟨q,false :: (z ++ true :: false :: r),?_,?_,instant size _⟩
  · simp [down]
  · simp

theorem advance {h : Nat} (size : 2 ≤ h) (l r : Word)
    (right : clear h (mirror r)) : enabled h (down l r) := by
  by_cases good : clear h l
  · exact ⟨l,r,rfl,good,right⟩
  · obtain ⟨q,z,e,short,ok⟩ := earlier size l r good
    rw [e]
    exact advance size q z ok
termination_by l.length

theorem progress {h : Nat} (size : 2 ≤ h) (l r : Word)
    (ok : legal h (down l r)) :
    ∃ q z, down l r = down q z ∧ legal h (meet q z) := by
  have can : enabled h (down l r) := by
    by_cases good : clear h (mirror r)
    · exact advance size l r good
    · obtain ⟨q,z,e,_,short⟩ := earlier size (mirror r) (mirror l) good
      obtain ⟨a,b,eq,x,y⟩ := advance size q z short
      have k := congrArg mirror (((reflect l r).2.trans e).trans eq)
      rw [twice,(reflect _ _).2] at k
      exact ⟨mirror b,mirror a,k,y,by rwa [twice]⟩
  obtain ⟨q,z,eq,g⟩ := can
  rw [eq] at ok
  exact ⟨q,z,eq,(swap_iff ok).mpr g⟩


/-- At cap one the first and last descents are both blocked. -/
theorem jam : legal 1 [true,false,true,false] ∧
    ∀ l r, [true,false,true,false] = down l r → ¬legal 1 (meet l r) := by
  constructor
  · simp [legal,mirror,scan,bump,pass]
  intro l r e
  have n : l.length ≤ 2 := by
    have k := congrArg List.length e
    simp [down] at k
    omega
  cases l with
  | nil =>
    simp [down] at e
    subst r
    simp [meet,legal,scan,bump,mirror,pass]
  | cons a l =>
    cases l with
    | nil => simp [down] at e
    | cons b l =>
      have small : l=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at n; omega)
      subst l
      simp [down] at e
      rcases e with ⟨rfl,rfl,rfl⟩
      simp [meet,legal,scan,bump,mirror,pass]

def invs : Word → Nat
  | [] => 0
  | true::t => t.count false + invs t
  | false::t => invs t

theorem counts (l r : Word) (x : Bool) :
    (down l r).count x = (meet l r).count x := by
  unfold down meet
  cases x <;> simp [List.count_append,List.count_cons]

theorem decrease (l r : Word) : invs (down l r) = invs (meet l r)+1 := by
  induction l with
  | nil =>
    simp [invs,down,meet,List.count_cons]
    omega
  | cons a l ih =>
    change invs (a :: down l r) = invs (a :: meet l r) + 1
    cases a <;> simp only [invs,counts,ih] <;> omega


def target (w : Word) :=
  List.replicate (w.count false) false ++ List.replicate (w.count true) true

theorem normal (w : Word) (finished : ∀ l r, w ≠ down l r) : w = target w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have t := ih (fun l r e => finished (a::l) r (congrArg (a :: ·) e))
    cases a with
    | false =>
      have f : target (false::w) = false :: target w := by
        simp [target,List.count_cons,List.replicate_succ]
      rw [f]; exact congrArg _ t
    | true =>
      have n : w.count false = 0 := by
        cases k : w.count false with
        | zero => rfl
        | succ m =>
          unfold target at t
          rw [k,List.replicate_succ] at t
          exact False.elim (finished [] _ (congrArg (true :: ·) t))
      have f : target (true::w) = true :: target w := by
        simp [target,List.count_cons,List.replicate_succ,n]
      rw [f]; exact congrArg _ t

inductive Sorts (h : Nat) : Word → Word → Prop where
  | stop (v) : legal h v → Sorts h v v
  | step (l r z) : legal h (down l r) → Sorts h (meet l r) z → Sorts h (down l r) z

theorem sort {h : Nat} (size : 2 ≤ h) (w : Word) (ok : legal h w) :
    Sorts h w (target w) := by
  by_cases done : ∀ l r, w ≠ down l r
  · rw [← normal w done]
    exact .stop _ ok
  · obtain ⟨l,q⟩ := Classical.not_forall.mp done
    obtain ⟨r,bad⟩ := Classical.not_forall.mp q
    have e := Classical.byContradiction bad
    obtain ⟨a,b,d,v⟩ := progress size l r (e ▸ ok)
    have p := e.trans d
    have dec : invs (meet a b) < invs w := by rw [p,decrease]; omega
    have later := sort size (meet a b) v
    have k : target (down a b) = target (meet a b) := by simp only [target,counts]
    rw [p,k]
    exact .step _ _ _ (p ▸ ok) later
termination_by invs w

end BoundedEncounter
