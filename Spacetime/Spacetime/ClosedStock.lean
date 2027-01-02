module

public import Std

@[expose] public section

/-!
Finite integer stock. An edge has signed change "returned minus issued".
Walk L allows departures from vertices in the list L. For the intended
finite graph, L lists all reachable vertices. A transaction with several
ordered stages is split into multiple edges.
-/
namespace ClosedStock

variable {V : Type} {E : V → Int → V → Prop}
variable {L : List V} {r x y z t : V} {a b d : Int}

inductive Walk (E : V → Int → V → Prop) (L : List V) : V → V → Int → Prop
  | stop (x : V) : Walk E L x x 0
  | step {x y z : V} {a b : Int} (hx : x ∈ L) (e : E x a y) (p : Walk E L y z b) :
      Walk E L x z (a+b)

theorem extend (p : Walk E L x y a) (q : Walk E L y z b) :
    Walk E L x z (a+b) := by
  induction p with
  | stop => simpa using q
  | step h e _ ih =>
    rw [Int.add_assoc]
    exact .step h e (ih q)

theorem weaken (p : Walk E L x y d) (t : V) : Walk E (t::L) x y d := by
  induction p with
  | stop => exact .stop _
  | step h e _ ih => exact .step (List.mem_cons_of_mem t h) e ih

def Neutral (E : V → Int → V → Prop) (L : List V) : Prop :=
  ∀ v d, Walk E L v v d → d = 0

/-- A single initial fill and capacity work on every allowed prefix. -/
def Fits (E : V → Int → V → Prop) (L : List V) (r : V) (fill cap : Int) : Prop :=
  ∀ v d, Walk E L r v d → 0 ≤ fill+d ∧ fill+d ≤ cap

theorem span (f : Fits E L r a b) (p : Walk E L r x d)
    {c : Int} (q : Walk E L r y c) : d-c ≤ b := by
  have := f _ _ p
  have := f _ _ q
  omega

theorem tight {lo hi : Int} (low : Walk E L r x lo) (high : Walk E L r y hi)
    (bounds : ∀ v d, Walk E L r v d → lo ≤ d ∧ d ≤ hi) :
    Fits E L r (-lo) (hi-lo) ∧
      ∀ a b, Fits E L r a b → hi-lo ≤ b := by
  refine ⟨?_, fun _ _ h => span h high low⟩
  intro v d p
  have := bounds v d p
  omega

theorem pump (p : Walk E L r x a) (q : Walk E L x x d) (k : Nat) :
    ∃ z : Int, Walk E L r x z ∧ (0 < d → a+k ≤ z) ∧ (d < 0 → z+k ≤ a) := by
  induction k with
  | zero => exact ⟨a,p,by omega,by omega⟩
  | succ k ih =>
    obtain ⟨z,h,hp,hn⟩ := ih
    exact ⟨z+d,extend h q,by omega,by omega⟩

/-- Delete repeated visits to one departure vertex. The retained walk has
the same endpoints and the same net stock change. -/
theorem cut (zero : Neutral E (t::L)) (p : Walk E (t::L) x y d) :
    Walk E L x y d ∨ ∃ v a b c,
      Walk E L x t a ∧ E t b v ∧ Walk E L v y c ∧ d = a+b+c := by
  induction p with
  | stop => exact .inl (.stop _)
  | @step x y z a b hx e _ ih =>
    rcases ih with tail | ⟨v,i,j,k,left,edge,right,eq⟩
    · rcases List.mem_cons.mp hx with h | h
      · subst x
        exact .inr ⟨y,0,a,b,.stop _,e,tail,by omega⟩
      · exact .inl (.step h e tail)
    · rcases List.mem_cons.mp hx with h | h
      · subst x
        have loop : Walk E (t::L) t t (a+i) :=
          .step (by simp) e (weaken left t)
        have := zero _ _ loop
        exact .inr ⟨v,0,j,k,.stop _,edge,right,by omega⟩
      · exact .inr ⟨v,a+i,j,k,.step h e left,edge,right,by omega⟩

/-- This induction only needs a finite bound. Shortening to a simple path
gives a better numerical bound in the written proof. -/
theorem bounded (B : Int) (nonneg : 0 ≤ B)
    (small : ∀ u d v, E u d v → -B ≤ d ∧ d ≤ B) (zero : Neutral E L) :
    ∃ M : Int, 0 ≤ M ∧ ∀ u v d, Walk E L u v d → -M ≤ d ∧ d ≤ M := by
  induction L with
  | nil =>
    refine ⟨0,by omega,?_⟩
    intro u v d p
    cases p with
    | stop => omega
    | step h _ _ => simp at h
  | cons t L ih =>
    obtain ⟨M,hM,bound⟩ := ih (fun _ _ p => zero _ _ (weaken p t))
    refine ⟨M+B+M,by omega,?_⟩
    intro u v d p
    rcases cut zero p with q | ⟨w,i,j,k,left,edge,right,eq⟩
    · have := bound _ _ _ q
      omega
    · have := bound _ _ _ left
      have := bound _ _ _ right
      have := small _ _ _ edge
      omega

/-- Restrict the graph to reachable modes. A finite usable stock exists
exactly when every directed closed walk has zero change. -/
theorem criterion (B : Int) (nonneg : 0 ≤ B)
    (small : ∀ u d v, E u d v → -B ≤ d ∧ d ≤ B)
    (reachable : ∀ v, ∃ d, Walk E L r v d) :
    (∃ a b : Int, Fits E L r a b) ↔ Neutral E L := by
  constructor
  · rintro ⟨a,b,h⟩ v d q
    obtain ⟨i,p⟩ := reachable v
    obtain ⟨z,w,up,down⟩ := pump p q (b.toNat+1)
    have := span h p w
    have := span h w p
    omega
  · intro zero
    obtain ⟨M,_,bound⟩ := bounded B nonneg small zero
    refine ⟨M,M+M,?_⟩
    intro v d p
    have := bound _ _ _ p
    omega

/-- The same available route back forces agreement of the outward changes. -/
theorem same_return (zero : Neutral E L) (p : Walk E L x y a)
    (q : Walk E L x y b) (back : Walk E L y x d) : a = b := by
  have := zero _ _ (extend p back)
  have := zero _ _ (extend q back)
  omega

/-- In a strongly connected graph zero circulation is equivalent to
having an integer potential on the actual modes. -/
theorem potential (root : V) (listed : ∀ x, x ∈ L)
    (connected : ∀ x y, ∃ d, Walk E L x y d) :
    Neutral E L ↔ ∃ f : V → Int, ∀ u d v, E u d v → d = f v - f u := by
  constructor
  · intro zero
    let f (v : V) := Classical.choose (connected root v)
    have toV : ∀ v, Walk E L root v (f v) := fun v =>
      Classical.choose_spec (connected root v)
    refine ⟨f,?_⟩
    intro u d v e
    obtain ⟨i,p⟩ := connected v root
    have one : Walk E L u v (d+0) := .step (listed u) e (.stop v)
    have := same_return zero (extend (toV u) one) (toV v) p
    omega
  · rintro ⟨f,h⟩ v d p
    have telescope : ∀ x y w, Walk E L x y w → w = f y - f x := by
      intro x y w g
      induction g with
      | stop => omega
      | step _ e _ ih =>
        have := h _ _ _ e
        omega
    have := telescope _ _ _ p
    omega

#print axioms ClosedStock.potential
#print axioms ClosedStock.tight
#print axioms ClosedStock.criterion
end ClosedStock
