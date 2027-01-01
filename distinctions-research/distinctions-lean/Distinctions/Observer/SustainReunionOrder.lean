module

public import Distinctions.Observer.SustainReunionDecision
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Locating the independent returns

Zero out the outward leg and wait by subtracting a reference history.
The two initial seeds in each new column permit every nonresonant
return bit to be chosen independently. At a multiple of three, one
can still impose the outward bit. The preceding columns then fix the
near bit. An extension up to the shared slope shows which additive
pulses can supply such return patterns in the binary response model.
-/

namespace Distinctions.Observer.Reunion.Decision

open WitnessTurn.Route

/-- Solve a column starting at its far end. Reversal preserves both
local filters. Only the finite interval is needed. -/
theorem prescribe (a : Trip.Row) (x : Bool) (n : ℕ) :
    ∃ b : Trip.Row, b (n+1) = false ∧ ((n+1)%3 ≠ 0 → b 0 = x) ∧
      ∀ t, t < n → (a t ^^ a (t+1)) = (b t ^^ b (t+1) ^^ b (t+2)) := by
  obtain ⟨c,h,z,w⟩ := Trip.choose_row (fun t => a (n-t)) false x (n+1)
  refine ⟨fun t => c (n+1-t),by simpa using z,w,?_⟩
  intro t ht
  have eq := h (n-(t+1))
  dsimp only at eq ⊢
  rw [show n-(n-(t+1)) = t+1 by omega,
      show n-(n-(t+1)+1) = t by omega] at eq
  rw [show n+1-t = n-(t+1)+2 by omega,show n+1-(t+1) = n-(t+1)+1 by omega,
      show n+1-(t+2) = n-(t+1) by omega]
  exact (show ∀ x y r s u : Bool, (x ^^ y) = (r ^^ s ^^ u) →
    (y ^^ x) = (u ^^ s ^^ r) by decide) _ _ _ _ _ eq

theorem free (d : ℕ) (r : ℕ → Bool) :
    ∃ e : Field, Prefix e d ∧ ∀ j, 0 < j → j ≤ d → (d-j)%3 ≠ 0 → e j 0 = r j := by
  choose pick rule using fun (j : ℕ) (a : Trip.Row) => prescribe a (r (j+1)) (2*d+j)
  let e : Field := Nat.rec (fun _ => false) (fun j a => pick j a)
  refine ⟨e,⟨fun j _ => (rule j (e j)).2.2,fun _ _ => rfl,?_⟩,?_⟩
  · rintro (_|j) _
    · rfl
    exact (rule j (e j)).1
  · rintro (_|j) pos le nz
    · omega
    exact (rule j (e j)).2.1 (by omega)

/-- Extend backwards in space and forwards in age. At each new column,
the age 3d value can still be fixed to zero. -/
def fill (d : ℕ) (e : Field) : ℕ → ℕ → Bool
  | 0, t => e d t
  | j+1, 0 => e (d-(j+1)) 0
  | j+1, t+1 =>
    if t < 2*d+(d-(j+1)) then e (d-(j+1)) (t+1)
    else if t+1 = 3*d then false
    else fill d e (j+1) t ^^ fill d e j t ^^ fill d e j (t+1) ^^ fill d e j (t+2)
termination_by i t => (i,t)

def extend (d : ℕ) (e : Field) : Field := fun j t => fill d e (d-j) t

variable {d : ℕ} {e : Field}

theorem unchanged (e : Field) (hj : j ≤ d) (ht : t ≤ 2*d+j) :
    extend d e j t = e j t := by
  unfold extend
  have eq : j = d-(d-j) := by omega
  generalize hk : d-j = k at *
  cases k with
  | zero => rw [fill,show j = d by omega]
  | succ k =>
    cases t with
    | zero => rw [fill,← eq]
    | succ t => rw [fill,if_pos (by omega),← eq]

/-- No change to any comparison on the old returning leg. -/
theorem shared (h : Prefix e d) (hj : j ≤ d) :
    extend d e j (3*d) = false := by
  by_cases top : j = d
  · subst j
    rw [unchanged e le_rfl (by omega),show 3*d = 2*d+d by omega,h.far _ le_rfl]
  unfold extend
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show d-j ≠ 0 by omega)
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show 3*d ≠ 0 by omega)
  rw [hk,ht,fill,if_neg (by omega),if_pos ht.symm]

def Across (e : Field) (d : ℕ) := ∀ j, j < d → ∀ t, t+1 < 3*d →
    (e j t ^^ e j (t+1)) = (e (j+1) t ^^ e (j+1) (t+1) ^^ e (j+1) (t+2))

theorem across (h : Prefix e d) : Across (extend d e) d := by
  intro j hj t ht
  by_cases lt : t < 2*d+j
  · rw [unchanged e hj.le (by omega),unchanged e hj.le (by omega),
        unchanged e hj (by omega),unchanged e hj (by omega),unchanged e hj (by omega)]
    exact h.law j hj t lt
  unfold extend
  rw [show d-j = d-(j+1)+1 by omega]
  rw [fill.eq_3 d e (d-(j+1)) t]
  simp only [if_neg (show ¬ t < 2*d+(d-(d-(j+1)+1)) by omega),
    if_neg (show t+1 ≠ 3*d by omega)]
  exact (show ∀ x a b c : Bool, (x ^^ (x ^^ a ^^ b ^^ c)) = (a ^^ b ^^ c) by decide)
    _ _ _ _

/-- Compare an earlier perfect repeat to a run with coupled changes.
The intervention in column j changes the parity by the difference
between its next comparison and the new label arriving from the left. -/
structure Response (e : Field) (f : ℕ → Bool) (d : ℕ) : Prop extends Prefix e d where
  same : ∀ j, j ≤ d → e j (3*d) = false
  after : Across e d
  pulses : ∀ j, 0 < j → j < d →
    f (d-j) = (e j (3*d-1) ^^ e (j-1) (3*d-1))

theorem realize (d : ℕ) (r : ℕ → Bool) :
    ∃ (f : ℕ → Bool) (a : Field), Response a f d ∧
      ∀ j, 0 < j → j ≤ d → (d-j)%3 ≠ 0 → a j 0 = r j := by
  obtain ⟨e,h,y⟩ := free d r
  let a := extend d e
  let f := fun i => a (d-i) (3*d-1) ^^ a (d-i-1) (3*d-1)
  have law : Law a d := by
    intro j hj t ht
    exact across h j hj t (by omega)
  refine ⟨f,a,⟨⟨law,?_,?_⟩,fun _ hj => shared h hj,across h,?_⟩,?_⟩
  · intro t ht
    exact (unchanged e (Nat.zero_le d) ht).trans (h.quiet t ht)
  · intro j hj
    exact (unchanged e hj le_rfl).trans (h.far j hj)
  · intro j _ hj
    unfold f
    rw [show d-(d-j) = j by omega]
  · intro j p le nz
    exact (unchanged e le (Nat.zero_le _)).trans (y j p le nz)


/-- Fix the mask and the successful prefix. On the next age slice the
unknown difference then propagates unchanged across columns. Exactly
one already tested location pins it down. -/
theorem determined {a : Field} {f : ℕ → Bool}
    (p : Response e f d) (q : Response a f d)
    (t : ℕ) (ht : t ≤ 3*d) (j : ℕ) (hj : j < d) : e j t = a j t := by
  suffices all : ∀ n t, t+n = 3*d → ∀ j, j < d → e j t = a j t from
    all (3*d-t) t (by omega) j hj
  intro n
  induction n using Nat.strong_induction_on with
  | h n past =>
    intro t top j hj
    by_cases final : t = 3*d
    · subst t
      exact (p.same j hj.le).trans (q.same j hj.le).symm
    have ih := past (n-1) (by omega) (t+1) (by omega)
    have next (i : ℕ) (hi : i+1 < d) : e i t = a i t ↔ e (i+1) t = a (i+1) t := by
      by_cases last : t+1 = 3*d
      · have h := (p.pulses (i+1) (by omega) hi).symm.trans (q.pulses (i+1) (by omega) hi)
        rw [show 3*d-1 = t by omega,Nat.add_sub_cancel] at h
        exact (show ∀ x y u v : Bool, (y ^^ x) = (v ^^ u) → (x = u ↔ y = v) by decide)
          _ _ _ _ h
      have g := p.after i (by omega) t (by omega)
      have k := q.after i (by omega) t (by omega)
      rw [ih i (by omega),ih (i+1) hi] at g
      have second : e (i+1) (t+2) = a (i+1) (t+2) := by
        have h : t+2 ≤ 3*d := by omega
        exact past (n-2) (by omega) _ (by omega) (i+1) hi
      rw [second] at g
      exact (show ∀ x y u v r s z : Bool, (x ^^ r) = (y ^^ s ^^ z) →
        (u ^^ r) = (v ^^ s ^^ z) → (x = u ↔ y = v) by decide) _ _ _ _ _ _ _ g k
    have equiv (i : ℕ) (hi : i < d) : e 0 t = a 0 t ↔ e i t = a i t := by
      induction i with
      | zero => rfl
      | succ i prev => exact (prev (by omega)).trans (next i hi)
    apply (equiv j hj).mp
    by_cases l : t ≤ 2*d
    · exact (p.quiet t l).trans (q.quiet t l).symm
    apply (equiv (t-2*d) (by omega)).mpr
    have equal := (p.far (t-2*d) (by omega)).trans (q.far (t-2*d) (by omega)).symm
    rwa [show 2*d+(t-2*d) = t by omega] at equal

end Distinctions.Observer.Reunion.Decision
