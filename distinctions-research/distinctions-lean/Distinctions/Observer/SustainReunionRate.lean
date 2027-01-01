module

public import Distinctions.Observer.SustainReunionFresh
public import Distinctions.Observer.SustainReunionDecision

@[expose] public section

/-!
# The price of waiting for a second trip

One sample supplies all 12d+1 comparisons and labels at the initial
depth. We charge one attempt for every first qualification. A fixed
mask can add an arbitrary fixed parity pattern on the proposed prefix.
No further properties of the mask are used for the upper bound.
-/

namespace Distinctions.Observer.Reunion.Fresh

open WitnessTurn WitnessTurn.Route WitnessTurn.Route.Trip.Cut

variable {d : ℕ}

abbrev Attempts (d : ℕ) := OnRoute (fun c : Supply d => old c) d

noncomputable instance (d : ℕ) : Fintype (Attempts d) := by
  classical
  exact Fintype.ofFinite _

/-- Attach 6d arbitrary columns on the left of the original launch. -/
def extend (c : Config d) : Supply d := fun i =>
  if h : 6*d ≤ i.val then c ⟨i.val-6*d,by omega⟩ else (0,0)

theorem old_run (c : Config d) (j : ℕ) (hj : j ≤ d) (t : ℕ) (ht : t ≤ 2*d+j) :
    run c j t = old (extend c) j t := by
  obtain ⟨v,init,step,read⟩ := evolution (extend c)
  let w : ℕ → Line := fun t k => v (3*d+t) (6*d+k)
  have a (k : Fin (6*d+1)) : w (k.val/2) k.val = c k := by
    unfold w
    rw [show 3*d+k.val/2 = (6*d+k.val)/2 by omega]
    have e := init ⟨6*d+k.val, by omega⟩
    simpa only [extend,dif_pos (show 6*d ≤ 6*d+k.val by omega),Nat.add_sub_cancel_left] using e
  have b (k : ℕ) (_ : k ≤ 6*d) (t : ℕ) (ht : 2*(t+1) ≤ k) :
      Four.step (w t (k-1)).2 (w (t+1) k) = w t k := by
    unfold w
    rw [show 6*d+(k-1) = 6*d+k-1 by omega]
    exact step _ _
  rw [unique c w a b j hj t ht,old,read]
  unfold w
  rw [show 6*d+(5*d+j) = 5*(2*d)+(d+j) by omega]

theorem positive_attempts (d : ℕ) (pos : 0 < d) : 0 < Fintype.card (Attempts d) := by
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp (Trip.Cut.positive d pos)
  have eq (j : ℕ) (le : j ≤ d) (t : ℕ) (ht : t ≤ 2*d+j) :
      flags (old (extend q.val)) j t = flags (run q.val) j t :=
    congrArg (fun p : Four.State => turns p.1) (old_run _ j le t ht).symm
  have p := q.property
  exact Fintype.card_pos_iff.mpr ⟨⟨extend q.val, pos,
    (eq d le_rfl _ le_rfl).trans p.launch,
    (eq 0 (Nat.zero_le d) _ le_rfl).trans p.left,
    (eq 0 (Nat.zero_le d) _ (Nat.zero_le _)).trans p.depart,
    fun t a b => (eq 0 (Nat.zero_le d) t b.le).trans (p.wait t a b),
    fun j a b => (eq j b.le _ le_rfl).trans (p.out j a b),
    fun j a b => (eq j b.le _ (Nat.zero_le _)).trans (p.back j a b)⟩⟩

def Pass (d : ℕ) (r : Log d) := {x : Attempts d // early x.val = r}

noncomputable instance (d : ℕ) (r : Log d) : Fintype (Pass d r) := by
  classical
  unfold Pass
  exact Fintype.ofFinite _

theorem innovations (pos : 0 < d) (r : Log d) :
    ∃ c : Supply d, Invisible (old c) d ∧ early c = r := by
  obtain ⟨c,a,b⟩ := fresh_colors pos (fun t => Trip.code (r t))
  have quiet (j : ℕ) (le : j ≤ d) (t : ℕ) (ht : t ≤ 2*d+j) :
      flags (old c) j t = false := by
    unfold flags
    rw [a j le t ht]
    rfl
  refine ⟨c,⟨quiet 0 (Nat.zero_le d),fun j hj => quiet j hj _ le_rfl,
    fun j hj => quiet j hj _ (Nat.zero_le _)⟩,?_⟩
  funext t
  unfold early flags
  rw [b,Trip.flag_code]

theorem old_add (a c : Supply d) : old (flip a c) = perturb (old c) (old a) := by
  unfold old
  rw [run_add]
  rfl

theorem early_add (a c : Supply d) (t : Fin (3*d)) :
    early (flip a c) t = (early c t ^^ early a t) := by
  unfold early
  rw [run_add]
  exact (show ∀ x y : Color, turns (WitnessTurn.add x y) = (turns x ^^ turns y) by decide) _ _

/-- Pair each initial cut with its observed early word and a cut yielding
the chosen target. Both maps are implemented by the same translations. -/
theorem separate (d : ℕ) (pos : 0 < d) (r : Log d) :
    Nonempty (Attempts d ≃ Log d × Pass d r) := by
  choose seed properties using fun t : Log d => innovations pos (fun i => t i ^^ r i)
  let move (t : Log d) (x : Attempts d) : Attempts d :=
    ⟨flip (seed t) x.val,by simp only [old_add]; exact (properties t).1.keep x.property⟩
  have inv (t : Log d) (x : Attempts d) : move t (move t x) = x :=
    Subtype.ext (twice _ x.val)
  have obs (t : Log d) (x : Attempts d) (i : Fin (3*d)) :
      early (move t x).val i = (early x.val i ^^ (t i ^^ r i)) := by
    change early (flip (seed t) x.val) i = _
    rw [early_add,(properties t).2]
  have good (x : Attempts d) : early (move (early x.val) x).val = r := by
    funext i
    rw [obs]
    exact (show ∀ a b : Bool, (a ^^ (a ^^ b)) = b by decide) _ _
  have back (t : Log d) (x : Pass d r) : early (move t x.val).val = t := by
    funext i
    rw [obs,x.property]
    exact (show ∀ a b : Bool, (b ^^ (a ^^ b)) = a by decide) _ _
  refine ⟨{ toFun := fun x => (early x.val,⟨move (early x.val) x,good x⟩)
            invFun := fun y => move y.1 y.2.val
            left_inv := fun x => inv _ _
            right_inv := ?_ }⟩
  rintro ⟨t,x⟩
  apply Prod.ext (back t x)
  apply Subtype.ext
  change move (early (move t x.val).val) (move t x.val) = x.val
  rw [back t x]
  exact inv _ _

/-- Every fixed target has the same probability, including one shifted by
a fixed omission mask. The first route has already been selected. -/
theorem access (d : ℕ) (pos : 0 < d) (r : Log d) :
    Fintype.card (Attempts d) = 2^(3*d) * Fintype.card (Pass d r) := by
  obtain ⟨a⟩ := separate d pos r
  rw [Fintype.card_congr a,Fintype.card_prod]
  unfold Log
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

/-- Pay three only upon reaching a later test. At spans at least two the
gross fare is bounded by 3/64 of a unit toll per first qualification. -/
theorem fare (d : ℕ) (span : 2 ≤ d) (r : Log d) (paid : ℕ)
    (late : paid ≤ Fintype.card (Pass d r)) :
    64 * (3 * paid) ≤ 3 * Fintype.card (Attempts d) ∧
    3 * paid < Fintype.card (Attempts d) := by
  have a : 64 * paid ≤ Fintype.card (Attempts d) := by
    rw [access d (by omega) r]
    have power : 2^6 ≤ (2:ℕ)^(3*d) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mul_le_mul power late
  have pos := positive_attempts d (by omega)
  omega

end Distinctions.Observer.Reunion.Fresh
