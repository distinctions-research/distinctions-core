module

public import LivingGate

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# One visible current suffices after an endpoint tilt

On a labeled edge let P and F be the signed pivot and collision counts.
The two assumptions are the path accounting rule ΔD = 2P - F and local
odds q^(uP+vF) measured against a positive reversible reference weight.
Start both experiments with weights proportional to reference * q^(-vD).
Every hidden trajectory with given P then has the same reversal odds.
The visible identity allows arbitrary signed drives, zero weights and
any finite list pairing all completions with their reversals.

The second part supplies a local turnover test and an invertible defect
exchange. To combine the models, one must identify the occupied signs
with the counted groups and satisfy the same edge hypotheses.
-/

namespace VisibleTally

/-- Cross-multiplication handles negative exponents without division. -/
def Odds (q : Nat) (e : Int) (a b : Nat) :=
  a * q^(-e).toNat = b * q^e.toNat

variable {q a b c d : Nat} {e f : Int}

theorem odds_product (pos : 0 < q) (x : Odds q e a b) (y : Odds q f c d) :
    Odds q (e+f) (a*c) (b*d) := by
  unfold Odds at x y ⊢
  apply Nat.mul_right_cancel (Nat.pow_pos (n := (-e).toNat + (-f).toNat) pos)
  have eq : (e+f).toNat + ((-e).toNat + (-f).toNat) =
      (-(e+f)).toNat + (e.toNat + f.toNat) := by omega
  rw [Nat.mul_assoc (b*d),← Nat.pow_add,eq,Nat.pow_add,Nat.pow_add,Nat.pow_add]
  calc
    _ = (a * q^(-e).toNat) * (c * q^(-f).toNat) * q^(-(e+f)).toNat := by ac_rfl
    _ = _ := by rw [x,y]; ac_rfl

theorem odds_cancel (h : Odds q e (a*c) (b*c)) (pos : 0 < c) : Odds q e a b := by
  unfold Odds at *
  rw [Nat.mul_right_comm a c,Nat.mul_right_comm b c] at h
  exact Nat.mul_right_cancel pos h

variable {V : Type}

/-- The two starting laws use the same tilted weights. All weights
and paired transition factors are scaled to integers. -/
structure Model (V : Type) where
  q : Nat
  pos : 0 < q
  u : Int
  v : Int
  D : V → Int
  ref : V → Nat
  support : ∀ x, 0 < ref x
  start : V → Nat
  tilt : ∀ x y, Odds q (v * (D y - D x)) (start x * ref y) (start y * ref x)

/-- A pair of complete histories. Each call appends a forward factor
and prepends its reverse factor. Include idle or rejected calls too. -/
inductive Paired (m : Model V) : V → V → Int → Int → Nat → Nat → Prop
  | nil (x) : Paired m x x 0 0 1 1
  | call {x y z p f a b P F A B}
      (stock : m.D y - m.D x = 2*p - f)
      (edge : Odds m.q (m.u*p+m.v*f) (m.ref x*a) (m.ref y*b))
      (tail : Paired m y z P F A B) :
      Paired m x z (p+P) (f+F) (a*A) (B*b)

variable {m : Model V} {x y : V} {P F : Int} {A B : Nat}

theorem join_pairs {z : V} {p f : Int} {a b : Nat}
    (h : Paired m x y P F A B) (g : Paired m y z p f a b) :
    Paired m x z (P+p) (F+f) (A*a) (b*B) := by
  induction h with
  | nil => simpa using g
  | call stock edge _ ih =>
    simpa only [Int.add_assoc,Nat.mul_assoc] using Paired.call stock edge (ih g)

/-- Reversal exchanges the masses and negates both signed counts. -/
theorem reverse_path (h : Paired m x y P F A B) :
    Paired m y x (-P) (-F) B A := by
  induction h with
  | nil => simpa using Paired.nil (m := m) _
  | @call x y z p f a b P F A B stock edge _ ih =>
    have rev : Odds m.q (m.u*(-p)+m.v*(-f)) (m.ref y*b) (m.ref x*a) := by
      rw [Int.mul_neg,Int.mul_neg,← Int.neg_add]
      simpa only [Odds,Int.neg_neg] using Eq.symm edge
    have r : Paired m y x (-p) (-f) b a := by
      simpa using Paired.call (m := m) (x := y) (y := x) (p := -p) (f := -f)
        (by omega) rev (Paired.nil x)
    rw [show -(p+P)= -P + -p by omega,show -(f+F)= -F + -f by omega]
    exact join_pairs ih r

theorem trajectory_account (h : Paired m x y P F A B) :
    m.D y - m.D x = 2*P - F ∧
    Odds m.q (m.u*P+m.v*F) (m.ref x*A) (m.ref y*B) := by
  induction h with
  | nil x => simp [Odds]
  | @call x y z p f a b P F A B stock edge _ ih =>
    refine ⟨by omega,?_⟩
    apply odds_cancel (c := m.ref y) _ (m.support y)
    have k := odds_product m.pos edge ih.2
    rw [Int.mul_add,Int.mul_add,
      show m.u*p+m.u*P+(m.v*f+m.v*F)=m.u*p+m.v*f+(m.u*P+m.v*F) by omega]
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using k

theorem one_tally (h : Paired m x y P F A B) :
    Odds m.q ((m.u+2*m.v)*P) (m.start x*A) (m.start y*B) := by
  obtain ⟨stock,path⟩ := trajectory_account h
  have k := odds_product m.pos path (m.tilt x y)
  rw [stock,Int.mul_sub,Int.mul_left_comm m.v 2,
    show m.u*P+m.v*F+(2*(m.v*P)-m.v*F)=(m.u+2*m.v)*P by
      rw [Int.add_mul,Int.mul_assoc]; omega] at k
  apply odds_cancel (c := m.ref x*m.ref y) _ (Nat.mul_pos (m.support x) (m.support y))
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using k

/-- Each entry gives one forward mass and the mass of its reverse.
The list must enumerate the intended observation and its reverse in
matching order. No restriction is placed on the hidden F or endpoints. -/
def Completion (m : Model V) (k : Int) (r : Nat × Nat) :=
  ∃ x y F A B, Paired m x y k F A B ∧
    r.1 = m.start x*A ∧ r.2 = m.start y*B

theorem visible_tally (m : Model V) (k : Int) (rs : List (Nat × Nat))
    (paired : ∀ r ∈ rs, Completion m k r) :
    Odds m.q ((m.u+2*m.v)*k) (rs.map Prod.fst).sum (rs.map Prod.snd).sum := by
  induction rs with
  | nil => simp [Odds]
  | cons r rs ih =>
    obtain ⟨x,y,F,A,B,h,a,b⟩ := paired r (by simp)
    have tail := ih (fun t u => paired t (by simp [u]))
    have head := one_tally h
    unfold Odds at tail head ⊢
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,a,b,
      Nat.add_mul,Nat.add_mul,head,tail]

/-- At cancellation every paired observation and its time reversal
have equal mass, for the specified start. -/
theorem tally_cancels (m : Model V) (k : Int) (rs : List (Nat × Nat))
    (paired : ∀ r ∈ rs, Completion m k r) (cancel : m.u + 2*m.v = 0) :
    (rs.map Prod.fst).sum = (rs.map Prod.snd).sum := by
  simpa [Odds,cancel] using visible_tally m k rs paired

end VisibleTally

namespace VisibleTally
open LivingRing

variable {A : Type}

/-- A full slot contributes its local order. An empty slot contributes
nothing. Untouched slots outside the triple add the same amount twice. -/
def signedSlot (x : Cell A) : Int :=
  if x.2.isSome then (if x.1 then 1 else -1) else 0

def occupied (x : Triple A) := signedSlot x.1 + signedSlot x.2.1 + signedSlot x.2.2

def readyFrame (a b : Bool) (payload : A) (z : Cell A) : Triple A :=
  ((a,none),(b,some payload),z)

/-- The original LivingGate rule conserves the signed occupied count
exactly on aligned inputs. Otherwise its change has magnitude two. -/
theorem occupied_change (a b : Bool) (payload : A) (z : Cell A) :
    let x := readyFrame a b payload z
    let delta := occupied (handoff x) - occupied x
    (delta = 0 ↔ a = b) ∧ (a ≠ b → delta = 2 ∨ delta = -2) := by
  cases a <;> cases b <;>
    simp [readyFrame,occupied,signedSlot,handoff] <;> omega

/-- A balanced turnover with symmetric reference traffic can be
inserted as a silent call into a paired trajectory. D must be the
occupied count plus the common contribution of the rest of the system. -/
theorem aligned_insertion {V : Type} {m : Model V} {x y z : V}
    {P F : Int} {a b A₁ B₁ : Nat} (s : Bool) (payload : A) (other : Cell A)
    (rest : Int)
    (before : m.D x = rest + occupied (readyFrame s s payload other))
    (after : m.D y = rest + occupied (handoff (readyFrame s s payload other)))
    (symmetric : m.ref x*a = m.ref y*b)
    (tail : Paired m y z P F A₁ B₁) :
    Paired m x z P F (a*A₁) (B₁*b) := by
  have conserved := (occupied_change s s payload other).1.mpr rfl
  have stock : m.D y - m.D x = 2*0 - 0 := by omega
  have edge : Odds m.q (m.u*0 + m.v*0) (m.ref x*a) (m.ref y*b) := by
    simp [Odds,symmetric]
  simpa using Paired.call stock edge tail

/-- Exchange the mismatch of the first two signs with one external
parity bit. Retain every payload and the second and third signs. -/
def exchangeDefect (v : Triple A × Bool) : Triple A × Bool :=
  let x := v.1
  (((x.2.1.1 ^^ v.2,x.1.2),x.2),x.1.1 ^^ x.2.1.1)

theorem defect_involution (v : Triple A × Bool) :
    exchangeDefect (exchangeDefect v) = v := by
  have r : ∀ a b : Bool, (b ^^ (a ^^ b)) = a := by decide
  have l : ∀ a b : Bool, ((a ^^ b) ^^ a) = b := by decide
  simp only [exchangeDefect,r,l]

def advanceGate (v : Triple A × Bool) : Triple A × Bool := (handoff v.1,v.2)
def repairedGate (v : Triple A × Bool) := advanceGate (exchangeDefect v)
def reverseGate (v : Triple A × Bool) := exchangeDefect (advanceGate v)

theorem advanceGate_twice (v : Triple A × Bool) : advanceGate (advanceGate v) = v := by
  simp [advanceGate,handoff_twice]

theorem repaired_inverse (v : Triple A × Bool) :
    reverseGate (repairedGate v) = v ∧ repairedGate (reverseGate v) = v := by
  simp only [reverseGate,repairedGate,advanceGate_twice,defect_involution,and_self]

/-- The middle slot is now the vacancy, the third sign is its next
donor, and the arriving parity is their new mismatch. The outgoing
parity is the old mismatch. All payloads follow the original handoff. -/
theorem repaired_state (x : Triple A) (e : Bool) :
    repairedGate (x,e) =
      (((x.2.1.1 ^^ e,x.2.1.2),(x.2.2.1 ^^ e,x.1.2),x.2.2),x.1.1 ^^ x.2.1.1) := by
  have rule : ∀ b c e : Bool, retune (b ^^ e) b c = (c ^^ e) := by decide
  simp only [repairedGate,advanceGate,exchangeDefect,handoff,rule]

theorem parity_transfer (x : Triple A) (e : Bool) :
    let out := repairedGate (x,e)
    (out.1.2.1.1 ^^ out.1.2.2.1) = e ∧ out.2 = (x.1.1 ^^ x.2.1.1) := by
  have h : ∀ b c : Bool, ((b ^^ c) ^^ b) = c := by decide
  simp only [repaired_state,h,and_self]

/-- Fresh input conserves occupied order even on initially mistuned
frames. Spent input changes it by two, so a generic repair call cannot
be silently discarded from the current calculation. -/
theorem repair_occupancy (a b e : Bool) (payload : A) (z : Cell A) :
    let x := readyFrame a b payload z
    let delta := occupied (repairedGate (x,e)).1 - occupied x
    (delta = 0 ↔ e = false) ∧ (e = true → delta = 2 ∨ delta = -2) := by
  cases e <;> cases b <;>
    simp [repaired_state,readyFrame,occupied,signedSlot] <;> omega

def mismatch (x : Triple A) := x.1.1 ^^ x.2.1.1
def gain (x : Triple A) (e : Bool) : Int :=
  ((repairedGate (x,e)).2.toNat : Int) - (e.toNat : Int)

def net (x : Nat → Triple A) (e : Nat → Bool) : Nat → Int
  | 0 => 0
  | n+1 => net x e n + gain (x n) (e n)

/-- If the next input sees exactly the vacancy and donor just left by
the previous repair, the net exported mismatch telescopes. Other calls
that disturb this relation have to be included in any sustained rate. -/
theorem transported_defect (x : Nat → Triple A) (e : Nat → Bool) (n : Nat)
    (link : ∀ t, t < n →
      let out := repairedGate (x t,e t)
      mismatch (x (t+1)) = (out.1.2.1.1 ^^ out.1.2.2.1)) :
    net x e n = ((mismatch (x 0)).toNat : Int) - ((mismatch (x n)).toNat : Int) := by
  induction n with
  | zero => simp [net]
  | succ n ih =>
    have step := (link n (by omega)).trans (parity_transfer (x n) (e n)).1
    rw [net,ih (fun t h => link t (by omega)),gain,step,(parity_transfer (x n) (e n)).2]
    unfold mismatch
    omega

/-- No sequence of isolated handoffs exports more than one net
mismatch. A cycle returning the mismatch exports zero. -/
theorem turnover_limit (x : Nat → Triple A) (e : Nat → Bool) (n : Nat)
    (link : ∀ t, t < n →
      let out := repairedGate (x t,e t)
      mismatch (x (t+1)) = (out.1.2.1.1 ^^ out.1.2.2.1)) :
    -1 ≤ net x e n ∧ net x e n ≤ 1 ∧
      (mismatch (x n) = mismatch (x 0) → net x e n = 0) := by
  rw [transported_defect x e n link]
  cases mismatch (x n) <;> cases mismatch (x 0) <;> decide

end VisibleTally
