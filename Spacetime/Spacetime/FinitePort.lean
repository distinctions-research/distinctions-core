module

public import Std

@[expose] public section

/-!
# The cost of an independently selectable idle

A fixed linear network supplied with independent two-way choices at n slots
has an accessible final record r(x,u) = c(x) XOR L(u), with L additive.
Here x is the input and u the mask of active slots. The proof uses only
the resulting shift-invariance of collisions. There is no restriction on
the decoder or the encoding of x. No use of intermediate outputs is required.

No assertion is made that ReturnHome supplies a selectable idle. The point
is to test exactly that proposed extension, with no input-dependent router.
-/

namespace ReturnHome.FinitePort

abbrev Bits (n : Nat) := Fin n → Bool
variable {n m : Nat} {X R : Type}

def blank : Bits n := fun _ => false
def add (u v : Bits n) : Bits n := fun i => u i ^^ v i
def one (i : Fin n) : Bits n := fun j => decide (j = i)
def tail (u : Bits (n+1)) : Bits n := fun i => u i.succ

@[simp] theorem add_self (u : Bits n) : add u u = blank := by
  funext i
  exact Bool.xor_self _

@[simp] theorem blank_add (u : Bits n) : add blank u = u := by
  funext i
  exact Bool.false_xor _

theorem cancel (u v : Bits n) : add (add u v) v = u := by
  funext i
  simp [add]

/-- Each selected slot performs p, every other slot is idle. -/
def run (p : X → X) : {k : Nat} → Bits k → X → X
  | 0, _, x => x
  | k+1, u, x =>
      let z := run p (k := k) (tail u) x
      if u 0 then p z else z

@[simp] theorem run_blank (p : X → X) (x : X) :
    run p (blank : Bits n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (if false then p (run p (blank : Bits n) x) else run p (blank : Bits n) x) = x
    simp [ih]

theorem activate (p : X → X) (x : X) (u : Bits n) (i : Fin n) (h : u i = false) :
    run p (add u (one i)) x = p (run p u x) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have t : tail (add u (one 0)) = tail u := by
        funext j
        have nz : j.succ ≠ 0 := Fin.succ_ne_zero _
        simp [nz, tail, add, one]
      simp only [run, t]
      simp [add, one, h]
    | succ i =>
      have t : tail (add u (one i.succ)) = add (tail u) (one i) := by
        funext j
        simp [tail, add, one]
      have z : add u (one i.succ) 0 = u 0 := by
        have nz : (0 : Fin (n+1)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero _)
        simp [add, one, nz]
      simp only [run, t, z, ih (tail u) i h]
      cases u 0 <;> rfl

theorem deactivate (p : X → X) (x : X) (u : Bits n) (i : Fin n) (h : u i = true) :
    run p u x = p (run p (add u (one i)) x) := by
  have t : add u (one i) i = false := by simp [add, one, h]
  simpa only [cancel] using activate p x (add u (one i)) i t

/-- Collisions persist after toggling any common subset of slots. -/
def Shiftable (r : X → Bits n → R) : Prop :=
  ∀ x y u v w, r x u = r y v → r x (add u w) = r y (add v w)

/-- An arbitrary seed encoding plus any linear transfer has this property. -/
theorem affine_shiftable (seed : X → Bits m) (L : Bits n → Bits m)
    (lin : ∀ u v, L (add u v) = add (L u) (L v)) :
    Shiftable (fun x u => add (seed x) (L u)) := by
  intro x y u v w eq
  funext i
  have e := congrFun eq i
  simp only [lin, add, ← Bool.xor_assoc] at *
  rw [e]

/-- One witness x with p²x ≠ x must retain its whole slot history.
In fact none of its records can collide with any other input-history pair. -/
theorem separate (p : X → X) (r : X → Bits n → R) (decode : R → X)
    (shift : Shiftable r) (correct : ∀ x u, decode (r x u) = run p u x)
    {x y : X} (h : p (p x) ≠ x) {u v : Bits n} (eq : r x u = r y v) :
    x = y ∧ u = v := by
  let d := add v u
  have e : r x blank = r y d := by
    simpa only [add_self] using shift x y u v u eq
  have zero : x = run p d y := by
    simpa only [correct, run_blank] using congrArg decode e
  have empty : d = blank := by
    funext i
    cases hi : d i with
    | false => rfl
    | true =>
      have a := congrArg decode (shift x y blank d (one i) e)
      simp only [correct, activate p x blank i rfl, run_blank] at a
      have b := deactivate p y d i hi
      exact False.elim (h (by rw [a, ← b, ← zero]))
  constructor
  · simpa only [empty, run_blank] using zero
  · have b : add (add v u) u = add blank u := congrArg (fun z => add z u) empty
    simpa only [cancel, blank_add] using b.symm

theorem history_injective (p : X → X) (r : X → Bits n → R) (decode : R → X)
    (shift : Shiftable r) (correct : ∀ x u, decode (r x u) = run p u x)
    (x : X) (h : p (p x) ≠ x) : Function.Injective (r x) :=
  fun _ _ eq => (separate p r decode shift correct h eq).2

/-! The elementary counting step, using only Std. -/

private def push (b : Bool) (u : Bits n) : Bits (n+1) := Fin.cases b u

private theorem push_inj (b : Bool) : Function.Injective (push (n := n) b) := by
  intro u v eq
  funext i
  simpa only [push, Fin.cases_succ] using congrFun eq i.succ

private theorem push_tail (u : Bits (n+1)) : push (u 0) (tail u) = u := by
  funext i
  cases i using Fin.cases <;> rfl

private def allBits : (n : Nat) → List (Bits n)
  | 0 => [blank]
  | n+1 => (allBits n).map (push false) ++ (allBits n).map (push true)

private theorem countBits (n : Nat) : (allBits n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allBits, ih, Nat.pow_succ, Nat.mul_two]

private theorem covers (u : Bits n) : u ∈ allBits n := by
  induction n with
  | zero =>
    have e : u = blank := funext fun i => Fin.elim0 i
    simp [allBits, e]
  | succ n ih =>
    have e := push_tail u
    have t := ih (tail u)
    apply List.mem_append.mpr
    cases h : u 0 with
    | false => rw [h] at e; exact .inl (List.mem_map.mpr ⟨_, t, e⟩)
    | true => rw [h] at e; exact .inr (List.mem_map.mpr ⟨_, t, e⟩)

private theorem nodup_image {f : X → R} (hf : Function.Injective f) {l : List X}
    (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro e
    obtain ⟨b, t, eq⟩ := List.mem_map.mp e
    exact h.1 (hf eq ▸ t)

private theorem uniqueBits (n : Nat) : (allBits n).Nodup := by
  induction n with
  | zero => simp [allBits]
  | succ n ih =>
    apply List.nodup_append.mpr
    refine ⟨nodup_image (push_inj _) ih, nodup_image (push_inj _) ih, ?_⟩
    intro a ha b hb eq
    obtain ⟨u, _, hu⟩ := List.mem_map.mp ha
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hb
    have contra : false = true := congrFun (hu.trans (eq.trans hv.symm)) 0
    contradiction

private theorem count_subset {l t : List X} (uniq : l.Nodup) (sub : l ⊆ t) :
    l.length ≤ t.length := by
  induction l generalizing t with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [List.nodup_cons] at uniq
    obtain ⟨s, w, eq⟩ := List.append_of_mem (sub (List.mem_cons_self ..))
    subst t
    have smaller : l ⊆ s ++ w := by
      intro b hb
      have h := sub (List.mem_cons_of_mem a hb)
      rw [List.mem_append, List.mem_cons] at h
      apply List.mem_append.mpr
      rcases h with left | same | right
      · exact .inl left
      · exact False.elim (uniq.1 (same ▸ hb))
      · exact .inr right
    have bound := ih uniq.2 smaller
    simp only [List.length_append, List.length_cons] at *
    omega

theorem width {f : Bits n → Bits m} (h : Function.Injective f) : n ≤ m := by
  have b := count_subset (t := allBits m) (nodup_image h (uniqueBits n)) (fun _ _ => covers _)
  rw [List.length_map, countBits, countBits] at b
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b

/-- An n-slot selectable idle requires at least n accessible terminal bits,
even if the decoder can depend arbitrarily on all the retained information. -/
theorem width_lower (p : X → X) (r : X → Bits n → Bits m) (decode : Bits m → X)
    (shift : Shiftable r) (correct : ∀ x u, decode (r x u) = run p u x)
    (x : X) (h : p (p x) ≠ x) : n ≤ m :=
  width (history_injective p r decode shift correct x h)

/-- The two-bit ReturnHome operation D₁₀(y) = 10 XOR swap(y). -/
def D10 (x : Bool × Bool) : Bool × Bool := (!x.2, x.1)

theorem no_two_cycle (x : Bool × Bool) : D10 (D10 x) ≠ x := by
  intro eq
  have e : (!x.1) = x.1 := congrArg Prod.fst eq
  cases h : x.1 <;> simp [h] at e

/-- With unknown input and selectable D₁₀ versus idle, all n+2 bits are needed. -/
theorem D10_width (r : (Bool × Bool) → Bits n → Bits m) (decode : Bits m → Bool × Bool)
    (shift : Shiftable r) (correct : ∀ x u, decode (r x u) = run D10 u x) :
    n + 2 ≤ m := by
  let f : Bits (n+2) → Bits m := fun w => r (w 0, tail w 0) (tail (tail w))
  apply width (f := f)
  intro u v eq
  have sep := separate D10 r decode shift correct (no_two_cycle (u 0, tail u 0))
    (y := (v 0, tail v 0)) (u := tail (tail u)) (v := tail (tail v)) eq
  have a : u 0 = v 0 := congrArg Prod.fst sep.1
  have b : tail u 0 = tail v 0 := congrArg Prod.snd sep.1
  have t : tail u = tail v := by
    calc
      tail u = push (tail u 0) (tail (tail u)) := (push_tail _).symm
      _ = push (tail v 0) (tail (tail v)) := by rw [b, sep.2]
      _ = tail v := push_tail _
  calc
    u = push (u 0) (tail u) := (push_tail _).symm
    _ = push (v 0) (tail v) := by rw [a, t]
    _ = v := push_tail _

#print axioms affine_shiftable
#print axioms separate
#print axioms width_lower
#print axioms D10_width

end ReturnHome.FinitePort
