module

public import Distinctions.Networks

@[expose] public section

/-!
# A full two-tick memory model, with arbitrary integer capacities

This file develops the direct operational statement in
*What should three readers remember?*. Public and private storage are words
of the stated bit lengths. A deterministic operation is expressed by its
graph on reachable inputs: equal arguments must give equal responses.
Since the input spaces are finite and nonempty, unused argument values
can be filled arbitrarily. No linearity is required in the converse.
-/

namespace Distinctions.Networks
abbrev W (n : Nat) := Fin (2^n)

def cat {m n : Nat} (x : W m) (y : W n) : W (m+n) :=
  ⟨x.val + 2^m*y.val, by
    have ht := Nat.mul_le_mul_left (2^m) y.isLt
    rw [Nat.mul_succ] at ht
    rw [Nat.pow_add]
    omega⟩

def low {m n : Nat} (z : W (m+n)) : W m :=
  ⟨z.val % (2^m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

def high {m n : Nat} (z : W (m+n)) : W n :=
  ⟨z.val / 2^m, by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [Nat.mul_comm, ← Nat.pow_add]
    exact z.isLt⟩

theorem recat {m n} (z : W (m+n)) : cat (low z) (high z) = z :=
  Fin.ext (Nat.mod_add_div _ _)

theorem cat_inj {m n} {x x' : W m} {y y' : W n} (e : cat x y = cat x' y') :
    x = x' ∧ y = y' := by
  have he := congrArg Fin.val e
  change x.val + 2^m * y.val = x'.val + 2^m * y'.val at he
  have pos : 0 < 2^m := Nat.pow_pos (by decide)
  have hm := congrArg (fun i => i % 2^m) he
  have hd := congrArg (fun i => i / 2^m) he
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt x'.isLt] at hm
  simp only [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt x.isLt,
    Nat.div_eq_of_lt x'.isLt, Nat.zero_add] at hd
  exact ⟨Fin.ext hm, Fin.ext hd⟩

theorem fin_size {m n : Nat} (f : Fin m → Fin n) (inj : Function.Injective f) : m ≤ n := by
  induction m generalizing n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    cases n with
    | zero => exact Fin.elim0 (f ⟨m, by omega⟩)
    | succ n =>
      let k := f ⟨m, by omega⟩
      let g (i : Fin m) := f i.castSucc
      have neq : ∀ i, (g i).val ≠ k.val := by
        intro i e
        have eq : i.castSucc = (⟨m, by omega⟩ : Fin (m+1)) := inj (Fin.ext e)
        have ht := congrArg Fin.val eq
        change i.val = m at ht
        omega
      let d (x : Nat) := if x < k.val then x else x-1
      let a (i : Fin m) : Fin n := ⟨d (g i).val, by
        have := neq i
        unfold d
        split <;> omega⟩
      apply Nat.succ_le_succ
      apply ih a
      intro i j e
      have eq := congrArg Fin.val e
      change d (g i).val = d (g j).val at eq
      have ni := neq i
      have nj := neq j
      have ye : g i = g j := by
        apply Fin.ext
        unfold d at eq
        split at eq <;> split at eq <;> omega
      have y : i.castSucc = j.castSucc := inj ye
      have iy := congrArg Fin.val y
      exact Fin.ext iy

structure Inputs (c : Caps) where
  a0 : W c.a0
  a1 : W c.a1
  a2 : W c.a2
  b0 : W c.b0
  b1 : W c.b1
  b2 : W c.b2

def Inputs.wire {c : Caps} (x : Inputs c) : W c.jobs :=
  cat (cat (cat (cat (cat x.a0 x.a1) x.a2) x.b0) x.b1) x.b2

def readWire (c : Caps) (w : W c.jobs) : Inputs c :=
  let w₁ := low (m := c.a0 + c.a1 + c.a2 + c.b0 + c.b1) (n := c.b2) w
  let w₂ := low w₁
  let w₃ := low w₂
  let w₄ := low w₃
  ⟨low w₄, high w₄, high w₃, high w₂, high w₁,
    high (m := c.a0 + c.a1 + c.a2 + c.b0 + c.b1) (n := c.b2) w⟩

theorem wire_read (c : Caps) (w : W c.jobs) : (readWire c w).wire = w := by
  simp only [readWire, Inputs.wire, recat]
  exact recat (m := c.a0 + c.a1 + c.a2 + c.b0 + c.b1) (n := c.b2) w

theorem bit_bound {c : Caps} {n : Nat} (f : Inputs c → W n)
    (inj : Function.Injective f) : c.jobs ≤ n := by
  have h : 2^c.jobs ≤ 2^n := by
    apply fin_size (fun i : W c.jobs => f (readWire c i))
    intro i j eq
    have hh := congrArg Inputs.wire (inj eq)
    simpa only [wire_read] using hh
  apply Classical.byContradiction
  intro contra
  have lt := Nat.pow_lt_pow_right (a := 2) (by decide) (show n < c.jobs by omega)
  omega


/-- Public transcript, retained bits, local state and local recovery constraints. -/
structure Code (c : Caps) (n : Nat) where
  send : Inputs c → W n
  s0 : Inputs c → W c.s0
  s1 : Inputs c → W c.s1
  s2 : Inputs c → W c.s2
  keep0 : ∀ x y, send x = send y → x.a1 = y.a1 → x.b2 = y.b2 → s0 x = s0 y
  get0 : ∀ x y, send x = send y → s0 x = s0 y → x.a2 = y.a2 ∧ x.b1 = y.b1
  keep1 : ∀ x y, send x = send y → x.a2 = y.a2 → x.b0 = y.b0 → s1 x = s1 y
  get1 : ∀ x y, send x = send y → s1 x = s1 y → x.a0 = y.a0 ∧ x.b2 = y.b2
  keep2 : ∀ x y, send x = send y → x.a0 = y.a0 → x.b1 = y.b1 → s2 x = s2 y
  get2 : ∀ x y, send x = send y → s2 x = s2 y → x.a1 = y.a1 ∧ x.b0 = y.b0

theorem inputs_ext {c : Caps} {x y : Inputs c}
    (a0 : x.a0 = y.a0) (a1 : x.a1 = y.a1) (a2 : x.a2 = y.a2)
    (b0 : x.b0 = y.b0) (b1 : x.b1 = y.b1) (b2 : x.b2 = y.b2) : x = y := by
  cases x; cases y; simp_all

/-- Converse for arbitrary deterministic operation, including nonlinear compression.
The added words are a certificate uniquely identifying the entire input. -/
theorem Code.cuts {c : Caps} {n : Nat} (P : Code c n) : Cuts c (c.jobs-n) := by
  unfold Cuts
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have bound := bit_bound (c := c) (fun x => (cat (cat (P.send x) (P.s0 x)) (P.s1 x))) (by
      intro x y he
      obtain ⟨he,s1⟩ := cat_inj he
      obtain ⟨he,s0⟩ := cat_inj he
      obtain ⟨a2,b1⟩ := P.get0 x y he s0
      obtain ⟨a0,b2⟩ := P.get1 x y he s1
      have s2 := P.keep2 x y he a0 b1
      obtain ⟨a1,b0⟩ := P.get2 x y he s2
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    omega
  · have bound := bit_bound (c := c) (fun x => (cat (cat (P.send x) (P.s0 x)) (P.s2 x))) (by
      intro x y he
      obtain ⟨he,s2⟩ := cat_inj he
      obtain ⟨he,s0⟩ := cat_inj he
      obtain ⟨a2,b1⟩ := P.get0 x y he s0
      obtain ⟨a1,b0⟩ := P.get2 x y he s2
      have s1 := P.keep1 x y he a2 b0
      obtain ⟨a0,b2⟩ := P.get1 x y he s1
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    omega
  · have bound := bit_bound (c := c) (fun x => (cat (cat (P.send x) (P.s1 x)) (P.s2 x))) (by
      intro x y he
      obtain ⟨he,s2⟩ := cat_inj he
      obtain ⟨he,s1⟩ := cat_inj he
      obtain ⟨a0,b2⟩ := P.get1 x y he s1
      obtain ⟨a1,b0⟩ := P.get2 x y he s2
      have s0 := P.keep0 x y he a1 b2
      obtain ⟨a2,b1⟩ := P.get0 x y he s0
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    omega
  · have bound := bit_bound (c := c) (fun x => (cat (cat (P.send x) (P.s0 x)) (x.a0))) (by
      intro x y he
      obtain ⟨he,a0⟩ := cat_inj he
      obtain ⟨he,s0⟩ := cat_inj he
      obtain ⟨a2,b1⟩ := P.get0 x y he s0
      have s2 := P.keep2 x y he a0 b1
      obtain ⟨a1,b0⟩ := P.get2 x y he s2
      have s1 := P.keep1 x y he a2 b0
      obtain ⟨_,b2⟩ := P.get1 x y he s1
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    omega
  · have bound := bit_bound (c := c) (fun x => (cat (cat (P.send x) (P.s1 x)) (x.a1))) (by
      intro x y he
      obtain ⟨he,a1⟩ := cat_inj he
      obtain ⟨he,s1⟩ := cat_inj he
      obtain ⟨a0,b2⟩ := P.get1 x y he s1
      have s0 := P.keep0 x y he a1 b2
      obtain ⟨a2,b1⟩ := P.get0 x y he s0
      have s2 := P.keep2 x y he a0 b1
      obtain ⟨_,b0⟩ := P.get2 x y he s2
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    omega
  · have bound := bit_bound (c := c) (fun x => (cat (cat (P.send x) (P.s2 x)) (x.a2))) (by
      intro x y he
      obtain ⟨he,a2⟩ := cat_inj he
      obtain ⟨he,s2⟩ := cat_inj he
      obtain ⟨a1,b0⟩ := P.get2 x y he s2
      have s1 := P.keep1 x y he a2 b0
      obtain ⟨a0,b2⟩ := P.get1 x y he s1
      have s0 := P.keep0 x y he a1 b2
      obtain ⟨_,b1⟩ := P.get0 x y he s0
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    omega
  · have bound := bit_bound (c := c) (fun x => (cat (cat (P.send x) (P.s0 x)) (x.b0))) (by
      intro x y he
      obtain ⟨he,b0⟩ := cat_inj he
      obtain ⟨he,s0⟩ := cat_inj he
      obtain ⟨a2,b1⟩ := P.get0 x y he s0
      have s1 := P.keep1 x y he a2 b0
      obtain ⟨a0,b2⟩ := P.get1 x y he s1
      have s2 := P.keep2 x y he a0 b1
      obtain ⟨a1,_⟩ := P.get2 x y he s2
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    omega
  · have bound := bit_bound (c := c) (fun x => (cat (cat (P.send x) (P.s1 x)) (x.b1))) (by
      intro x y he
      obtain ⟨he,b1⟩ := cat_inj he
      obtain ⟨he,s1⟩ := cat_inj he
      obtain ⟨a0,b2⟩ := P.get1 x y he s1
      have s2 := P.keep2 x y he a0 b1
      obtain ⟨a1,b0⟩ := P.get2 x y he s2
      have s0 := P.keep0 x y he a1 b2
      obtain ⟨a2,_⟩ := P.get0 x y he s0
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    omega
  · have bound := bit_bound (c := c) (fun x => (cat (cat (P.send x) (P.s2 x)) (x.b2))) (by
      intro x y he
      obtain ⟨he,b2⟩ := cat_inj he
      obtain ⟨he,s2⟩ := cat_inj he
      obtain ⟨a1,b0⟩ := P.get2 x y he s2
      have s0 := P.keep0 x y he a1 b2
      obtain ⟨a2,b1⟩ := P.get0 x y he s0
      have s1 := P.keep1 x y he a2 b0
      obtain ⟨a0,_⟩ := P.get1 x y he s1
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    omega
  · have bound := bit_bound (c := c) (fun x => (cat (cat (cat (P.send x) (x.a0)) (x.a1)) (x.b2))) (by
      intro x y he
      obtain ⟨he,b2⟩ := cat_inj he
      obtain ⟨he,a1⟩ := cat_inj he
      obtain ⟨he,a0⟩ := cat_inj he
      have s0 := P.keep0 x y he a1 b2
      obtain ⟨a2,b1⟩ := P.get0 x y he s0
      have s2 := P.keep2 x y he a0 b1
      obtain ⟨_,b0⟩ := P.get2 x y he s2
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    omega
  · have bound := bit_bound (c := c) (fun x => (cat (cat (cat (P.send x) (x.a0)) (x.b1)) (x.a2))) (by
      intro x y he
      obtain ⟨he,a2⟩ := cat_inj he
      obtain ⟨he,b1⟩ := cat_inj he
      obtain ⟨he,a0⟩ := cat_inj he
      have s2 := P.keep2 x y he a0 b1
      obtain ⟨a1,b0⟩ := P.get2 x y he s2
      have s1 := P.keep1 x y he a2 b0
      obtain ⟨_,b2⟩ := P.get1 x y he s1
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    omega
  · have bound := bit_bound (c := c) (fun x => (cat (cat (cat (P.send x) (x.b0)) (x.a1)) (x.a2))) (by
      intro x y he
      obtain ⟨he,a2⟩ := cat_inj he
      obtain ⟨he,a1⟩ := cat_inj he
      obtain ⟨he,b0⟩ := cat_inj he
      have s1 := P.keep1 x y he a2 b0
      obtain ⟨a0,b2⟩ := P.get1 x y he s1
      have s0 := P.keep0 x y he a1 b2
      obtain ⟨_,b1⟩ := P.get0 x y he s0
      have s2 := P.keep2 x y he a0 b1
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    omega
  · have bound := bit_bound (c := c) (fun x => (cat (cat (cat (P.send x) (x.a0)) (x.b1)) (x.b2))) (by
      intro x y he
      obtain ⟨he,b2⟩ := cat_inj he
      obtain ⟨he,b1⟩ := cat_inj he
      obtain ⟨he,a0⟩ := cat_inj he
      have s2 := P.keep2 x y he a0 b1
      obtain ⟨a1,b0⟩ := P.get2 x y he s2
      have s0 := P.keep0 x y he a1 b2
      obtain ⟨a2,_⟩ := P.get0 x y he s0
      have s1 := P.keep1 x y he a2 b0
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    omega
  · have bound := bit_bound (c := c) (fun x => (cat (cat (cat (P.send x) (x.b0)) (x.a1)) (x.b2))) (by
      intro x y he
      obtain ⟨he,b2⟩ := cat_inj he
      obtain ⟨he,a1⟩ := cat_inj he
      obtain ⟨he,b0⟩ := cat_inj he
      have s0 := P.keep0 x y he a1 b2
      obtain ⟨a2,b1⟩ := P.get0 x y he s0
      have s1 := P.keep1 x y he a2 b0
      obtain ⟨a0,_⟩ := P.get1 x y he s1
      have s2 := P.keep2 x y he a0 b1
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    omega
  · have bound := bit_bound (c := c) (fun x => (cat (cat (cat (P.send x) (x.b0)) (x.b1)) (x.a2))) (by
      intro x y he
      obtain ⟨he,a2⟩ := cat_inj he
      obtain ⟨he,b1⟩ := cat_inj he
      obtain ⟨he,b0⟩ := cat_inj he
      have s1 := P.keep1 x y he a2 b0
      obtain ⟨a0,b2⟩ := P.get1 x y he s1
      have s2 := P.keep2 x y he a0 b1
      obtain ⟨a1,_⟩ := P.get2 x y he s2
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    omega

def Caps.plus (c d : Caps) : Caps :=
  ⟨c.a0 + d.a0,c.a1 + d.a1,c.a2 + d.a2,c.b0 + d.b0,c.b1 + d.b1,c.b2 + d.b2,c.s0 + d.s0,c.s1 + d.s1,c.s2 + d.s2⟩

def leftPart {c d : Caps} (x : Inputs (c.plus d)) : Inputs c :=
  ⟨low (m := c.a0) (n := d.a0) x.a0,low (m := c.a1) (n := d.a1) x.a1,low (m := c.a2) (n := d.a2) x.a2,low (m := c.b0) (n := d.b0) x.b0,low (m := c.b1) (n := d.b1) x.b1,low (m := c.b2) (n := d.b2) x.b2⟩

def rightPart {c d : Caps} (x : Inputs (c.plus d)) : Inputs d :=
  ⟨high (m := c.a0) (n := d.a0) x.a0,high (m := c.a1) (n := d.a1) x.a1,high (m := c.a2) (n := d.a2) x.a2,high (m := c.b0) (n := d.b0) x.b0,high (m := c.b1) (n := d.b1) x.b1,high (m := c.b2) (n := d.b2) x.b2⟩

private theorem part_eq {m n : Nat} {x y : W (m+n)} (l : low x = low y)
    (r : high x = high y) : x = y := by
  calc
    x = cat (low x) (high x) := (recat x).symm
    _ = cat (low y) (high y) := by rw [l, r]
    _ = y := recat y

/-- Independent codes concatenate on disjoint private words. -/
def Code.tensor {c d : Caps} {n m : Nat} (P : Code c n) (Q : Code d m) :
    Code (c.plus d) (n+m) where
  send x := cat (P.send (leftPart x)) (Q.send (rightPart x))
  s0 x := cat (P.s0 (leftPart x)) (Q.s0 (rightPart x))
  s1 x := cat (P.s1 (leftPart x)) (Q.s1 (rightPart x))
  s2 x := cat (P.s2 (leftPart x)) (Q.s2 (rightPart x))
  keep0 x y e f g := by
    obtain ⟨le,re⟩ := cat_inj e
    have l := P.keep0 _ _ le (congrArg low f) (congrArg low g)
    have r := Q.keep0 _ _ re (congrArg high f) (congrArg high g)
    exact congr (congrArg cat l) r
  get0 x y e f := by
    obtain ⟨le,re⟩ := cat_inj e
    obtain ⟨lf,rf⟩ := cat_inj f
    obtain ⟨l₁,l₂⟩ := P.get0 _ _ le lf
    obtain ⟨r₁,r₂⟩ := Q.get0 _ _ re rf
    exact ⟨part_eq (m := c.a2) (n := d.a2) l₁ r₁,part_eq (m := c.b1) (n := d.b1) l₂ r₂⟩
  keep1 x y e f g := by
    obtain ⟨le,re⟩ := cat_inj e
    have l := P.keep1 _ _ le (congrArg low f) (congrArg low g)
    have r := Q.keep1 _ _ re (congrArg high f) (congrArg high g)
    exact congr (congrArg cat l) r
  get1 x y e f := by
    obtain ⟨le,re⟩ := cat_inj e
    obtain ⟨lf,rf⟩ := cat_inj f
    obtain ⟨l₁,l₂⟩ := P.get1 _ _ le lf
    obtain ⟨r₁,r₂⟩ := Q.get1 _ _ re rf
    exact ⟨part_eq (m := c.a0) (n := d.a0) l₁ r₁,part_eq (m := c.b2) (n := d.b2) l₂ r₂⟩
  keep2 x y e f g := by
    obtain ⟨le,re⟩ := cat_inj e
    have l := P.keep2 _ _ le (congrArg low f) (congrArg low g)
    have r := Q.keep2 _ _ re (congrArg high f) (congrArg high g)
    exact congr (congrArg cat l) r
  get2 x y e f := by
    obtain ⟨le,re⟩ := cat_inj e
    obtain ⟨lf,rf⟩ := cat_inj f
    obtain ⟨l₁,l₂⟩ := P.get2 _ _ le lf
    obtain ⟨r₁,r₂⟩ := Q.get2 _ _ re rf
    exact ⟨part_eq (m := c.a1) (n := d.a1) l₁ r₁,part_eq (m := c.b0) (n := d.b0) l₂ r₂⟩

def blank (m : Nat) : W m := ⟨0, Nat.pow_pos (by decide)⟩

theorem null {x y : W 0} : x = y := by
  apply Fin.ext
  have h : x.val < 1 := x.isLt
  have g : y.val < 1 := y.isLt
  omega

def mix {k : Nat} (x y : W k) : W k := ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩

theorem mix_self_left {k : Nat} (x y : W k) : mix x (mix x y) = y := by
  apply Fin.ext
  simp only [mix, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem mix_swap {k : Nat} (x y : W k) : mix x y = mix y x := Fin.ext (Nat.xor_comm _ _)

theorem recoverRight {k : Nat} {x y u v : W k} (e : mix x y = mix u v) (f : x = u) : y = v := by
  rw [← f] at e
  have t := congrArg (mix x) e
  simpa only [mix_self_left] using t

theorem recoverLeft {k : Nat} {x y u v : W k} (e : mix x y = mix u v) (f : y = v) : x = u := by
  rw [mix_swap x, mix_swap u] at e
  exact recoverRight e f

theorem mix_assoc {n : Nat} (x y z : W n) : mix (mix x y) z = mix x (mix y z) :=
  Fin.ext (Nat.xor_assoc _ _ _)

theorem transposeMix {n : Nat} {a b d a₁ b₁ d₁ : W n}
    (e : mix a d = mix a₁ d₁) (f : mix b d = mix b₁ d₁) : mix a b = mix a₁ b₁ := by
  have t := congr (congrArg mix e) f
  rw [mix_swap b d, mix_swap b₁ d₁, mix_assoc, mix_assoc, mix_self_left, mix_self_left] at t
  exact t

theorem cycleMix {n : Nat} (a b d : W n) : mix (mix a b) d = mix (mix b d) a := by
  rw [mix_assoc, mix_swap a]

theorem wire_injective {c} : Function.Injective (@Inputs.wire c) := by
  intro x y e
  obtain ⟨e,b2⟩ := cat_inj e
  obtain ⟨e,b1⟩ := cat_inj e
  obtain ⟨e,b0⟩ := cat_inj e
  obtain ⟨e,a2⟩ := cat_inj e
  obtain ⟨e,a1⟩ := cat_inj e
  exact inputs_ext e a1 a2 b0 b1 b2

/-- Publish each input unchanged. -/
def directCode (c : Caps) : Code c c.jobs where
  send := Inputs.wire
  s0 _ := blank _
  keep0 _ _ _ _ _ := rfl
  get0 _ _ e _ := by rw [wire_injective e]; exact ⟨rfl,rfl⟩
  s1 _ := blank _
  keep1 _ _ _ _ _ := rfl
  get1 _ _ e _ := by rw [wire_injective e]; exact ⟨rfl,rfl⟩
  s2 _ := blank _
  keep2 _ _ _ _ _ := rfl
  get2 _ _ e _ := by rw [wire_injective e]; exact ⟨rfl,rfl⟩

def pair0 (k : Nat) : Code ⟨k,0,0,k,0,0,0,k,k⟩ k where
  send x := mix x.a0 x.b0
  s0 _ := blank _
  keep0 _ _ _ _ _ := rfl
  get0 _ _ _ _ := ⟨null,null⟩
  s1 x := x.b0
  keep1 _ _ _ _ f := f
  get1 _ _ e f := ⟨recoverLeft e f,null⟩
  s2 x := x.a0
  keep2 _ _ _ e _ := e
  get2 _ _ e f := ⟨null,recoverRight e f⟩

def pair1 (k : Nat) : Code ⟨0,k,0,0,k,0,k,0,k⟩ k where
  send x := mix x.a1 x.b1
  s0 x := x.a1
  keep0 _ _ _ e _ := e
  get0 _ _ e f := ⟨null,recoverRight e f⟩
  s1 _ := blank _
  keep1 _ _ _ _ _ := rfl
  get1 _ _ _ _ := ⟨null,null⟩
  s2 x := x.b1
  keep2 _ _ _ _ f := f
  get2 _ _ e f := ⟨recoverLeft e f,null⟩

def pair2 (k : Nat) : Code ⟨0,0,k,0,0,k,k,k,0⟩ k where
  send x := mix x.a2 x.b2
  s0 x := x.b2
  keep0 _ _ _ _ f := f
  get0 _ _ e f := ⟨recoverLeft e f,null⟩
  s1 x := x.a2
  keep1 _ _ _ e _ := e
  get1 _ _ e f := ⟨null,recoverRight e f⟩
  s2 _ := blank _
  keep2 _ _ _ _ _ := rfl
  get2 _ _ _ _ := ⟨null,null⟩

def triangleA (k : Nat) : Code ⟨k,k,k,0,0,0,k,k,k⟩ (k+k) where
  send x := cat (mix x.a0 x.a1) (mix x.a1 x.a2)
  s0 x := x.a1
  keep0 _ _ _ e _ := e
  get0 _ _ e f := by
    obtain ⟨l,r⟩ := cat_inj e
    exact ⟨recoverRight r f,null⟩
  s1 x := x.a2
  keep1 _ _ _ e _ := e
  get1 _ _ e f := by
    obtain ⟨l,r⟩ := cat_inj e
    exact ⟨recoverLeft l (recoverLeft r f),null⟩
  s2 x := x.a0
  keep2 _ _ _ e _ := e
  get2 _ _ e f := by
    obtain ⟨l,r⟩ := cat_inj e
    exact ⟨recoverRight l f,null⟩

def triangleB (k : Nat) : Code ⟨0,0,0,k,k,k,k,k,k⟩ (k+k) where
  send x := cat (mix x.b0 x.b1) (mix x.b1 x.b2)
  s0 x := x.b2
  keep0 _ _ _ _ e := e
  get0 _ _ e f := by
    obtain ⟨l,r⟩ := cat_inj e
    exact ⟨null,recoverLeft r f⟩
  s1 x := x.b0
  keep1 _ _ _ _ e := e
  get1 _ _ e f := by
    obtain ⟨l,r⟩ := cat_inj e
    exact ⟨null,recoverRight r (recoverRight l f)⟩
  s2 x := x.b1
  keep2 _ _ _ _ e := e
  get2 _ _ e f := by
    obtain ⟨l,r⟩ := cat_inj e
    exact ⟨null,recoverLeft l f⟩

/-- The four-public-bit, one-stored-bit construction, in parallel on k coordinates. -/
def joint (k : Nat) : Code ⟨k,k,k,k,k,k,k,k,k⟩ (k+k+k+k) where
  send x := cat (cat (cat (mix x.a2 x.b1) (mix x.a0 x.b2)) (mix x.a1 x.b0))
    (mix (mix x.a0 x.a1) x.a2)
  s0 x := mix x.a1 x.b2
  keep0 _ _ _ e f := congr (congrArg mix e) f
  get0 x y e f := by
    obtain ⟨e,t⟩ := cat_inj e
    obtain ⟨e,l₂⟩ := cat_inj e
    obtain ⟨l₀,l₁⟩ := cat_inj e
    have g := recoverRight t (transposeMix l₁ f)
    exact ⟨g, recoverRight l₀ g⟩
  s1 x := mix x.a2 x.b0
  keep1 _ _ _ e f := congr (congrArg mix e) f
  get1 x y e f := by
    obtain ⟨e,t⟩ := cat_inj e
    obtain ⟨e,l₂⟩ := cat_inj e
    obtain ⟨l₀,l₁⟩ := cat_inj e
    rw [cycleMix x.a0, cycleMix y.a0] at t
    have g := recoverRight t (transposeMix l₂ f)
    exact ⟨g, recoverRight l₁ g⟩
  s2 x := mix x.a0 x.b1
  keep2 _ _ _ e f := congr (congrArg mix e) f
  get2 x y e f := by
    obtain ⟨e,t⟩ := cat_inj e
    obtain ⟨e,l₂⟩ := cat_inj e
    obtain ⟨l₀,l₁⟩ := cat_inj e
    rw [← cycleMix x.a2, ← cycleMix y.a2] at t
    have g := recoverRight t (transposeMix l₀ f)
    exact ⟨g, recoverRight l₂ g⟩

private theorem cap_eq {c d : Caps}
    (a0 : c.a0 = d.a0) (a1 : c.a1 = d.a1) (a2 : c.a2 = d.a2)
    (b0 : c.b0 = d.b0) (b1 : c.b1 = d.b1) (b2 : c.b2 = d.b2)
    (s0 : c.s0 = d.s0) (s1 : c.s1 = d.s1) (s2 : c.s2 = d.s2) : c = d := by
  cases c; cases d; simp_all

private theorem transport {c d : Caps} {n m : Nat} (P : Code c n)
    (e : c = d) (f : n = m) : Nonempty (Code d m) := by
  rw [← e, ← f]; exact ⟨P⟩

/-- Realization by integer groups. Spare state positions are padded, spare
input positions use the direct code. -/
theorem packing_code {c : Caps} {h : Nat} (H : Pack c h) :
    Nonempty (Code c (c.jobs - h)) := by
  obtain ⟨p,q,r,u,v,z,ha,hb,hc,hd,he,hf,hg,hh,hi,hj⟩ := H
  let left : Caps :=
    ⟨c.a0 - (p+u+z), c.a1 - (q+u+z), c.a2 - (r+u+z),
     c.b0 - (p+v+z), c.b1 - (q+v+z), c.b2 - (r+v+z),
     c.s0 - (q+r+u+v+z), c.s1 - (p+r+u+v+z), c.s2 - (p+q+u+v+z)⟩
  let pairs := ((pair0 p).tensor (pair1 q)).tensor (pair2 r)
  let tris := (triangleA u).tensor (triangleB v)
  let P := ((pairs.tensor tris).tensor (joint z)).tensor (directCode left)
  refine transport P ?_ ?_
  · apply cap_eq <;> simp only [Caps.plus, left] <;> omega
  · simp only [Caps.jobs, left]
    omega

/-- The exact finite operational theorem. Every integer target h up to the
input length saves h public bits iff the six-column packing admits h. -/
theorem exact_three_reader_law (c : Caps) (h : Nat) (le : h ≤ c.jobs) :
    Nonempty (Code c (c.jobs - h)) ↔ Pack c h := by
  constructor
  · rintro ⟨P⟩
    have bound := P.cuts
    rw [show c.jobs - (c.jobs - h) = h by omega] at bound
    exact cuts_pack bound
  · exact packing_code

theorem exact_three_reader_cuts (c : Caps) (h : Nat) (le : h ≤ c.jobs) :
    Nonempty (Code c (c.jobs - h)) ↔ Cuts c h := by
  rw [exact_three_reader_law c h le, packing_characterization]

def uniform (k : Nat) : Caps := ⟨k,k,k,k,k,k,k,k,k⟩

theorem uniform_lower {k n : Nat} (P : Code (uniform k) n) : 4*k ≤ n := by
  have t := P.cuts.1
  simp only [Caps.jobs, uniform] at t
  omega


/-- Each store retains one fixed private input word, or any function of
that word and the transcript. No adaptive choice of word is allowed. -/
def Raw {k n} (P : Code (uniform k) n) : Prop :=
  ((∀ x y, P.send x = P.send y → x.a1 = y.a1 → P.s0 x = P.s0 y) ∨
   (∀ x y, P.send x = P.send y → x.b2 = y.b2 → P.s0 x = P.s0 y)) ∧
  ((∀ x y, P.send x = P.send y → x.a2 = y.a2 → P.s1 x = P.s1 y) ∨
   (∀ x y, P.send x = P.send y → x.b0 = y.b0 → P.s1 x = P.s1 y)) ∧
  ((∀ x y, P.send x = P.send y → x.a0 = y.a0 → P.s2 x = P.s2 y) ∨
   (∀ x y, P.send x = P.send y → x.b1 = y.b1 → P.s2 x = P.s2 y))

/-- With raw retention the k-fold task requires at least five k-bit words. -/
theorem raw_lower {k n : Nat} (P : Code (uniform k) n) (h : Raw P) : 5*k ≤ n := by
  rcases h with ⟨u|u,v|v,w|w⟩
  · have bound := bit_bound (c := uniform k) (fun x => cat (P.send x) x.a1) (by
      intro x y he
      obtain ⟨e,a1⟩ := cat_inj he
      obtain ⟨a2,b1⟩ := P.get0 x y e (u x y e a1)
      obtain ⟨a0,b2⟩ := P.get1 x y e (v x y e a2)
      obtain ⟨_,b0⟩ := P.get2 x y e (w x y e a0)
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    simp only [Caps.jobs, uniform] at bound
    omega
  · have bound := bit_bound (c := uniform k) (fun x => cat (P.send x) x.a1) (by
      intro x y he
      obtain ⟨e,a1⟩ := cat_inj he
      obtain ⟨a2,b1⟩ := P.get0 x y e (u x y e a1)
      obtain ⟨a0,b2⟩ := P.get1 x y e (v x y e a2)
      obtain ⟨_,b0⟩ := P.get2 x y e (w x y e b1)
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    simp only [Caps.jobs, uniform] at bound
    omega
  · have bound := bit_bound (c := uniform k) (fun x => cat (P.send x) x.b0) (by
      intro x y he
      obtain ⟨e,b0⟩ := cat_inj he
      obtain ⟨a0,b2⟩ := P.get1 x y e (v x y e b0)
      obtain ⟨a1,_⟩ := P.get2 x y e (w x y e a0)
      obtain ⟨a2,b1⟩ := P.get0 x y e (u x y e a1)
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    simp only [Caps.jobs, uniform] at bound
    omega
  · have bound := bit_bound (c := uniform k) (fun x => cat (P.send x) x.a1) (by
      intro x y he
      obtain ⟨e,a1⟩ := cat_inj he
      obtain ⟨a2,b1⟩ := P.get0 x y e (u x y e a1)
      obtain ⟨_,b0⟩ := P.get2 x y e (w x y e b1)
      obtain ⟨a0,b2⟩ := P.get1 x y e (v x y e b0)
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    simp only [Caps.jobs, uniform] at bound
    omega
  · have bound := bit_bound (c := uniform k) (fun x => cat (P.send x) x.b2) (by
      intro x y he
      obtain ⟨e,b2⟩ := cat_inj he
      obtain ⟨a2,b1⟩ := P.get0 x y e (u x y e b2)
      obtain ⟨a0,_⟩ := P.get1 x y e (v x y e a2)
      obtain ⟨a1,b0⟩ := P.get2 x y e (w x y e a0)
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    simp only [Caps.jobs, uniform] at bound
    omega
  · have bound := bit_bound (c := uniform k) (fun x => cat (P.send x) x.b2) (by
      intro x y he
      obtain ⟨e,b2⟩ := cat_inj he
      obtain ⟨a2,b1⟩ := P.get0 x y e (u x y e b2)
      obtain ⟨a0,_⟩ := P.get1 x y e (v x y e a2)
      obtain ⟨a1,b0⟩ := P.get2 x y e (w x y e b1)
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    simp only [Caps.jobs, uniform] at bound
    omega
  · have bound := bit_bound (c := uniform k) (fun x => cat (P.send x) x.b0) (by
      intro x y he
      obtain ⟨e,b0⟩ := cat_inj he
      obtain ⟨a0,b2⟩ := P.get1 x y e (v x y e b0)
      obtain ⟨a1,_⟩ := P.get2 x y e (w x y e a0)
      obtain ⟨a2,b1⟩ := P.get0 x y e (u x y e b2)
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    simp only [Caps.jobs, uniform] at bound
    omega
  · have bound := bit_bound (c := uniform k) (fun x => cat (P.send x) x.b2) (by
      intro x y he
      obtain ⟨e,b2⟩ := cat_inj he
      obtain ⟨a2,b1⟩ := P.get0 x y e (u x y e b2)
      obtain ⟨a1,b0⟩ := P.get2 x y e (w x y e b1)
      obtain ⟨a0,_⟩ := P.get1 x y e (v x y e b0)
      exact inputs_ext a0 a1 a2 b0 b1 b2)
    simp only [Caps.jobs, uniform] at bound
    omega

/-- Save one exchange between readers 1 and 2. All other words are public. -/
def rawCode (k : Nat) : Code (uniform k) (k+k+k+k+k) where
  send x := cat (cat (cat (cat (mix x.a0 x.b0) x.a1) x.a2) x.b1) x.b2
  s0 x := x.a1
  s1 x := x.b0
  s2 x := x.a0
  keep0 _ _ _ e f := e
  get0 x y e f := by
    obtain ⟨e,b2⟩ := cat_inj e
    obtain ⟨e,b1⟩ := cat_inj e
    obtain ⟨e,a2⟩ := cat_inj e
    obtain ⟨e,a1⟩ := cat_inj e
    exact ⟨a2,b1⟩
  keep1 _ _ _ e f := f
  get1 x y e f := by
    obtain ⟨e,b2⟩ := cat_inj e
    obtain ⟨e,b1⟩ := cat_inj e
    obtain ⟨e,a2⟩ := cat_inj e
    obtain ⟨e,a1⟩ := cat_inj e
    exact ⟨recoverLeft e f,b2⟩
  keep2 _ _ _ e f := e
  get2 x y e f := by
    obtain ⟨e,b2⟩ := cat_inj e
    obtain ⟨e,b1⟩ := cat_inj e
    obtain ⟨e,a2⟩ := cat_inj e
    obtain ⟨e,a1⟩ := cat_inj e
    exact ⟨a1,recoverRight e f⟩

theorem rawCode_fixed (k) : Raw (rawCode k) :=
  ⟨Or.inl (fun _ _ _ e => e), Or.inr (fun _ _ _ e => e), Or.inl (fun _ _ _ e => e)⟩

theorem unit_capacity_separation :
    Nonempty (Code (uniform 1) 4) ∧ (∀ n, Code (uniform 1) n → 4 ≤ n) ∧
    (∃ P : Code (uniform 1) 5, Raw P) ∧
    (∀ n (P : Code (uniform 1) n), Raw P → 5 ≤ n) :=
  ⟨⟨joint 1⟩, fun _ P => uniform_lower P, ⟨rawCode 1, rawCode_fixed 1⟩, fun _ P => raw_lower P⟩

end Distinctions.Networks
