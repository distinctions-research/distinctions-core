module

public import Std

@[expose] public section

/-!
# Folding a repeated bit on a path

A block consists of two arms of length `t`, with sites numbered from 0
through `2*t - 1`. In each of the first `t - 1` layers, the bit just inside
each end of the remaining interval controls a CNOT onto that end. The last
layer has one CNOT across the central edge. The surviving site is `t`.

This is a time-dependent circuit on basis strings. Every string has an
inverse image. Only the two constant inputs come with a compression claim.
-/
namespace Collision.Fold

abbrev Site (t : Nat) := Fin (2 * t)
abbrev Word (t : Nat) := Site t → Bool

variable {t : Nat}

/-- Every gate is nearest neighbor by construction. -/
structure Gate (t : Nat) where
  target : Site t
  control : Site t
  adjacent : target.val + 1 = control.val ∨ control.val + 1 = target.val

def Gate.disjoint (a b : Gate t) : Prop :=
  a.target ≠ b.target ∧ a.control ≠ b.target ∧
  a.target ≠ b.control ∧ a.control ≠ b.control

def cnot (g : Gate t) (x : Word t) : Word t :=
  fun i => if i = g.target then x g.target ^^ x g.control else x i

theorem cnot_twice (g : Gate t) (x : Word t) : cnot g (cnot g x) = x := by
  have ne : g.control ≠ g.target := by
    intro eq
    have adj := g.adjacent
    rw [eq] at adj
    omega
  funext i
  by_cases h : i = g.target <;> simp [cnot, ne, h, Bool.xor_assoc]

theorem cnot_commute {a b : Gate t} (hd : a.disjoint b) (x : Word t) :
    cnot a (cnot b x) = cnot b (cnot a x) := by
  obtain ⟨h, k, l, _⟩ := hd
  funext i
  by_cases e : i = a.target <;> simp [cnot, e, h, k, Ne.symm h, Ne.symm l]

def left (k : Fin t) : Gate t where
  target := ⟨k.val, by omega⟩
  control := ⟨k.val + 1, by omega⟩
  adjacent := .inl rfl

def right (k : Fin t) : Gate t where
  target := ⟨2*t - 1 - k.val, by omega⟩
  control := ⟨2*t - 2 - k.val, by omega⟩
  adjacent := .inr (by simp only; omega)

theorem arms_disjoint (k : Fin t) (hk : k.val + 1 < t) :
    (left k).disjoint (right k) := by
  simp only [Gate.disjoint, left, right, ne_eq, Fin.ext_iff]
  omega

/-- Zero-based schedule. Layers outside the requested depth are idle. -/
def layer (t k : Nat) : List (Gate t) :=
  if h : k < t then
    if k + 1 < t then [left ⟨k,h⟩, right ⟨k,h⟩] else [left ⟨k,h⟩]
  else []

theorem layer_disjoint (t k : Nat) : (layer t k).Pairwise Gate.disjoint := by
  unfold layer
  split
  · split
    · rename_i h hk
      simp [List.pairwise_cons, arms_disjoint ⟨k,h⟩ hk]
    · simp
  · simp

theorem layer_size (t k : Nat) (hk : k < t) :
    (layer t k).length = if k + 1 < t then 2 else 1 := by
  by_cases hs : k + 1 < t <;> simp [layer, hk, hs]

def step (t k : Nat) (x : Word t) : Word t :=
  (layer t k).foldr cnot x

theorem step_twice (t k : Nat) (x : Word t) : step t k (step t k x) = x := by
  unfold step layer
  split
  · split
    · rename_i h hk
      simp only [List.foldr]
      rw [← cnot_commute (arms_disjoint ⟨k,h⟩ hk) (cnot _ x), cnot_twice, cnot_twice]
    · exact cnot_twice _ x
  · rfl

def run (t : Nat) : Nat → Word t → Word t
  | 0, x => x
  | k+1, x => step t k (run t k x)

def undo (t : Nat) : Nat → Word t → Word t
  | 0, x => x
  | k+1, x => undo t k (step t k x)

theorem undo_run (t k : Nat) (x : Word t) : undo t k (run t k x) = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run, undo, step_twice, ih]

theorem run_undo (t k : Nat) (x : Word t) : run t k (undo t k x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [run, undo, ih, step_twice]

/-- After clearing `k` sites at both ends, the remaining interval carries `b`. -/
def front (t k : Nat) (b : Bool) : Word t :=
  fun i => if k ≤ i.val ∧ i.val + k < 2*t then b else false

def single (t : Nat) (b : Bool) : Word t :=
  fun i => if i.val = t then b else false

theorem advance (t k : Nat) (hk : k + 1 < t) (b : Bool) :
    step t k (front t k b) = front t (k+1) b := by
  have h : k < t := by omega
  funext i
  simp only [step, layer, dite_eq_left h, ite_eq_left hk, List.foldr, cnot,
    left, right, front, Fin.ext_iff]
  have h₁ : k ≠ 2*t - 1 - k := by omega
  have h₂ : k + 1 ≠ 2*t - 1 - k := by omega
  simp only [ite_eq_right h₁, ite_eq_right h₂]
  split
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), Bool.xor_self]
  · split
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), Bool.xor_self]
    · congr 1
      exact propext (by omega)

theorem before_last (t k : Nat) (hk : k < t) (b : Bool) :
    run t k (fun _ => b) = front t k b := by
  induction k with
  | zero =>
    funext i
    simp [run, front, i.isLt]
  | succ k ih => rw [run, ih (by omega), advance t k hk]

theorem last (t k : Nat) (hk : k + 1 = t) (b : Bool) :
    step t k (front t k b) = single t b := by
  have h : k < t := by omega
  have hn : ¬ k + 1 < t := by omega
  funext i
  simp only [step, layer, dite_eq_left h, ite_eq_right hn, List.foldr, cnot,
    left, front, single, Fin.ext_iff]
  split
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), Bool.xor_self]
  · congr 1
    exact propext (by omega)

/-- On the repetition code the depth-`t` circuit leaves one data site. -/
theorem compress (t : Nat) (ht : 0 < t) (b : Bool) :
    run t t (fun _ => b) = single t b := by
  cases t with
  | zero => omega
  | succ k => rw [run, before_last _ _ (by omega), last _ _ rfl]

theorem expand (t : Nat) (ht : 0 < t) (b : Bool) :
    undo t t (single t b) = fun _ => b := by
  rw [← compress t ht, undo_run]

/-! ## Parallel copies on consecutive blocks -/

variable {m : Nat}

abbrev Blocks (m t : Nat) := Fin m → Word t

/-- Place a block on the path by adding the length of all preceding blocks. -/
def flat (j : Fin m) (i : Site t) : Fin (m * (2*t)) :=
  ⟨j.val * (2*t) + i.val, by
    have h := Nat.mul_le_mul_right (2*t) j.isLt
    rw [Nat.succ_mul] at h
    omega⟩

theorem flat_separate {j l : Fin m} (h : j < l) (i p : Site t) :
    flat j i < flat l p := by
  have bound := Nat.mul_le_mul_right (2*t) (show j.val + 1 ≤ l.val from h)
  rw [Nat.succ_mul] at bound
  simp only [Fin.lt_def, flat]
  omega

theorem flat_adjacent (j : Fin m) (g : Gate t) :
    (flat j g.target).val + 1 = (flat j g.control).val ∨
    (flat j g.control).val + 1 = (flat j g.target).val := by
  have := g.adjacent
  simp only [flat]
  omega

/-- One simultaneous update on all blocks, using the same layer number. -/
def parallelStep (m t k : Nat) (x : Blocks m t) : Blocks m t :=
  fun j => step t k (x j)

def parallelRun (m t : Nat) : Nat → Blocks m t → Blocks m t
  | 0, x => x
  | k+1, x => parallelStep m t k (parallelRun m t k x)

theorem parallel_run (m t k : Nat) (x : Blocks m t) (j : Fin m) :
    parallelRun m t k x j = run t k (x j) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [parallelRun, parallelStep, ih, run]

theorem parallel_reversible (m t k : Nat) (x : Blocks m t) :
    (fun j => undo t k (parallelRun m t k x j)) = x ∧
    parallelRun m t k (fun j => undo t k (x j)) = x := by
  constructor <;> funext j <;> rw [parallel_run]
  · exact undo_run _ _ _
  · exact run_undo _ _ _

/-- Every block can carry a different bit, with no increase in depth. -/
theorem parallel_compress (m t : Nat) (ht : 0 < t) (bits : Fin m → Bool) :
    parallelRun m t t (fun j _ => bits j) = fun j => single t (bits j) := by
  funext j
  rw [parallel_run, compress t ht]

/-- For the two global constant inputs, precisely one site per block differs. -/
theorem differing_sites (m t : Nat) (ht : 0 < t) (j : Fin m) (i : Site t) :
    parallelRun m t t (fun _ _ => false) j i ≠
      parallelRun m t t (fun _ _ => true) j i ↔ i.val = t := by
  rw [parallel_run, parallel_run, compress t ht, compress t ht]
  by_cases h : i.val = t <;> simp [single, h]

end Collision.Fold
