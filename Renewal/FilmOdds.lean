module

public import Recharge
public import Flux

@[expose] public section

/-!
# The likelihood ratio of an observed repair history

An offer includes the two arriving raw pairs. A complete run is
invertible if the departures are kept. When initial resident cells
and arriving parities have the same odds and initial reports are fair,
the ratio depends only on the visible current. Hidden completions with
the same current may therefore be summed without changing the odds.
-/

namespace Collision.Bank.Movie
open Seed
variable {I : Type} [DecidableEq I]

abbrev Input (I : Type) := Offer I × Pair × Pair
abbrev Pop (I : Type) := I → Cell

def scene (p : Pop I) (x : Input I) : Scene :=
  ⟨p x.1.left,p x.1.right,p x.1.target,x.2.1,x.2.2⟩

def replaceAt (p : Pop I) (r : Offer I) (s : Scene) : Pop I :=
  fun i => if i = r.left then s.left else if i = r.right then s.right
    else if i = r.target then s.target else p i

def step (p : Pop I) (x : Input I) : Pop I × Input I :=
  let s := hit (scene p x)
  (replaceAt p x.1 s, x.1, s.rawL, s.rawR)

theorem lift_scene (p : Pop I) (x : Input I) :
    scene (step p x).1 (step p x).2 = hit (scene p x) := by
  simp only [step,scene,replaceAt,Ne.symm x.1.distinct,Ne.symm x.1.first,
    Ne.symm x.1.second,ite_false,ite_true]

theorem step_inverse (p : Pop I) (x : Input I) :
    step (step p x).1 (step p x).2 = (p,x) := by
  have e : ∀ u : Pop I, ∀ y : Input I, step u y =
      let w := hit (scene u y)
      (replaceAt u y.1 w,y.1,w.rawL,w.rawR) := fun _ _ => rfl
  rw [e,lift_scene,reversible]
  apply Prod.ext
  · funext i
    by_cases l : i = x.1.left
    · simp [scene,step,replaceAt,l]
    by_cases r : i = x.1.right
    · simp [scene,step,replaceAt,← r,l]
    by_cases t : i = x.1.target
    · simp [scene,step,replaceAt,← t,l,r]
    simp [step,replaceAt,l,r,t]
  · rfl

def run (p : Pop I) : List (Input I) → Pop I × List (Input I)
  | [] => (p,[])
  | x::xs =>
    let q := step p x
    let v := run q.1 xs
    (v.1,v.2 ++ [q.2])

theorem unwind (p : Pop I) (xs : List (Input I)) (x : Input I) :
    run p (xs ++ [x]) = ((step (run p xs).1 x).1,(step (run p xs).1 x).2::(run p xs).2) := by
  induction xs generalizing p with
  | nil => rfl
  | cons y ys ih => simp only [List.cons_append,run,ih]

theorem invert (p : Pop I) (xs : List (Input I)) :
    run (run p xs).1 (run p xs).2 = (p,xs) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp only [run,unwind,ih,step_inverse]

theorem length (p : Pop I) (xs : List (Input I)) :
    (run p xs).2.length = xs.length := by
  induction xs generalizing p <;> simp_all [run]

def bit (c : Cell) : Int := c.localBit.toNat
def level (ids : List I) (p : Pop I) := S ids (fun i => bit (p i))
def dot (i j : I) (d : Int) := if j = i then d else 0

theorem one_site (ids : List I) (nd : ids.Nodup) (i : I) (h : i ∈ ids) (d : Int) :
    S ids (fun j => dot i j d) = d := by
  induction ids with
  | nil => simp at h
  | cons a xs ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp nd
    rw [sum_cons]
    rcases List.mem_cons.mp h with e|f
    · subst i
      have zero : S xs (fun j => dot a j d) = 0 := by
        have zm : ∀ ys : List I, a ∉ ys → S ys (fun j => dot a j d) = 0 := by
          intro ys
          induction ys with
          | nil => simp [S]
          | cons b bs step =>
            intro hb
            simp only [List.mem_cons,not_or] at hb
            rw [sum_cons,step hb.2]
            simp [dot,Ne.symm hb.1]
        exact zm xs ha
      rw [zero]; simp [dot]
    · have ne : a ≠ i := by intro e; exact ha (e.symm ▸ f)
      rw [ih hn f]
      simp [dot,ne]

theorem change_level (ids : List I) (nd : ids.Nodup) (all : ∀ i, i ∈ ids)
    (p : Pop I) (x : Input I) :
    level ids (step p x).1 - level ids p =
    stockLevel (hit (scene p x)) - stockLevel (scene p x) := by
  let v := hit (scene p x)
  let l := bit v.left - bit (p x.1.left)
  let r := bit v.right - bit (p x.1.right)
  let t := bit v.target - bit (p x.1.target)
  have f : (fun i => bit ((step p x).1 i) - bit (p i)) =
      fun i => dot x.1.left i l + dot x.1.right i r + dot x.1.target i t := by
    funext i
    by_cases a : i = x.1.left
    · subst i; simp [dot,x.1.distinct,x.1.first,l,v,step,replaceAt]
    by_cases b : i = x.1.right
    · subst i; simp [dot,x.1.second,a,r,v,step,replaceAt]
    by_cases c : i = x.1.target
    · subst i; simp [dot,a,b,t,v,step,replaceAt]
    simp [dot,step,replaceAt,a,b,c]
  unfold level
  rw [← sum_sub,f,sum_add,sum_add,one_site ids nd _ (all _),
    one_site ids nd _ (all _),one_site ids nd _ (all _)]
  change l+r+t = bit v.left + bit v.right + bit v.target -
    (bit (p x.1.left) + bit (p x.1.right) + bit (p x.1.target))
  unfold l r t
  omega

def inputCost (x : Input I) : Int :=
  (parity x.2.1).toNat + ((parity x.2.2).toNat : Int)

def visibleStep (p : Pop I) (x : Input I) :=
  let s := scene p x
  read s.left.data.report s.right.data.report s.target.data.report
    (hit s).target.data.report

def current (p : Pop I) : List (Input I) → Int
  | [] => 0
  | x::xs => visibleStep p x + current (step p x).1 xs

theorem local_balance (ids : List I) (nd : ids.Nodup) (all : ∀ i, i ∈ ids)
    (p : Pop I) (x : Input I) :
    visibleStep p x = inputCost (step p x).2 - inputCost x +
      (level ids (step p x).1 - level ids p) := by
  rw [change_level ids nd all]
  have h : visibleStep p x = performed (scene p x) :=
    visible _ _ _ _
  rw [h,balance]
  congr 1
  simp only [charged,burn,inputCost,step,scene]
  omega

def depleted (ids : List I) (p : Pop I) (xs : List (Input I)) :=
  level ids p + S xs inputCost

theorem tail_sum (xs : List Int) (x : Int) : (xs ++ [x]).sum = xs.sum + x := by
  induction xs with
  | nil => simp
  | cons y ys ih => simp [ih,Int.add_assoc]

theorem ledger (ids : List I) (nd : ids.Nodup) (all : ∀ i, i ∈ ids)
    (p : Pop I) (xs : List (Input I)) :
    current p xs = depleted ids (run p xs).1 (run p xs).2 - depleted ids p xs := by
  induction xs generalizing p with
  | nil => simp [current,run]
  | cons x xs ih =>
    rw [current,local_balance ids nd all,ih]
    unfold depleted S
    simp only [run,List.map_append,List.map_cons,List.map_nil,tail_sum,
      List.sum_cons,List.sum_nil]
    omega

theorem reversal (ids : List I) (nd : ids.Nodup) (all : ∀ i, i ∈ ids)
    (p : Pop I) (xs : List (Input I)) :
    current (run p xs).1 (run p xs).2 = -current p xs := by
  rw [ledger ids nd all,invert,ledger ids nd all]; dsimp; omega

theorem closed (ids : List I) (nd : ids.Nodup) (all : ∀ i, i ∈ ids)
    (p : Pop I) (xs : List (Input I))
    (cells : level ids (run p xs).1 = level ids p)
    (raw : S (run p xs).2 inputCost = S xs inputCost) : current p xs = 0 := by
  rw [ledger ids nd all]
  simp [depleted,cells,raw]

def budget (ids : List I) (xs : List (Input I)) : Int := ids.length + 2*(xs.length : Int)

theorem binary_cap {A : Type} (ys : List A) (f : A → Int) (b : Int)
    (bound : ∀ x, f x ≤ b) : S ys f ≤ (ys.length : Int)*b := by
  rw [← sum_const]; exact sum_le ys fun x _ => bound x

omit [DecidableEq I] in
theorem fits (ids : List I) (p : Pop I) (xs : List (Input I)) :
    depleted ids p xs ≤ budget ids xs := by
  have h := binary_cap ids (fun i => bit (p i)) 1 (by
    intro i; dsimp only [bit]; cases (p i).localBit <;> decide)
  have k := binary_cap xs inputCost 2 (by
    intro x; unfold inputCost; cases parity x.2.1 <;> cases parity x.2.2 <;> decide)
  unfold depleted level budget
  omega

/-- Integer mass at fresh:spent ratio q:1 for the initial cells and
arriving pairs. The omitted normalizer depends only on size and length. -/
def likelihood (q : Nat) (ids : List I) (p : Pop I) (xs : List (Input I)) :=
  q ^ (budget ids xs - depleted ids p xs).toNat

theorem ratio (q k : Nat) (ids : List I) (nd : ids.Nodup) (all : ∀ i, i ∈ ids)
    (p : Pop I) (xs : List (Input I)) (score : current p xs = k) :
    likelihood q ids p xs = q^k * likelihood q ids (run p xs).1 (run p xs).2 := by
  have ht : budget ids (run p xs).2 = budget ids xs := by
    unfold budget; rw [length]
  have cap := fits ids (run p xs).1 (run p xs).2
  rw [ht] at cap
  rw [ledger ids nd all] at score
  unfold likelihood
  rw [ht,← Nat.pow_add]
  congr 1
  omega

abbrev Path (I : Type) := Pop I × List (Input I)

/-- Sum over any list of completions of one report record. The paired
list contains exactly the corresponding reversed completions by invert. -/
theorem hidden_sum (q k : Nat) (ids : List I) (nd : ids.Nodup) (all : ∀ i, i ∈ ids)
    (paths : List (Path I)) (score : ∀ a ∈ paths, current a.1 a.2 = k) :
    (paths.map fun a => likelihood q ids a.1 a.2).sum =
    q^k * (paths.map fun a => likelihood q ids (run a.1 a.2).1 (run a.1 a.2).2).sum := by
  induction paths with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    rw [ratio q k ids nd all x.1 x.2 (score x List.mem_cons_self),
      ih fun a ha => score a (List.mem_cons_of_mem x ha)]

end Collision.Bank.Movie
