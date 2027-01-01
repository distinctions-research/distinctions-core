module

public import WaitingBlocks
public import EffectPower

@[expose] public section

/-!
# The time fraction for an ordered sequence of gates

Use one normalized register of L values. For an initial value zero,
every spectral block has weight 1/L. The block contributions are the
products of two squared coordinates of the register eigenvectors.
-/
namespace Waiting
open Seed

structure Flat (I : Type) where
  modes : List I
  L : Nat
  k : Int
  size : modes.length = L
  nonempty : 0 < L
  positive : 0 < k
  weight : I → Nat → Int
  endpoint : ∀ i ∈ modes, weight i 0 = k
  rows : ∀ r < L, S modes (fun i => weight i r) = (L:Int)*k

namespace Flat
variable {I : Type} (g : Flat I)

def average (r : Nat) := S g.modes (fun i => g.weight i 0 * g.weight i r)
def ready (n : Nat) := S ((List.range g.L).drop n) g.average
def scale := (g.L:Int)*g.k

theorem uniform (r : Nat) (hr : r < g.L) :
    g.average r = g.k*g.scale := by
  have eq : S g.modes (fun i => g.weight i 0 * g.weight i r) =
      S g.modes (fun i => g.k * g.weight i r) := by
    unfold S
    rw [List.map_congr_left (fun i h => by rw [g.endpoint i h])]
  rw [average,eq,sum_mul,g.rows r hr]; rfl

theorem all_gates (n : Nat) :
    g.ready n = ((g.L-n : Nat):Int)*(g.k*g.scale) := by
  have same : S ((List.range g.L).drop n) g.average =
      S ((List.range g.L).drop n) (fun _ => g.k*g.scale) := by
    unfold S
    exact congrArg List.sum (List.map_congr_left (fun i h =>
      g.uniform i (List.mem_range.mp (List.mem_of_mem_drop h))))
  rw [ready,same,sum_const,List.length_drop,List.length_range]

theorem fraction (n : Nat) :
    (g.L:Int)*g.ready n = ((g.L-n : Nat):Int)*sq g.scale := by
  rw [all_gates,Int.mul_left_comm (g.L:Int),← Int.mul_assoc (g.L:Int) g.k]
  rfl

theorem mass : g.ready 0 = sq g.scale := by
  rw [all_gates,Nat.sub_zero,← Int.mul_assoc]; rfl

theorem two (twoSteps : 2 ≤ g.L) :
    (g.L:Int)*g.ready 2 = ((g.L:Int)-2)*g.ready 0 := by
  rw [fraction,mass,Int.ofNat_sub twoSteps]; rfl

theorem first (d : Int) :
    ((g.L:Int)*d)*g.average 0 = d*sq g.scale := by
  rw [g.uniform 0 g.nonempty,Int.mul_comm (g.L:Int) d,Int.mul_assoc,← Int.mul_assoc (g.L:Int)]
  rfl

theorem unrestricted (u : I → Int) :
    S g.modes (fun i => u i * g.weight i 0) = g.k * S g.modes u := by
  rw [←sum_mul]
  unfold S
  exact congrArg List.sum (List.map_congr_left (fun i h =>
    by rw [g.endpoint i h,Int.mul_comm]))

end Flat

/-- Exact penalty for nonuniform endpoint weights. Multiplying
    through by L makes the mean weight integral if needed. -/
theorem penalty {I : Type} (xs : List I) (p : I → Int) (k : Int)
    (total : S xs p = (xs.length:Int)*k) :
    Q xs p = (xs.length:Int)*sq k + Q xs (fun i => p i-k) := by
  have e := Q_sub xs p (fun _ => k)
  have q : Q xs (fun _ => k) = (xs.length:Int)*sq k := sum_const xs _
  have b : pair xs p (fun _ => k) = (xs.length:Int)*sq k := by
    have f (i : I) : p i*k = k*p i := Int.mul_comm _ _
    simp only [pair,f,sum_mul,total]
    rw [Int.mul_left_comm k]; rfl
  rw [q,b] at e
  omega

theorem equality {I : Type} (xs : List I) (p : I → Int) (k : Int)
    (total : S xs p = (xs.length:Int)*k) :
    Q xs p = (xs.length:Int)*sq k ↔ ∀ i ∈ xs, p i=k := by
  rw [penalty xs p k total]
  have a (ys : List I) :
      Q ys (fun i => p i-k) = 0 ↔ ∀ i ∈ ys, p i=k := by
    induction ys with
    | nil => simp [Q,S]
    | cons i ys ih =>
      have g := Q_nn ys (fun i => p i-k)
      have s := sq_nn (p i-k)
      have z : sq (p i-k) = 0 ↔ p i=k := by rw [sq,Int.mul_eq_zero]; omega
      rw [List.forall_mem_cons,←ih]
      change sq (p i-k) + Q ys (fun i => p i-k) = 0 ↔ _
      omega
  rw [← a xs]; omega

open EffectPower

/-- The payload may include unknown spectator data. -/
structure Service (S : Type) where
  fwd : Nat → S → S
  rev : Nat → S → S
  inverse : ∀ i, Inverse (fwd i) (rev i)

namespace Service
variable {S : Type} (s : Service S)

def program (x : S) : Nat → S
  | 0 => x
  | r+1 => s.fwd r (program x r)

/-- The payload can move only at authorized crossings. Arbitrary
    reversals and stretches of other work are allowed. -/
inductive Reach (L : Nat) (x : S) : Nat → S → Prop
  | start : 0 < L → Reach L x 0 x
  | hold {r y} : Reach L x r y → Reach L x r y
  | up {r y} : Reach L x r y → r+1 < L → Reach L x (r+1) (s.fwd r y)
  | down {r y} : Reach L x (r+1) y → Reach L x r (s.rev r y)

theorem invariant {L r : Nat} {x y : S} (h : s.Reach L x r y) :
    r < L ∧ y = s.program x r := by
  induction h with
  | start ok => exact ⟨ok,rfl⟩
  | hold _ ih => exact ih
  | up _ ok ih => rw [ih.2,program]; exact ⟨ok,rfl⟩
  | @down r y _ ih =>
    have e : r+1 < L := ih.1
    refine ⟨by omega,?_⟩
    rw [ih.2,program]
    exact congrFun (s.inverse r).forward _

theorem available {L r : Nat} {x y : S} (h : s.Reach L x r y)
    (loaded : ∀ i, 2 ≤ i → s.fwd i = id) (done : 2 ≤ r) :
    y = s.fwd 1 (s.fwd 0 x) := by
  have fixed (j : Nat) : s.program x (2+j) = s.fwd 1 (s.fwd 0 x) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.add_succ,program,loaded _ (by omega),id_eq,ih]
  have e := fixed (r-2)
  rw [Nat.add_sub_of_le done] at e
  exact (s.invariant h).2.trans e

end Service
end Waiting
