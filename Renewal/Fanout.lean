module

public import Transfer

@[expose] public section

/-!
# One shared bound for all disjoint receivers

Choose any orthogonal list of signed currents disjoint from the seed.
For each K, clear a common denominator z so that its weight is
z times the integrated response divided by the squared norm of K.
The squared responses must share one budget, regardless of list length.
-/
namespace Seed.Network

variable {V : Type} {G : Network V} {u : Trace V} {J : Flow V} {n : Nat}

abbrev Detector (V : Type) := Flow V × Int

def mix : List (Detector V) → Flow V
  | [] => fun _ => 0
  | (f,w)::xs => fun e => w*f e + mix xs e

def separate (G : Network V) (J : Flow V) (xs : List (Detector V)) :=
  ∀ a ∈ xs, pair G.bonds J a.1 = 0

theorem orth_mix {xs : List (Detector V)} (d : G.separate J xs) :
    pair G.bonds J (mix xs) = 0 := by
  induction xs with
  | nil => simp only [mix,pair,Int.mul_zero,sum_const]
  | cons a xs ih =>
    rcases a with ⟨f,w⟩
    have m := d (f,w) List.mem_cons_self
    have k := ih (fun a h => d a (List.mem_cons_of_mem _ h))
    change pair G.bonds J (fun e => w*f e + mix xs e) = 0
    rw [plus_right,scale_right,k]
    change pair G.bonds J f = 0 at m
    rw [m,Int.mul_zero,Int.add_zero]

theorem mix_read (G : Network V) (xs : List (Detector V)) (u : Trace V) (n : Nat) :
    G.response (mix xs) u n = S xs (fun a => a.2 * G.response a.1 u n) := by
  induction xs with
  | nil =>
    rw [integrated G (fun _ => 0)]
    simp [mix,pair,S]
  | cons a xs ih =>
    rcases a with ⟨f,w⟩
    rw [sum_cons,← ih]
    change G.response (fun e => w*f e + mix xs e) u n = w*G.response f u n + _
    rw [integrated G f,integrated G f, integrated G f]
    have dist (t : Flow V) : pair G.bonds (fun e => w*f e + mix xs e) t =
        w * pair G.bonds f t + pair G.bonds (mix xs) t := by
      rw [symmetric,plus_right,scale_right,symmetric G.bonds t f,symmetric G.bonds t (mix xs)]
    rw [dist,dist,Int.mul_sub]; omega

def Independent (G : Network V) (xs : List (Detector V)) :=
  xs.Pairwise fun a b => pair G.bonds a.1 b.1 = 0

theorem price {xs : List (Detector V)} (d : G.Independent xs) (z : Int)
    (eq : ∀ a ∈ xs, a.2 * Q G.bonds a.1 = z * G.response a.1 u n) :
    Q G.bonds (mix xs) = z * G.response (mix xs) u n := by
  rw [mix_read]
  induction xs with
  | nil =>
    change S G.bonds (fun _ => 0) = z*0
    rw [sum_const,Int.mul_zero,Int.mul_zero]
  | cons a xs ih =>
    rcases a with ⟨f,w⟩
    obtain ⟨sep,ind⟩ := List.pairwise_cons.mp d
    have e : w * Q G.bonds f = z * G.response f u n := eq _ List.mem_cons_self
    have t := ih ind (fun b h => eq _ (List.mem_cons_of_mem _ h))
    have apart := orth_mix (J := f) (G := G) (xs := xs) sep
    change Q G.bonds (fun i => w*f i + mix xs i) = _
    rw [Q_add,norm_scale,symmetric _ _ (mix xs),scale_right,symmetric _ _ f,apart,
      Int.mul_zero,Int.mul_zero,Int.add_zero,t,sum_cons,Int.mul_add,sq,Int.mul_assoc,e]
    rw [Int.mul_left_comm w z]

theorem fanout (start : G.Carries J (u 0)) (run : G.Runs u (n+n))
    (pos : 0 < Q G.bonds J) (xs : List (Detector V))
    (outside : G.separate J xs) (ind : G.Independent xs)
    (z : Int) (den : 0 < z)
    (eq : ∀ a ∈ xs, a.2 * Q G.bonds a.1 = z * G.response a.1 u (n+n)) :
    Q G.bonds J * S xs (fun a => a.2 * G.response a.1 u (n+n)) ≤
      z * (-G.response J u (n+n) * (Q G.bonds J + G.response J u (n+n))) := by
  rw [← mix_read]
  have ortho := orth_mix outside
  rw [symmetric] at ortho
  have bound := transfer start run ortho pos
  have h := price ind z eq
  rw [h,sq,← Int.mul_assoc,Int.mul_assoc z,Int.mul_left_comm z] at bound
  have a := even_own start run
  have nn := Int.mul_nonneg (show 0 ≤ -G.response J u (n+n) by omega)
    (show 0 ≤ Q G.bonds J + G.response J u (n+n) by omega)
  by_cases p : 0 < G.response (mix xs) u (n+n)
  · rw [Int.mul_comm _ (G.response (mix xs) u (n+n))] at bound
    exact Int.le_of_mul_le_mul_left bound p
  · have x := Int.mul_le_mul_of_nonneg_left (Int.not_lt.mp p) (Int.le_of_lt pos)
    rw [Int.mul_zero] at x
    exact Int.le_trans x (Int.mul_nonneg (Int.le_of_lt den) nn)

end Seed.Network
