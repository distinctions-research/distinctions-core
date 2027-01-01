module

public import Lifetime

@[expose] public section

/-!
# Signed future work after one oriented operation

Compare both orientations of a stationary seed J. A detector K scores
a transition by K(e) on the listed orientation and -K(e) on its reverse.
The signed excess counts all following opportunities in a fixed window.
The initial operation is excluded. No timing noise or holding is required.
The result concerns differences of conditional expectations.
-/
namespace Seed

variable {V : Type}

theorem symmetric (xs : List V) (a b : V → Int) :
    pair xs a b = pair xs b a := by simp only [pair,Int.mul_comm]

theorem minus_right (xs : List V) (a b c : V → Int) :
    pair xs a (fun x => b x - c x) = pair xs a b - pair xs a c := by
  simp only [pair,Int.mul_sub,sum_sub]

theorem plus_right (xs : List V) (a b c : V → Int) :
    pair xs a (fun x => b x + c x) = pair xs a b + pair xs a c := by
  simp only [pair,Int.add_mul,Int.mul_add,sum_add]

theorem self_pair (xs : List V) (a : V → Int) : pair xs a a = Q xs a := rfl

theorem twice_shift (xs : List V) (a b : V → Int) :
    Q xs (fun e => a e + a e - b e) =
      Q xs b + 4*(Q xs a - pair xs a b) := by
  rw [Q_sub,Q_add,self_pair,symmetric _ _ b,plus_right,symmetric xs b a]
  omega

theorem between (xs : List V) (a b : V → Int) (small : Q xs b ≤ Q xs a) :
    -Q xs a ≤ pair xs a b ∧ pair xs a b ≤ Q xs a := by
  have h := Q_nn xs (fun x => a x - b x)
  have k := Q_nn xs (fun x => a x + b x)
  rw [Q_sub] at h
  rw [Q_add] at k
  omega

namespace Network

variable (G : Network V)

/-- Sum the excess over all subsequent ticks before normalization. -/
def response (K : Flow V) (u : Trace V) (n : Nat) :=
  -total (fun t => pair G.bonds K (grad (u t))) n

variable {G} {u v : Trace V} {J K : Flow V} {n : Nat}

theorem response_density (b : G.Carries K (v 0)) (u : Trace V) (n : Nat) :
    G.response K u n = -(G.D * total (fun t => pair G.sites (v 0) (u t)) n) := by
  unfold response
  simp only [b _, total_mul]

theorem integrated (G : Network V) (J K : Flow V) (u : Trace V) (n : Nat) :
    G.response K u n = pair G.bonds K (carry J u n) - pair G.bonds K J := by
  induction n with
  | zero => simp [response,total,carry]
  | succ n ih =>
    unfold response at *
    rw [total,carry]
    unfold update
    rw [minus_right]
    omega

theorem contracts (a : G.Carries J (u 0)) (h : G.Runs u n) :
    Q G.bonds (carry J u n) ≤ Q G.bonds J := by
  have e := hold_budget a h
  have p := total_le (n := n) (f := fun _ => 0) (fun t _ => Q_nn G.sites (u t))
  rw [total_const,Int.mul_zero] at p
  have q := Int.mul_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) G.holding) p
  omega

theorem slide {x y : V → Int} (a : G.Carries J x) (b : G.Carries K y) :
    pair G.bonds J (update K y) = pair G.bonds (update J x) K := by
  rw [symmetric G.bonds (update J x)]
  unfold update
  rw [minus_right,a,minus_right,b,
    symmetric G.sites y x,symmetric G.bonds K J]

theorem move_steps (a : G.Carries J (u 0)) (h : G.Runs u n)
    (b : G.Carries K (v 0)) (k : G.Runs v n)
    (i j d : Nat) (left : i+d ≤ n) (right : j+d ≤ n) :
    pair G.bonds (carry J u i) (carry K v (j+d)) =
      pair G.bonds (carry J u (i+d)) (carry K v j) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ,carry,slide (propagated a h (by omega)) (propagated b k (by omega))]
    rw [← carry,ih (i+1) (by omega) (by omega),show i+1+d=i+(d+1) by omega]

theorem reciprocity (a : G.Carries J (u 0)) (h : G.Runs u n)
    (b : G.Carries K (v 0)) (k : G.Runs v n) :
    G.response K u n = G.response J v n := by
  have s := move_steps a h b k 0 0 n (by omega) (by omega)
  simp only [Nat.zero_add,carry] at s
  rw [integrated G J,integrated G K,s,symmetric G.bonds K J,symmetric G.bonds K (carry J u n)]

theorem own (a : G.Carries J (u 0)) (h : G.Runs u n) :
    -(2 * Q G.bonds J) ≤ G.response J u n ∧ G.response J u n ≤ 0 := by
  obtain ⟨l,r⟩ := between _ _ _ (contracts a h)
  rw [integrated G J,self_pair]
  omega

theorem halfway (a : G.Carries J (u 0)) (h : G.Runs u (n+n)) :
    G.response J u (n+n) = Q G.bonds (carry J u n) - Q G.bonds J := by
  have s := move_steps a h a h 0 n n (by omega) (by omega)
  simp only [Nat.zero_add,carry] at s
  rw [integrated G J,s,self_pair,self_pair]

theorem even_own (a : G.Carries J (u 0)) (h : G.Runs u (n+n)) :
    -Q G.bonds J ≤ G.response J u (n+n) ∧ G.response J u (n+n) ≤ 0 := by
  refine ⟨?_,(own a h).2⟩
  rw [halfway a h]
  have q := Q_nn G.bonds (carry J u n)
  omega

theorem ball (a : G.Carries J (u 0)) (h : G.Runs u (n+n)) :
    Q G.bonds (fun e => carry J u (n+n) e + carry J u (n+n) e - J e) ≤ Q G.bonds J := by
  have s := halfway a h
  rw [integrated G J,self_pair] at s
  have tail : G.Runs (fun i => u (n+i)) n := by
    intro i hi
    exact h (n+i) (by omega)
  have after (j : Nat) : carry (carry J u n) (fun i => u (n+i)) j = carry J u (n+j) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [carry,ih,Nat.add_succ,carry]
  have p := contracts (J := carry J u n) (u := fun i => u (n+i))
    (propagated a h (show n ≤ n+n by omega)) tail
  rw [after] at p
  rw [twice_shift,symmetric _ _ J]
  omega

/-- The overlap term allows the detector to include some of the
original operations. -/
theorem centered (a : G.Carries J (u 0)) (h : G.Runs u (n+n)) (K : Flow V) :
    sq (2*G.response K u (n+n) + pair G.bonds K J) ≤ Q G.bonds K * Q G.bonds J := by
  have w := ball a h
  have s := Int.le_trans (cs G.bonds K _) (Int.mul_le_mul_of_nonneg_left w (Q_nn G.bonds K))
  rw [minus_right,plus_right] at s
  rw [integrated G J,show 2*(pair G.bonds K (carry J u (n+n)) - pair G.bonds K J) +
    pair G.bonds K J = pair G.bonds K (carry J u (n+n)) +
      pair G.bonds K (carry J u (n+n)) - pair G.bonds K J by omega]
  exact s

theorem disjoint_even (a : G.Carries J (u 0)) (h : G.Runs u (n+n))
    (apart : pair G.bonds K J = 0) :
    4 * sq (G.response K u (n+n)) ≤ Q G.bonds K * Q G.bonds J := by
  have z := centered a h K
  rw [apart,Int.add_zero,product_sq,show sq 2 = 4 from rfl] at z
  exact z

theorem disjoint_all (a : G.Carries J (u 0)) (h : G.Runs u n)
    (apart : pair G.bonds K J = 0) :
    sq (G.response K u n) ≤ Q G.bonds K * Q G.bonds J := by
  rw [integrated G J,apart,Int.sub_zero]
  exact Int.le_trans (cs _ _ _) (Int.mul_le_mul_of_nonneg_left (contracts a h) (Q_nn _ _))

end Network
end Seed
