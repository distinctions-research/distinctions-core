module

public import RenewalLaw

@[expose] public section

/-!
# A sharp limitation on a resident reader driven by one binary input

Use the cycle coordinate of PortCycle. Write a,b for the integer
weights of + and − input, a>b. At each site the two departing weights
are A,B in one order or the other. In the reversed-input experiment
they exchange. X,Y are stationary resident masses with total Z each.
The theorem bounds their total variation against circulation. The
experiments change the input law, not the statistical reversal of a
single stationary chain.
-/
namespace ReaderTrade

open Seed Collision
variable {I : Type}

structure Ring (I : Type) where
  sites : List I
  next : I → I
  complete : ∀ i, i ∈ sites
  shift : ∀ f : I → Int, S sites (fun i => f (next i)) = S sites f

variable (g : Ring I)

theorem dual_edge (l r a b c d : Int)
    (direct : c = l-r) (flipped : d = a-b) :
    c*(a+b)-d*(l+r) = 2*(l*b-a*r) := by
  rw [direct,flipped]; renewal_poly

/-- The two input laws give opposite currents of equal magnitude.
Here d is measured in the opposite direction to c. -/
theorem dual_current (A B X Y : I → Int) (n z c d : Int)
    (nz : 0 < n) (mass : 0 < z)
    (weights : ∀ i, A i + B i = n)
    (mx : S g.sites X = z) (my : S g.sites Y = z)
    (direct : ∀ i, c = A i * X i - B (g.next i) * X (g.next i))
    (flipped : ∀ i, d = A (g.next i) * Y (g.next i) - B i * Y i) :
    c = d := by
  have edge : (fun i => c*(A (g.next i)*Y (g.next i) + B i*Y i)
        - d*(A i*X i + B (g.next i)*X (g.next i))) =
      fun i => 2*((A i*X i)*(B i*Y i) -
        (A (g.next i)*X (g.next i))*(B (g.next i)*Y (g.next i))) := by
    funext i
    rw [dual_edge _ _ _ _ _ _ (direct i) (flipped i)]
    have h : A (g.next i)*Y (g.next i)*(B (g.next i)*X (g.next i)) =
        A (g.next i)*X (g.next i)*(B (g.next i)*Y (g.next i)) := by ac_rfl
    rw [h]
  have t := congrArg (S g.sites) edge
  rw [sum_sub,sum_mul,sum_add,g.shift (fun i => A i*Y i),
    sum_mul,sum_add,g.shift (fun i => B i*X i),
    sum_mul,sum_sub,g.shift (fun i => A i*X i*(B i*Y i))] at t
  have eq (F : I → Int) :
      S g.sites (fun i => A i*F i) + S g.sites (fun i => B i*F i) =
        n * S g.sites F := by
    rw [← sum_add]
    simp only [← Int.add_mul,weights,sum_mul]
  rw [eq Y,eq X,mx,my,Int.sub_self,Int.mul_zero] at t
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.mul_pos nz mass)) (Int.sub_eq_zero.mp t)

theorem minimum {xs : List I} (f : I → Int) (live : xs ≠ []) :
    ∃ i ∈ xs, ∀ j ∈ xs, f i ≤ f j := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : xs = []
    · subst xs; exact ⟨x,by simp,by simp⟩
    obtain ⟨y,hy,h⟩ := ih e
    by_cases b : f x ≤ f y
    · refine ⟨x,by simp,fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl|u
      · exact Int.le_refl _
      · exact Int.le_trans b (h j u)
    · refine ⟨y,List.mem_cons_of_mem x hy,fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl|u
      · omega
      · exact h j u

theorem at_min (a b u v x y c : Int) (l : u ≤ a) (r : b ≤ v) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (small : x ≤ y) (flow : c = u*x - v*y) :
    c ≤ (a-b)*x := by
  have m := Int.mul_le_mul_of_nonneg_right l hx
  have n := Int.mul_le_mul_of_nonneg_right r (show 0 ≤ y by omega)
  have k := Int.mul_le_mul_of_nonneg_left small hb
  rw [Int.sub_mul]; omega

theorem prev (j : I) : ∃ i, g.next i = j := by
  classical
  apply Classical.byContradiction
  intro none
  let f := fun i => if i = j then (1:Int) else 0
  have zero : (fun i => f (g.next i)) = (fun _ => 0) := by
    funext i
    exact ite_eq_right (fun e => none ⟨i,e⟩)
  have s := g.shift f
  rw [zero,sum_const,Int.mul_zero] at s
  have h (xs : List I) (p : j ∈ xs) : 1 ≤ S xs f := by
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      rw [sum_cons]
      have l : 0 ≤ S xs f := by
        have a := sum_le xs (f := fun _ => 0) (g := f) (by intro x _; dsimp only [f]; split <;> omega)
        rw [sum_const,Int.mul_zero] at a
        exact a
      rcases List.mem_cons.mp p with rfl|u
      · simp [f] at l ⊢; omega
      · have m := ih u
        unfold f at *; split <;> omega
  have z := h _ (g.complete j)
  omega

def overlap (xs : List I) (x y : I → Int) := S xs fun i => min (x i) (y i)

/-- With c scaled by (a+b)Z, the inequality says
TV(X/Z,Y/Z) + N c / ((a-b) Z) ≤ 1. -/
theorem floor (A B X Y : I → Int) (a b c : Int) (hb : 0 ≤ b) (ha : b < a)
    (bounds : ∀ i, A i ≤ a ∧ b ≤ B i)
    (xx : ∀ i, 0 ≤ X i) (yy : ∀ i, 0 ≤ Y i)
    (direct : ∀ i, c = A i*X i - B (g.next i)*X (g.next i))
    (flipped : ∀ i, c = A (g.next i)*Y (g.next i) - B i*Y i) :
    (g.sites.length : Int)*c ≤ (a-b)*overlap g.sites X Y := by
  unfold overlap
  rw [← sum_const,← sum_mul]
  apply sum_le
  intro i _
  have live : g.sites ≠ [] := by
    intro e
    have f := g.complete i
    rw [e] at f; contradiction
  have pos : 0 ≤ a-b := by omega
  obtain ⟨u,_,l⟩ := minimum X live
  obtain ⟨v,_,r⟩ := minimum Y live
  obtain ⟨w,e⟩ := prev g v
  have h := at_min _ _ _ _ _ _ _ (bounds u).1 (bounds (g.next u)).2 hb (xx u)
    (l _ (g.complete _)) (direct u)
  have p := flipped w
  rw [e] at p
  have k := at_min _ _ _ _ _ _ _ (bounds v).1 (bounds w).2 hb (yy v)
    (r _ (g.complete _)) p
  have x := Int.mul_le_mul_of_nonneg_left (l i (g.complete i)) pos
  have y := Int.mul_le_mul_of_nonneg_left (r i (g.complete i)) pos
  by_cases m : X i ≤ Y i
  · rw [Int.min_eq_left m]; exact Int.le_trans h x
  · rw [Int.min_eq_right (show Y i ≤ X i by omega)]; exact Int.le_trans k y

end ReaderTrade
