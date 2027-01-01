module

public import Distinctions.Observer.WitnessMergeShield
public import Distinctions.Observer.WitnessMergeToll
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# A three-date floor for seven letters

Count pairs of a block and a launch with at least one public discrepancy
inside the block over three consecutive dates. The conclusion holds for
any number of blocks. It uses neither typicality nor a limiting distribution.
-/

noncomputable section
namespace Distinctions.Observer.WitnessMerge.Shield

open Real Finset Seven

variable {I : Type} {b : ℕ}

theorem quiet_count [DecidablePred quiet] :
    (∑ z : Cell, if quiet z then (1:ℝ) else 0) = 4 := by
  have h : #{z : Cell | z.1 = 0 ∧ delta z.2 = 0} = 4 := by decide
  rw [sum_boole]
  have e : univ.filter (fun z : Cell => quiet z) =
      univ.filter (fun z : Cell => z.1 = 0 ∧ delta z.2 = 0) := by
    ext z; simp [quiet]
  rw [e,h]; norm_num

theorem clear_count (b : ℕ) [DecidablePred (@clear b)] :
    (∑ z : Block b, if clear z then (1:ℝ) else 0) = Fintype.card (Input b) := by
  classical
  let v (z : Cell) := if quiet z then (1:ℝ) else 0
  have e (z : Block b) : (if clear z then (1:ℝ) else 0) = ∏ j, v (z j) := by
    by_cases h : clear z
    · rw [if_pos h]
      exact (prod_eq_one fun j _ => if_pos (h j)).symm
    rw [if_neg h]
    have ht : ∃ j, ¬ quiet (z j) := not_forall.mp h
    obtain ⟨j,hj⟩ := ht
    exact (prod_eq_zero (mem_univ j) (if_neg hj : v (z j) = 0)).symm
  simp_rw [e]
  rw [← Fintype.prod_sum (fun (_ : Fin b) (z : Cell) => v z)]
  have eq : ∑ z, v z = 4 := quiet_count
  simp [eq,Input,Color,Fintype.card_fun]

variable [Fintype I] [DecidableEq I] (L : Law I b)

open scoped Classical in
def losses (n : ℕ) : ℝ :=
  ∑ i, ∑ x, if exposed L n x i then (1:ℝ) else 0

open scoped Classical in
def handoffs (n : ℕ) : ℝ :=
  ∑ i, ∑ x, if spilled L (n+1) x i then (1:ℝ) else 0

open scoped Classical in
def bill (n : ℕ) (x : I → Input b) (i : I) : ℝ :=
  (if exposed L n x i then (1:ℝ) else 0) + (if spilled L (n+1) x i then 1 else 0)

/-- The preparation penalty is the relative entropy in nats against a
uniform launch, scaled by the number of possible launches. Densities may
be arbitrarily correlated and may vanish on some inputs. -/
theorem preparation (n : ℕ) (p : (I → Input b) → ℝ) (pn : ∀ x, 0 ≤ p x)
    (total : ∑ x, p x = Fintype.card (I → Input b)) :
    (Fintype.card I : ℝ) * Fintype.card (I → Input b) ≤
      6 * 4^b * (Price.cost p + log (2 * 28^b) * ∑ x, p x * ∑ i, bill L n x i) := by
  classical
  let pay (x : I → Input b) (i : I) :=
    (if exposed L n x i then (1:ℝ) else 0) + (if spilled L (n+1) x i then 1 else 0)
  have nn (x : I → Input b) (i : I) : 0 ≤ pay x i := by
    unfold pay; split <;> split <;> norm_num
  have charged {x : I → Input b} {i : I} (p : exposed L n x i ∨ spilled L (n+1) x i) :
      1 ≤ pay x i := by
    unfold pay
    rcases p with h|h
    · rw [if_pos h]; split <;> norm_num
    · rw [if_pos h]; split <;> norm_num
  have bad (x : I → Input b) (i : I) (h : ¬ clear (run L (n+2) x i)) : 1 ≤ pay x i :=
    charged (Or.inl (Classical.byContradiction fun e => h (silent L n x i e).2))
  have due (i : I) : Price.Toll (run L (n+2)) clear pay i := by
    rcases alternative L i with h|⟨z,hz,h⟩
    · exact Or.inl ⟨isolated L, fun x e => charged (h n x e)⟩
    · exact Or.inr ⟨z,hz,fun x e => charged (Or.inl (h n x e))⟩
  have val := Price.price (run L (n+2)) (distinct L _) clear pay (clear_count b) nn bad due p pn total
  have input : (Fintype.card (Input b) : ℝ) = 4^b := by
    simp [Input,Color,Fintype.card_fun]
  have block : (Fintype.card (Block b) : ℝ) = 28^b := by
    simp [Block,Cell,Color,Letter,Fintype.card_fun,Fintype.card_prod]
  rw [input,block] at val
  have h := mul_le_mul_of_nonneg_left val (show 0 ≤ (2:ℝ)*4^b by positivity)
  have eq : (2:ℝ)*4^b*(1/2/4^b) = 1 := by field_simp
  have aux (x y : ℝ) : (2:ℝ)*4^b * (x * (y * (1/2/4^b))) = y*x := by
    calc
      _ = (y*x) * ((2:ℝ)*4^b*(1/2/4^b)) := by ring
      _ = _ := by rw [eq,mul_one]
  rw [aux] at h
  apply h.trans
  change _ ≤ 6 * 4^b * (Price.cost p + log (2 * 28^b) * ∑ x, p x * ∑ i, pay x i)
  exact le_of_eq (by ring)

/-- A low loss forces some sites that began in agreement to have become
publicly active in blocks that began with just one isolated discrepancy.
The observation window is any three consecutive dates. -/
theorem takeover (n : ℕ) :
    (Fintype.card I : ℝ) * Fintype.card (I → Input b) ≤
      6 * 4^b * log (2 * 28^b) * (losses L n + handoffs L n) := by
  classical
  have h := preparation L n (fun _ => 1) (fun _ => zero_le_one) (by simp)
  have e : (∑ x, ∑ i, bill L n x i) = losses L n + handoffs L n := by
    rw [sum_comm]
    simp only [bill,sum_add_distrib,losses,handoffs]
  simpa only [Price.cost, log_one, mul_zero, sum_const_zero, one_mul, zero_add, e, mul_assoc]
    using h

/-- Under permanent protection the fraction of block and launch pairs
with some public discrepancy is at least 1 / (6 · 4^b · log (2 · 28^b)).
No spatial uniformity or independence of the output words is needed. -/
theorem three_dates (shield : Protected L) (n : ℕ) :
    (Fintype.card I : ℝ) * Fintype.card (I → Input b) ≤
      6 * 4^b * log (2 * 28^b) * losses L n := by
  have none : handoffs L n = 0 := by simp [handoffs,protected_never L shield]
  simpa only [none, add_zero] using takeover L n

end Distinctions.Observer.WitnessMerge.Shield
