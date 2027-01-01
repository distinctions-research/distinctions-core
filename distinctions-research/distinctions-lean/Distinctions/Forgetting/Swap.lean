module

public import Distinctions.Forgetting.Films

@[expose] public section

/-!
# Two sharp tests for the finite balance laws

On two bits, a swap hides a full bit and the next swap returns it. A refresh
between the swaps removes it permanently under the same gate. The same laws
test the need for reciprocal support in the fluctuation identity.
-/
noncomputable section
namespace Distinctions.Forgetting.Swap
open FiniteProbInfo Finset

abbrev Pair := Bool × Bool

def start : Law Pair where
  mass x := if x.1 then 1/2 else 0
  nonneg _ := by split <;> norm_num
  total := by norm_num [Fintype.sum_prod_type,Fintype.sum_bool]

def fair : Law Pair where
  mass _ := 1/4
  nonneg _ := by norm_num
  total := by norm_num [Fintype.sum_prod_type,Fintype.sum_bool]

def swap : Equiv.Perm Pair := Equiv.prodComm Bool Bool

theorem live (P : Law Pair) : P.Supported fair := fun _ _ => by norm_num [fair]

theorem closed :
    start.refresh fair Prod.fst (live start) = start ∧
    (start.transport swap).map Prod.fst = fair.map Prod.fst ∧
    (start.transport swap).transport swap = start := by
  refine ⟨?_,?_,rfl⟩
  · ext ⟨x,y⟩
    cases x <;> simp only [Law.refresh,Law.fill,Law.map,sum_filter,Fintype.sum_prod_type,
      Fintype.sum_bool,start,fair] <;> norm_num
  · ext x
    cases x <;> simp only [Law.transport,Law.map,sum_filter,Fintype.sum_prod_type,
      Fintype.sum_bool,start,fair,swap] <;> norm_num [swap]

theorem reset :
    ((start.transport swap).refresh fair Prod.fst (live _)).transport swap = fair := by
  have he := closed.2.1
  have hh : (start.transport swap).refresh fair Prod.fst (live _) =
      fair.refresh fair Prod.fst fair.supported_self := by
    ext i
    simp only [Law.refresh,Law.fill,he]
  rw [hh,Law.refresh_self]
  rfl

theorem bit_returns :
    start.visible fair Prod.fst (live _) = Real.log 2 ∧
    (start.transport swap).visible fair Prod.fst (live _) = 0 ∧
    ((start.transport swap).transport swap).visible fair Prod.fst (live _) = Real.log 2 := by
  have hb : start.visible fair Prod.fst (live _) = Real.log 2 := by
    rw [(start.kl_map_eq_iff fair Prod.fst _).mpr closed.1.symm]
    norm_num [Law.kl,Fintype.sum_prod_type,Fintype.sum_bool,start,fair]
    ring
  exact ⟨hb,(Law.kl_eq_zero_iff _ _ _).mpr closed.2.1,hb⟩

theorem singular : start.mean (fun i => Real.exp (-start.score fair (live _) i)) = 1/2 := by
  rw [Law.fluctuation_support]
  simp only [sum_filter,Fintype.sum_prod_type,Fintype.sum_bool,start,fair]
  norm_num

end Distinctions.Forgetting.Swap
