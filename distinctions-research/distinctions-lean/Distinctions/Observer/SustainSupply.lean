module

public import Distinctions.Observer.SustainReceipts

@[expose] public section

noncomputable section
namespace Distinctions.Observer.Recruit
open Law

/-! A second ledger counts actual charged bits. A charge that powers a
job cannot also be returned intact to the source. -/

def unitCharge (b : Bool) : ℤ := if b then 1 else 0

theorem fuel_debit (y z : Reader) (h : Pilot) (c : Cell) :
    tariff c.2.2 (step y z h c).2.2 +
      3 * unitCharge (step y z h c).2.2 = 3 * unitCharge c.2.2 - 1 := by
  generalize (step y z h c).2.2 = b
  cases b <;> cases hc : c.2.2 <;> norm_num [tariff,unitCharge]

/-- At any step select a charged or spent bit from a finite stock.
The bin can be rearranged freely. Only net incoming charge is priced.
The new reader, tests and other parts of the state can depend on the past. -/
structure Encounter where
  y : Reader
  z : Reader
  h : Pilot
  c : Cell
  imported : ℤ

def Encounter.out (a : Encounter) := (step a.y a.z a.h a.c).2.2
def Encounter.due (a : Encounter) := tariff a.c.2.2 a.out
def Encounter.drain (a : Encounter) := unitCharge a.c.2.2 - unitCharge a.out

inductive Run (C : ℤ) : ℤ → ℤ → List Encounter → ℤ → ℤ → Prop where
  | done (z f : ℤ) : Run C z f [] z f
  | more {z f z' f' : ℤ} {ws : List Encounter} (a : Encounter)
      (next : Run C (min C (z+a.due)) (f-a.drain+a.imported) ws z' f') :
      Run C z f (a::ws) z' f'

variable {C z f z' f' : ℤ} {ws : List Encounter}

theorem combined_budget (r : Run C z f ws z' f') :
    z' + 3*f' + ws.length ≤ z + 3*f + 3*(ws.map Encounter.imported).sum := by
  induction r with
  | done => simp
  | more a _ ih =>
    have t : a.due - 3*a.drain = -1 := by
      unfold Encounter.due Encounter.drain Encounter.out
      linarith only [fuel_debit a.y a.z a.h a.c]
    rw [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem recycled (r : Run C z f ws z' f') (paid : 0 ≤ z') (left : 0 ≤ f')
    (closed : (ws.map Encounter.imported).sum ≤ 0) :
    (ws.length:ℤ) ≤ z + 3*f := by
  have := combined_budget r
  omega

theorem replenish (r : Run C z f ws z' f') (paid : z ≤ z') (left : f ≤ f') :
    (ws.length:ℤ) ≤ 3*(ws.map Encounter.imported).sum := by
  have := combined_budget r
  omega


/-- Every current masked reading has one preimage, whatever the signs.
Under uniform pilots the raw reports therefore give no test of alignment. -/
def mask (y z a : Bool) : Pilot ≃ Pilot where
  toFun := readings y z a
  invFun := readings y z a
  left_inv := by rintro ⟨i,j,k⟩; simp [readings]
  right_inv := by rintro ⟨i,j,k⟩; simp [readings]

theorem same_reports (y z a u v b : Bool) (r : Pilot → ℝ) :
    ∑ h, r (readings y z a h) = ∑ h, r (readings u v b h) :=
  ((mask y z a).sum_comp r).trans ((mask u v b).sum_comp r).symm

theorem different_sales : ∀ h : Pilot,
    hit true true true h = true ∧
    hit true false true (readings true false true (readings true true true h)) = false ∧
    readings true true true h =
      readings true false true (readings true false true (readings true true true h)) := by
  decide

end Distinctions.Observer.Recruit
