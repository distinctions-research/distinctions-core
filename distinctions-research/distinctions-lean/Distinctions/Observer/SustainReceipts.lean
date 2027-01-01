module

public import Distinctions.Observer.SustainJoint

@[expose] public section

noncomputable section
namespace Distinctions.Observer.Recruit
open Law

namespace MixedSites

variable {I : Type*} [DecidableEq I]

/-- A successful recharge counts as a negative delivery. -/
def sold (s : Population I) (w : Trial I) : ℤ :=
  let (x,y,z,a,c) := w
  if Census.accepts (s.1 y) (s.1 z) (s.1 x) a c then (if c then 1 else -1) else 0

omit [DecidableEq I] in
theorem receipt (s : Population I) (w : Trial I) : cash s w = 3 * sold s w - 1 := by
  rcases w with ⟨x,y,z,a,c⟩
  cases c <;> simp only [cash,sold,Census.payment] <;> split <;> norm_num

def deliveries : List (Trial I) → Population I → ℤ
  | [], _ => 0
  | w :: ws, s => sold s w + deliveries ws (change s w)

def close (C : ℤ) : List (Trial I) → Population I → ℤ → ℤ
  | [], _, z => z
  | w :: ws, s, z => close C ws (change s w) (min C (z + cash s w))

theorem receipts (C : ℤ) (ws : List (Trial I)) (s : Population I) (z : ℤ) :
    close C ws s z + ws.length ≤ z + 3 * deliveries ws s := by
  induction ws generalizing s z with
  | nil => simp [close,deliveries]
  | cons w ws ih =>
    rw [close,deliveries,List.length_cons]
    have m := ih (change s w) (min C (z+cash s w))
    rw [receipt] at m ⊢
    omega

theorem produced {C z : ℤ} (ws : List (Trial I)) (s : Population I)
    (h : z ≤ C) (paid : 0 ≤ close C ws s z) :
    (ws.length:ℤ) - C ≤ 3 * deliveries ws s := by
  have := receipts C ws s z
  omega

end MixedSites
end Distinctions.Observer.Recruit
