module

public import Distinctions.Observer.LearnerLines

@[expose] public section

/-!
# From a gate permutation to quantum collision blocks

An incoming bit selects a column of the permutation. An outgoing bit
selects the corresponding slice after evolution. Reindexing the full
inner product checks the collision identity on arbitrary amplitudes.
-/

noncomputable section
namespace Distinctions.Observer.LearnerBlocks

open LearnerGate CollisionCut
open scoped InnerProductSpace

variable {n : ℕ}

def incoming (x : Bool) (u : Material (PrivateTape n)) (w : Wires n) : ℂ :=
  if w.1 = x then u w.2.1 w.2.2 else 0

def block (W : Equiv.Perm (Wires n)) (x y : Bool) :
    Material (PrivateTape n) →ₗ[ℂ] Material (PrivateTape n) where
  toFun u p := (WithLp.equiv 2 (Address n → ℂ)).symm fun a => incoming x u (W.symm (y,p,a))
  map_add' u v := by
    funext p
    ext a
    change incoming x (u + v) (W.symm (y,p,a)) =
      incoming x u (W.symm (y,p,a)) + incoming x v (W.symm (y,p,a))
    simp only [incoming]
    split <;> simp
  map_smul' r u := by
    funext p
    ext a
    change incoming x (r • u) (W.symm (y,p,a)) = r * incoming x u (W.symm (y,p,a))
    simp only [incoming]
    split <;> simp

def build (W : Equiv.Perm (Wires n)) : Collision (PrivateTape n) where
  U := block W
  columns x z u v := by
    have he := Fintype.sum_equiv W.symm
      (fun w => ⟪incoming x u (W.symm w), incoming z v (W.symm w)⟫_ℂ)
      (fun w => ⟪incoming x u w, incoming z v w⟫_ℂ) (fun _ => rfl)
    refine Eq.trans (Eq.trans ?_ he) ?_
    · simp only [Wires,PiLp.inner_apply,Fintype.sum_prod_type]
      rfl
    · cases x <;> cases z <;> simp [Wires,incoming,PiLp.inner_apply,Fintype.sum_bool,Fintype.sum_prod_type]

theorem act (W : Equiv.Perm (Wires n)) (x y : Bool) (p : Scheduled.Word) (a : Address n) :
    (build W).U x y (basis p a) =
      if y = (W (x,p,a)).1 then basis (W (x,p,a)).2.1 (W (x,p,a)).2.2 else 0 := by
  classical
  funext q
  ext b
  have h (w : Wires n) : incoming x (basis p a) w = if w = (x,p,a) then 1 else 0 := by
    rcases w with ⟨t,r,c⟩
    by_cases ht : t = x <;> by_cases hr : r = p <;>
      simp [incoming,basis,ht,hr,EuclideanSpace.single_apply,eq_comm (a := a) (b := c)]
  change incoming x (basis p a) (W.symm (y,q,b)) = _
  simp only [h,Equiv.symm_apply_eq]
  generalize W (x,p,a) = w
  rcases w with ⟨t,r,c⟩
  by_cases ht : y = t <;> by_cases hr : q = r <;>
    simp [basis,ht,hr,EuclideanSpace.single_apply,eq_comm (a := c) (b := b)]

theorem realizes (W : Equiv.Perm (Wires n)) : Implements W (build W) := act W

end Distinctions.Observer.LearnerBlocks
