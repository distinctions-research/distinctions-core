module

public import Distinctions.Memory.ClosedControls

@[expose] public section

/-!
# Reversible controls inherited from closed channel sets

The forward and backward coordinates are in the available channel set
and compose to the identity in both orders. These four closed conditions
already express the entire coordinate image. In particular one may start
from the physical channel monoid instead of postulating closedness of
the reversible controls separately.
-/

noncomputable section
namespace Distinctions.Memory.ClosedControls
open Set Branch
variable {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]

def reversible (S : Set (Op J)) {H : Body J} (g : Gate H) : Prop :=
  (Reader.point g).1 ∈ S ∧ (Reader.point g).2 ∈ S

variable (H : Body J) (S : Set (Op J)) (hv : ∀ a ∈ S, ∀ z ∈ H.K, a z ∈ H.K)
include hv

theorem image_reversible :
    Reader.point '' {g : Gate H | reversible S g} =
    (S ×ˢ S) ∩ ({p : Op J × Op J | p.1 * p.2 = 1} ∩ {p | p.2 * p.1 = 1}) := by
  ext p
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨hg,ContinuousLinearMap.ext fun x => g.U.apply_symm_apply x,
      ContinuousLinearMap.ext fun x => g.U.symm_apply_apply x⟩
  · rintro ⟨⟨ha,hb⟩,h₁,h₂⟩
    let g : Gate H :=
      { U := { p.1.toLinearMap with
                invFun := p.2
                left_inv := fun x => DFunLike.congr_fun (show p.2*p.1 = 1 from h₂) x
                right_inv := fun x => DFunLike.congr_fun (show p.1*p.2 = 1 from h₁) x }
        fwd := hv _ ha _
        back := hv _ hb _ }
    exact ⟨g,⟨ha,hb⟩,rfl⟩

theorem closed_reversible (hc : IsClosed S) :
    IsClosed (Reader.point '' {g : Gate H | reversible S g}) := by
  rw [image_reversible H S hv]
  exact (hc.prod hc).inter ((isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).inter
    (isClosed_eq (continuous_snd.mul continuous_fst) continuous_const))

/-- Any closed monoid of physically allowed channels supplies a closed
family of reversible controls by requiring the inverse channel as well. -/
def ofChannels (hc : IsClosed S) (h₁ : (1 : Op J) ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) : ClosedControls H where
  allowed := reversible S
  unit := ⟨h₁,h₁⟩
  inverse := fun _ h => ⟨h.2,h.1⟩
  compose := fun _ _ ha hb => ⟨hm _ ha.1 _ hb.1,hm _ hb.2 _ ha.2⟩
  closed := closed_reversible H S hv hc

end Distinctions.Memory.ClosedControls
