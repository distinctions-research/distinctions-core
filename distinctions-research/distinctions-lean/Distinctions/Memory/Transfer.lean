module

public import Distinctions.Memory.States

@[expose] public section

/-! # Two calibrated answers transfer every state (What a Memory Must Do §36)

The forward and inverse local maps are actual circuits: prepare a blank,
run the indicated reversible gate, then discard one port.
-/
noncomputable section
namespace Distinctions.Memory

variable {V J : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup J] [Module ℝ J]
  {K : Body V} {H : Body J}

/-- A reversible transformation preserving the normalized base in both directions. -/
structure Gate (H : Body J) where
  U : J ≃ₗ[ℝ] J
  fwd : ∀ {z}, z ∈ H.K → U z ∈ H.K
  back : ∀ {z}, z ∈ H.K → U.symm z ∈ H.K

namespace Gate
variable (C W : Gate H)

def undoAfter : Gate H where
  U := C.U.trans W.U.symm
  fwd := fun hz => W.back (C.fwd hz)
  back := fun hz => C.back (W.fwd hz)

theorem pure {z : J} (hz : H.Pure z) : H.Pure (C.U z) := by
  refine ⟨C.fwd hz.1,?_⟩
  intro x y p hx hy hp hq he
  have h := congrArg C.U.symm he
  simp only [mix,map_add,map_smul,C.U.symm_apply_apply] at h
  obtain ⟨hl,hr⟩ := hz.2 (C.back hx) (C.back hy) hp hq h
  exact ⟨by rw [← hl,C.U.apply_symm_apply],by rw [← hr,C.U.apply_symm_apply]⟩

end Gate

namespace Pair
variable (D : Pair K H) (U : Gate H)

def forward (b : V) := D.right ∘ₗ U.U.toLinearMap ∘ₗ D.prod.flip b
def backward (b : V) := D.left ∘ₗ U.U.symm.toLinearMap ∘ₗ D.prod b
def returned (b : V) := D.right ∘ₗ U.U.symm.toLinearMap ∘ₗ D.prod b

variable {b x y r s : V}

theorem forward_mem (hb : b ∈ K.K) (hx : x ∈ K.K) :
    D.forward U b x ∈ K.K := D.right_mem (U.fwd (D.valid hx hb))

theorem backward_mem (hb : b ∈ K.K) (hy : y ∈ K.K) :
    D.backward U b y ∈ K.K := D.left_mem (U.back (D.valid hb hy))

theorem transfer_back (hb : K.Pure b)
    {p : ℝ} (hm : K.Full (mix p r s))
    (h₀ : D.returned U b r = b) (h₁ : D.returned U b s = b)
    (hy : y ∈ K.K) :
    U.U.symm (D.prod b y) = D.prod (D.backward U b y) b := by
  have hv (z) (hz : z ∈ K.K) : D.returned U b z ∈ K.K :=
    D.right_mem (U.back (D.valid hb.1 hz))
  have he : D.returned U b (mix p r s) = b := by rw [map_mix,h₀,h₁,mix_self]
  have ha := (hm.constant _ hv (by rw [he]; exact hb) hy).trans he
  change D.right (U.U.symm (D.prod b y)) = b at ha
  have hp : K.Pure (D.right (U.U.symm (D.prod b y))) := by rw [ha]; exact hb
  exact (D.factor (U.back (D.valid hb.1 hy)) hp).trans (by rw [ha]; rfl)

variable [FiniteDimensional ℝ V]

/-- A right inverse between the two copies of the unnormalized span
is also a left inverse. The output identity holds on the entire span. -/
theorem transfer (hb : K.Pure b)
    (hback : ∀ z ∈ K.K, U.U.symm (D.prod b z) = D.prod (D.backward U b z) b) :
    D.forward U b ∘ₗ D.backward U b = LinearMap.id ∧
    D.backward U b ∘ₗ D.forward U b = LinearMap.id ∧
    ∀ z, U.U (D.prod z b) = D.prod b (D.forward U b z) := by
  have hf (y : V) (hy : y ∈ K.K) : U.U (D.prod (D.backward U b y) b) = D.prod b y := by
    rw [← hback _ hy,U.U.apply_symm_apply]
  have ht : D.forward U b ∘ₗ D.backward U b = LinearMap.id := by
    apply LinearMap.ext_on K.spans
    intro y hy
    change D.right (U.U (D.prod (D.backward U b y) b)) = y
    rw [hf y hy,D.snd hb.1 hy]
  have hs := LinearMap.comp_eq_id_comm.mp ht
  refine ⟨ht,hs,?_⟩
  have he : U.U.toLinearMap ∘ₗ D.prod.flip b = D.prod b ∘ₗ D.forward U b := by
    apply LinearMap.ext_on K.spans
    intro z hz
    have hh := hf _ (D.forward_mem U hb.1 hz)
    rw [show D.backward U b (D.forward U b z) = z from LinearMap.congr_fun hs z] at hh
    exact hh
  exact fun z => LinearMap.congr_fun he z

/-- Theorem 6. Only the two calibration equations are required of C and W.
The common outputs need not be products. -/
theorem two_answers (C W : Gate H) (hb : K.Pure b) (hx : x ∈ K.K) (hy : y ∈ K.K)
    {p : ℝ} (hm : K.Full (mix p r s))
    (h₀ : C.U (D.prod x b) = W.U (D.prod b r))
    (h₁ : C.U (D.prod y b) = W.U (D.prod b s)) :
    let G := C.undoAfter W
    D.forward G b ∘ₗ D.backward G b = LinearMap.id ∧
    D.backward G b ∘ₗ D.forward G b = LinearMap.id ∧
    ∀ z, G.U (D.prod z b) = D.prod b (D.forward G b z) := by
  let G := C.undoAfter W
  apply D.transfer G hb
  intro z hz
  apply D.transfer_back G hb hm _ _ hz
  · change D.right (C.U.symm (W.U (D.prod b r))) = b
    rw [← h₀,C.U.symm_apply_apply,D.snd hx hb.1]
  · change D.right (C.U.symm (W.U (D.prod b s))) = b
    rw [← h₁,C.U.symm_apply_apply,D.snd hy hb.1]

end Pair
end Distinctions.Memory
