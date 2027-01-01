module

public import Distinctions.Observer.FormationRead

@[expose] public section

/-!
# Separating the two spin sectors of the swap test

Vectorizing the symmetric projection gives a triplet vector with
squared norm three. The antisymmetric projection has rank one on a
single body, so its vectorization is a product across the bodies.
The rank-one effect of that product survives partial transpose.
-/

noncomputable section
namespace Distinctions.Observer.FormationExchange

open SeparatedRead

def triplet (p : Index) : ℂ :=
  (2:ℂ)⁻¹ * ((if p.1 = p.2 then 1 else 0) + (if p.1 = p.2.swap then 1 else 0))

def ray (v : Index → ℂ) : Op := Matrix.of fun i j => v i * star (v j)

theorem triplet_norm : star triplet ⬝ᵥ triplet = 3 := by
  simp only [dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,Pi.star_apply]
  norm_num [triplet]

private def oddPair (p : Index) : ℂ := (2:ℂ)⁻¹ * (diagonalPair p - reversePair p)

private def wedgeSign (a : Arm) : ℂ :=
  if a = (false,true) then 1 else if a = (true,false) then -1 else 0

private theorem factor (p : Index) :
    oddPair p = (2:ℂ)⁻¹ * (wedgeSign p.1 * wedgeSign p.2) := by
  rcases p with ⟨⟨_|_,_|_⟩,⟨_|_,_|_⟩⟩ <;>
    norm_num [oddPair,diagonalPair,reversePair,wedgeSign]

private theorem real_sign (a : Arm) : star (wedgeSign a) = wedgeSign a := by
  rcases a with ⟨_|_,_|_⟩ <;> simp [wedgeSign]

theorem split_swap : ∃ u : Index → ℂ,
    W + A*B*W = (2:ℂ) • (pt (ray triplet) + ray u) := by
  have fix : pt (ray oddPair) = ray oddPair := by
    ext i j
    simp only [pt,ray,Matrix.of_apply,factor,star_mul,star_inv₀,star_ofNat,real_sign]
    ring
  refine ⟨oddPair,?_⟩
  suffices pt (W + A*B*W) = pt ((2:ℂ) • (pt (ray triplet) + ray oddPair)) from
    (congrArg pt this : W + A*B*W = _)
  ext i j
  change pt W i j + pt (A*B*W) i j = 2 * (ray triplet i j + pt (ray oddPair) i j)
  rw [turn_swap,turn_cross,fix]
  have h (p : Index) : triplet p = (2:ℂ)⁻¹ * (diagonalPair p + reversePair p) := rfl
  simp only [ray,Matrix.of_apply,h,oddPair,star_mul,star_add,star_sub,star_inv₀,star_ofNat]
  ring

end Distinctions.Observer.FormationExchange
