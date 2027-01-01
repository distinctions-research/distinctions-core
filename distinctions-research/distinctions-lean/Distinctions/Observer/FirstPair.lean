module

public import Distinctions.Observer.FirstOriented

@[expose] public section

/-!
# Comparing two histories without reading their labels

The first-site reset stays fixed. Choosing either ordering of the
logical outputs is harmless because complementing the answer effect
exchanges their costs. Both histories must use the same ordering.
-/

noncomputable section
namespace Distinctions.Observer.FirstRows
open Matrix FirstCorner FirstDecision FirstPacking FiniteMatrixQuantum Real

variable {N i j : ℕ} {U V : ℕ → Write}
    {K : Type} [Fintype K] [DecidableEq K] {X : ℕ → Coeff K}
    {E : ℕ → Op (Word × K)} {e d : ℝ}

theorem Service.trial (h : Service N e X U V E) (hi : Active N i) (hj : Active N j)
    {P Q : Mat} (p : Pᴴ*P = 1 ∧ P*Pᴴ = 1) (q : Qᴴ*Q = 1 ∧ Q*Qᴴ = 1) :
    Trial (Qᴴ*X i) (Pᴴ*X j) (U i * P) (V i * Q) (E i) e := by
  refine ⟨orth (h.left i hi) p.1,orth (h.right i hi) q.1,
    (spin_mass q.2 _).trans (h.normalized i hi),(spin_mass p.2 _).trans (h.normalized j hj),
    h.positive i hi,h.negative i hi,?_,?_⟩
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc _ Q Qᴴ,q.2,Matrix.mul_one]
    exact h.zero i hi
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc _ P Pᴴ,p.2,Matrix.mul_one]
    exact h.second i j hi hj

theorem Service.oriented_pair (h : Service N e X U V E) (hn : 5 ≤ N)
    (o : Oriented N U V d) (hi : Active N i) (hj : Active N j) :
    PairData (X j * (X i)ᴴ).trace (angle N i j) e d := by
  obtain ⟨u,hu,au,bu⟩ := o i hi
  obtain ⟨v,hv,av,bv⟩ := o j hj
  have p := frame_unit hu
  have q := frame_unit hv
  have he : angle N i j = angle N j i := by
    unfold angle
    rw [← neg_sub (phase N i) (phase N j),mul_neg,sin_neg,abs_neg]
  refine ⟨K,_,_,_,_,_,_,_,_,E i,E j,_,swap_unit p.1 q.2,preserve_inner p.2 q.2 _ _,
    h.trial hi hj p q,h.trial hj hi q p,h.frames hn o hi hj hu hv au bv,?_⟩
  rw [he]
  exact h.frames hn o hj hi hv hu av bu

theorem Service.pair (h : Service N e X U V E) (hn : 5 ≤ N)
    (hd : 0 ≤ d) (ht : d ≤ 1/1000) (hd' : d^2 = 224*e)
    (hi : Active N i) (hj : Active N j) :
    PairData (X j * (X i)ᴴ).trace (angle N i j) e d := by
  rcases h.choose hn hd ht hd' with o|o
  · exact h.oriented_pair hn o hi hj
  · exact h.flip.oriented_pair hn o hi hj

end Distinctions.Observer.FirstRows
