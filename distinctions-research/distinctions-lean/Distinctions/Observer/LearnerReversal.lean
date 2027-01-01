module

public import Distinctions.Observer.LearnerHistory
public import Distinctions.Observer.LearnerPaths

@[expose] public section

/-!
# Microscopic reversal with one private bit

The private space doubles. Conjugation in the paired basis swaps the
two copies except at an empty tape, where it fixes both. In particular
it fixes the launch and does not touch any public or exposed label.
The product of this label exchange and the collision is an involution.
-/

noncomputable section
namespace Distinctions.Observer.LearnerGate

open Scheduled
open scoped InnerProductSpace

abbrev Double (n : ℕ) := Bool × Wires n

variable {n : ℕ}

def exchange (v : Double n) : Double n :=
  (if v.2.2.2.2.val = [] then v.1 else !v.1, v.2)

theorem exchange_twice (v : Double n) : exchange (exchange v) = v := by
  rcases v with ⟨b,w⟩
  simp only [exchange]
  split <;> simp

def J (n : ℕ) : Equiv.Perm (Double n) :=
  ⟨exchange,exchange,exchange_twice,exchange_twice⟩

theorem fixed_start (N : ℕ) (x : Bool) (u : Word) :
    J (N+1) (false,x,u,start N) = (false,x,u,start N) := by
  simp [J,exchange,start]

open Classical in
def link (U : Equiv.Perm (Wires n)) : Double n → Double n
  | (false,w) => if room w.2.2 then (true,U w) else (false,w)
  | (true,w) => if room (U.symm w).2.2 then (false,U.symm w) else (true,w)

theorem link_twice (U : Equiv.Perm (Wires n)) (v : Double n) : link U (link U v) = v := by
  rcases v with ⟨_|_,w⟩ <;> rw [link] <;> split <;> simp_all [link]

def reversible (U : Equiv.Perm (Wires n)) : Equiv.Perm (Double n) :=
  (Equiv.mk (link U) (link U) (link_twice U) (link_twice U)).trans (J n)

theorem reverses (U : Equiv.Perm (Wires n)) (v : Double n) :
    J n (reversible U (J n v)) = (reversible U).symm v :=
  exchange_twice _

variable {ds : Program}

/-- On every forward column with space for the next record, the
extra wire stays fixed. This covers the dummy, service and flush. -/
theorem follows (hs : Systematic ds) (w : Wires n) (h : room w.2.2) :
    reversible (gate hs n) (false,w) = (false,gate hs n w) := by
  rcases w with ⟨x,u,a⟩
  change exchange (link _ (false,x,u,a)) = _
  rw [link, if_pos h, gate_apply hs a h]
  simp [exchange,send,next,save]

theorem follows_boot (hs : Systematic ds) (hc : Clean ds) (N : ℕ) (x : Bool) :
    reversible (gate hs (N+1)) (false,x,(false,true),start N) =
      (false,false,send ds (launch N) x) := by
  rw [follows hs (x,(false,true),start N) (Nat.succ_pos N : room (start N)), boot hs hc]

theorem follows_clean (hs : Systematic ds) (hc : Clean ds)
    (a : Address n) (ha : room a) (x w : Bool) :
    reversible (gate hs n) (false,w,send ds a x) =
      (false,x,send ds (save a ha a.1 none) w) := by
  rw [follows hs _ ha, clean hs hc _ ha]

local instance doubleBasis (n : ℕ) : Fintype (Tape n) := Fintype.ofFinite _
local instance doubleEq (n : ℕ) : DecidableEq (Double n) := Classical.typeDecidableEq _

abbrev Waves (n : ℕ) := EuclideanSpace ℂ (Double n)

def run (U : Equiv.Perm (Wires n)) : Waves n ≃ₗᵢ[ℂ] Waves n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (reversible U)

def reverseTime (v : Waves n) : Waves n :=
  (WithLp.equiv 2 (Double n → ℂ)).symm fun i => star (v (J n i))

theorem reverse_involution (v : Waves n) :
    reverseTime (reverseTime v) = v := by
  ext i
  change star (star (v (exchange (exchange i)))) = _
  rw [star_star,exchange_twice]

theorem reverse_antilinear (a : ℂ) (v w : Waves n) :
    reverseTime (a • v + w) = star a • reverseTime v + reverseTime w := by
  ext i
  change star (a * v (J n i) + w (J n i)) =
    star a * star (v (J n i)) + star (w (J n i))
  rw [star_add,star_mul,mul_comm (star _)]

theorem reverse_metric (v w : Waves n) :
    ⟪reverseTime v, reverseTime w⟫_ℂ = star ⟪v,w⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,star_sum]
  refine Fintype.sum_equiv (J n) _ _ fun i => ?_
  change star (w (J n i)) * star (star (v (J n i))) = star (w (J n i) * star (v (J n i)))
  rw [star_mul,mul_comm]

theorem microreversible (U : Equiv.Perm (Wires n)) (v : Waves n) :
    reverseTime (run U (reverseTime v)) = (run U).symm v := by
  rw [run,LinearIsometryEquiv.piLpCongrLeft_symm]
  ext i
  change star (star (v (J n ((reversible U).symm (J n i))))) = v (reversible U i)
  have h := reverses U (J n i)
  change exchange (reversible U (exchange (exchange i))) = _ at h
  rw [exchange_twice] at h
  rw [star_star,← h]
  exact congrArg v (exchange_twice _)

end Distinctions.Observer.LearnerGate
