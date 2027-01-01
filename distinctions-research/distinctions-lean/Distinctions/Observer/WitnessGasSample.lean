module

public import Distinctions.Observer.WitnessGasCount

@[expose] public section

/-!
# Opposing assignments and the sample count

Count successes inside the original traffic ensemble. Supplying a name
for the remaining coordinates is an explicit finite substitute for a
uniformity assertion. The mixed-lift estimate is a separate hypothesis.
-/
namespace Distinctions.Observer.WitnessGas.Echo.Line.Count

local infixl:65 " ⊞ " => plus

def residual (d w : World) (x : Int) (t : Nat) :=
  missing d w x t ⊞ earlier d w x t

def pair (d : World) (a x : Int) (p : Bool) (t : Nat) :=
  (residual d (plan d a p (!p)) x t, residual d (plan d a p (!p)) (x+1) t)

theorem aligned_zero (d : World) (a x : Int) (p q : Bool) (t : Nat) (h : 2 ≤ t) :
    if shade a p q (x+t) then earlier d (plan d a p q) x t = z
    else missing d (plan d a p q) x t = z := by
  split
  next e =>
    unfold earlier plan
    rw [show shade a p q (x + ↑(t-2:Nat)) = shade a p q (x+t) by
      unfold shade; rw [show (x+↑(t-2:Nat)-a)%2 = (x+↑t-a)%2 by omega], e, same]
    change d (t-2+2) x = d t x
    rw [Nat.sub_add_cancel h]
  next e =>
    unfold missing plan
    rw [Bool.not_eq_true _ |>.mp e,same]
    rfl

theorem allowed_at {d : World} {a x : Int} {p : Bool} {t n : Nat}
    (h : Compatible d (plan d a p (!p)) x n) (lo : 4 ≤ t) (hi : t ≤ 2*n) :
    pair d a x p t ∈ legal := by
  have l := aligned_zero d a x p (!p) t (by omega)
  have r := aligned_zero d a (x+1) p (!p) t (by omega)
  have opposite : shade a p (!p) (x+1+t) = !shade a p (!p) (x+t) := by
    unfold shade
    split <;> split <;> first | omega | simp_all only [Bool.not_not]
  rw [opposite] at r
  have zz : z ⊞ z = z := rfl
  rw [legal, Finset.mem_filter]
  refine ⟨Finset.mem_univ _,?_⟩
  dsimp only [pair, residual]
  cases e : shade a p (!p) (x+t) <;> simp only [e, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte] at l r
  · rcases h t lo hi with w|w
    · right; rw [← w,l,r,zz]
    · left; rw [w,l,r,zz]
  · rcases h t lo hi with w|w
    · left; rw [w,l,r,zz]
    · right; rw [← w,l,r,zz]

variable {Ω : Type} [Fintype Ω] {d : Ω → World} {a b x : Int} {n k j : Nat}

/-- The paired differences and an outside label identify the traffic. -/
def Other (d : Ω → World) (a x : Int) (n j : Nat) (p : Bool) : Prop :=
  ∃ word : Ω → Fin j, ∀ u v, word u = word v →
    (∀ i : Fin (2*n-3), pair (d u) a x p (i.val+4) = pair (d v) a x p (i.val+4)) → u = v

theorem single {p : Bool} (names : Other d a x n j p) :
    ways (fun ω => Compatible (d ω) (plan (d ω) a p (!p)) x n) ≤ 7^(2*n-3)*j := by
  classical
  obtain ⟨word,hw⟩ := names
  let E := {ω // Compatible (d ω) (plan (d ω) a p (!p)) x n}
  let f (v : E) : (Fin (2*n-3) → ↥legal) × Fin j :=
    (fun i => ⟨pair (d v.val) a x p (i.val+4), allowed_at v.property (by omega) (by omega)⟩,
     word v.val)
  have inj : Function.Injective f := by
    intro u v e
    exact Subtype.ext (hw _ _ (congrArg Prod.snd e) (fun i =>
      congrArg (fun r : (Fin (2*n-3) → ↥legal) × Fin j => (r.1 i).val) e))
  have num := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod, (link_count _).1, Fintype.card_fin] at num
  rw [same_count _]
  exact num

theorem sampled {M mixed : Nat} (hn : 2 ≤ n)
    (len : b+1 = a+M) (lo : a ≤ x) (hi : x+1 ≤ b)
    (marks : ∀ ω t y, WaveAt (d ω) t y) (names : ∀ y, Names d y n k)
    (other : ∀ p, Other d a x n j p)
    (lift_bound : ∀ y, ways (fun ω => ¬ UniformSide n (observed (d ω) y)) ≤ mixed) :
    ways (fun ω => Exception (d ω) a b x n) ≤ M*(mixed + 16*k) + 2*(7^(2*n-3)*j) := by
  apply distributed hn len lo hi marks names lift_bound
  rw [Nat.two_mul]
  refine le_trans (mono ?_) ((union _ _).trans (Nat.add_le_add (single (other false))
    (single (other true))))
  intro ω h
  exact or_iff_not_imp_left.mpr (fun f => Classical.byContradiction (fun g => h ⟨f,g⟩))

/-- Compare the weighted counts by clearing all denominators. -/
theorem scaled {M mixed N bad : Nat}
    (bound : bad ≤ M*(mixed+16*k)+2*(7^(2*n-3)*j))
    (wave_cost : 16*k*4^(2*n-3) = N)
    (pair_cost : j*16^(2*n-3) = N)
    (mix_cost : mixed*4^n ≤ (26*n+72)*N) :
    bad*(4^n*4^(2*n-3)*16^(2*n-3)) ≤
      (M*((26*n+72)*4^(2*n-3) + 4^n)*16^(2*n-3) +
      2*7^(2*n-3)*(4^n*4^(2*n-3)))*N := by
  have prod (x y z : Nat) : x*(y*z) = x*y*z := (Nat.mul_assoc ..).symm
  apply le_trans (Nat.mul_le_mul_right _ bound)
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc M, Nat.add_mul,
    prod mixed, prod mixed]
  calc
    _ ≤ M * ((26*n+72)*N*4^(2*n-3)*16^(2*n-3) + N*4^n*16^(2*n-3)) +
          2*(7^(2*n-3)*j)*(4^n*4^(2*n-3)*16^(2*n-3)) := by
          apply Nat.add_le_add_right
          apply Nat.mul_le_mul_left
          apply Nat.add_le_add
          · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ mix_cost)
          · apply le_of_eq
            rw [← wave_cost]; ac_rfl
    _ = _ := by
      conv => rhs; rw [Nat.mul_add M, Nat.add_mul, Nat.add_mul]
      congr 1
      · rw [Nat.mul_add M]
        congr 1 <;> ac_rfl
      · rw [← pair_cost]; ac_rfl

/-- One million interior sites and ten padding centers. The estimate
counts every sample with any successful misaligned start. -/
theorem million {mixed : Nat} (len : b+1 = a+1000010) (lo : a ≤ x) (hi : x+1 ≤ b)
    (marks : ∀ ω t y, WaveAt (d ω) t y) (names : ∀ y, Names d y 25 k)
    (other : ∀ p, Other d a x 25 j p)
    (lift_bound : ∀ y, ways (fun ω => ¬ UniformSide 25 (observed (d ω) y)) ≤ mixed)
    (wave_cost : 16*k*4^47 = Fintype.card Ω)
    (pair_cost : j*16^47 = Fintype.card Ω)
    (mix_cost : mixed*4^25 ≤ 722*Fintype.card Ω) :
    ways (fun ω => Exception (d ω) a b x 25)*10000000000 ≤ 6413*Fintype.card Ω := by
  let den : Nat := 4^25*4^47*16^47
  let num : Nat := 1000010*(722*4^47+4^25)*16^47+2*7^47*(4^25*4^47)
  have h : ways (fun ω => Exception (d ω) a b x 25)*den ≤ num*Fintype.card Ω :=
    scaled (n := 25) (M := 1000010)
      (sampled (M := 1000010) (by decide) len lo hi marks names other lift_bound)
      wave_cost pair_cost mix_cost
  have small : num*10000000000 ≤ 6413*den := by decide
  apply Nat.le_of_mul_le_mul_right _ (show den > 0 by decide)
  rw [Nat.mul_right_comm, Nat.mul_right_comm 6413]
  exact (Nat.mul_le_mul_right _ h).trans (by
    rw [Nat.mul_right_comm num]
    exact Nat.mul_le_mul_right _ small)

end Distinctions.Observer.WitnessGas.Echo.Line.Count
