module

public import Distinctions.Observer.WitnessBalance
public import Distinctions.Observer.WitnessService

@[expose] public section

/-!
# Four retained questions suffice

No survival assumption is made on the complementary axes. If both volume
signs occur, equalizing their prior weights leaves two preparations whose
listed data agree. The four-axis word still distinguishes them perfectly.
-/
namespace Distinctions.Observer.Witness.Pair
open Matrix
noncomputable section
variable {n ι κ : Type} [Fintype n] [DecidableEq n]
variable (F : Pair ι κ n) {i a c : ι} {b j d : κ} {T : Channel n}

theorem tilted {W S : Mat n} (sharp : Sharp W) (fixed : T.Q W = W)
    (tr : S.trace = 2) (pos : PosSemidef (S * (1+W))) (neg : PosSemidef (S * (1+ -W)))
    (zero : ∀ Y, F.model.Span Y → (S*W*Y).trace = 0) : F.Hidden T := by
  have sw := zero 1 .one
  rw [mul_one] at sw
  have a : (S*(1+W)).trace = 2 := by rw [mul_add,mul_one,trace_add,tr,sw,add_zero]
  have b : (S*(1+ -W)).trace = 2 := by
    rw [mul_add,mul_one,mul_neg,trace_add,trace_neg,tr,sw,neg_zero,add_zero]
  have u := normalized pos (fun e => by rw [e,trace_zero] at a; norm_num at a)
  have v := normalized neg (fun e => by rw [e,trace_zero] at b; norm_num at b)
  refine ⟨_,_,W,u,v,?_,sharp,fixed,?_,?_⟩
  · intro Y h
    simp only [normState, Matrix.smul_mul, trace_smul, a, b]
    rw [mul_add, mul_one, add_mul, trace_add, zero _ h,
      mul_add, mul_one, mul_neg, add_mul, neg_mul, trace_add, trace_neg, zero _ h, neg_zero]
  · have e : (1+W)*W = 1+W := by rw [add_mul, one_mul, sharp.sq, add_comm]
    rw [normState, Matrix.smul_mul, mul_assoc, e]
    exact u.2
  · have e : (1+ -W)*W = -(1+ -W) := by
      rw [add_mul, one_mul, neg_mul, sharp.sq]; abel
    rw [normState, Matrix.smul_mul, mul_assoc, e, mul_neg, smul_neg, trace_neg]
    exact congrArg Neg.neg v.2

theorem two_sectors (p : Third i a c) (q : Third b j d)
    (w : Sharp (F.model.W i a b j)) (fixed : T.Q (F.model.W i a b j) = F.model.W i a b j)
    (yes : F.volume i a c b j d ≠ 1) (no : F.volume i a c b j d ≠ -1) : F.Hidden T := by
  let C := F.volume i a c b j d
  have e : Com (F.G c * F.L d) (F.model.W i a b j) := by
    rw [← F.reorder]
    exact F.model.com_com (F.crosses p.2.1.symm q.2.1.symm)
      (F.crosses p.2.2.1.symm q.2.2.1.symm)
  have sc : Sharp C := w.product (F.sharp_cross c d) (Eq.symm e)
  have comm : Com C (F.model.W i a b j) :=
    Eq.symm (F.model.com_com rfl (Eq.symm e))
  obtain ⟨t,h⟩ := balance_trace sc yes no
  refine F.tilted w fixed t (balance_pos sc w comm yes no)
    (balance_pos sc w.neg ?_ yes no) ?_
  · unfold Com at *
    rw [mul_neg, neg_mul, comm]
  · exact F.orthogonal p q _ (fun t => balance_comm (central F.model p b j d t))
      (fun u => balance_comm (F.central_right q i a c u)) h

theorem forced_word [Nonempty n] (p : i ≠ a) (q : b ≠ j)
    (w : Sharp (F.model.W i a b j)) (fixed : T.Q (F.model.W i a b j) = F.model.W i a b j)
    (closed : ¬ F.Hidden T) :
    ∃ c d, Third i a c ∧ Third b j d ∧
      (F.volume i a c b j d = 1 ∨ F.volume i a c b j d = -1) := by
  have relevant : ∃ Y, F.model.Span Y ∧ (F.model.W i a b j * Y).trace ≠ 0 := by
    by_contra! h
    exact closed (F.from_empty w fixed h)
  obtain ⟨_,span,pair⟩ := relevant
  obtain ⟨c,d,nz⟩ := F.model.mixed_term p q span pair
  obtain ⟨x,y⟩ := F.model.mixed_axes p q nz
  refine ⟨c,d,x,y,?_⟩
  by_contra! bad
  exact closed (F.two_sectors x y w fixed bad.1 bad.2)

variable {X : Type} [MetricSpace X] [CompactSpace X] {ρ : X → Mat n} {step : X → X}

/-- The ban on hidden perfection still tests the entire list. Only the
four named singles enter the survival hypothesis. -/
theorem four_questions [Nonempty n] (E : Experiment ρ step)
    (p : i ≠ a) (q : b ≠ j)
    (gi : survives ρ step (F.G i)) (ga : survives ρ step (F.G a))
    (lb : survives ρ step (F.L b)) (lj : survives ρ step (F.L j))
    (closed : ¬ F.Omission ρ step) :
    ∃ c d, Third i a c ∧ Third b j d ∧
      (F.volume i a c b j d = 1 ∨ F.volume i a c b j d = -1) := by
  obtain ⟨R⟩ := Core.exists_return E.step
  obtain ⟨U,s,u⟩ := Dual.adjoint ρ E.full E.valid (Dual.recurrent ρ R E.continuous E.linear)
  have fix := keeps_one E R U s u
  have fixed : U.Q (F.model.W i a b j) = F.model.W i a b j := by
    rw [← F.reorder]
    exact U.preserve (F.sharp_cross i b) (F.sharp_cross a j) (F.crosses p q)
      (U.preserve (F.g i) (F.l b) (F.gl i b) (fix _ (F.g i) gi) (fix _ (F.l b) lb))
      (U.preserve (F.g a) (F.l j) (F.gl a j) (fix _ (F.g a) ga) (fix _ (F.l j) lj))
  have w : Sharp (F.model.W i a b j) := by
    rw [← F.reorder]
    exact (F.sharp_cross i b).product (F.sharp_cross a j) (F.crosses p q)
  exact F.forced_word p q w fixed (fun h => closed (F.permanent_bit E R U u h))

end
end Distinctions.Observer.Witness.Pair
