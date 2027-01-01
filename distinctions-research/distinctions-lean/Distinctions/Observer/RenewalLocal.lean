module

public import Distinctions.Observer.RenewalReverse

@[expose] public section

/-!
# No origin or table of active positions

One output at i uses only indices from i−24 through i+25. The
same function is applied at every site. For a varying exchange
field the translation acts on that field as well.
-/

noncomputable section
namespace Distinctions.Observer.Renewal

def shift (r : ℤ) (x : Line) : Line :=
  (fun i => x.1 (r+i),fun i => x.2 (r+i))

variable {x y : Line} {k i r : ℤ} {c : Cell} {f g : Law}

theorem local_put
    (h : ∀ j, i-24 ≤ j → j ≤ i+25 →
       x.1 j = y.1 (r+j) ∧ x.2 j = y.2 (r+j) ∧ f j = g (r+j)) :
    put f x i = put g y (r+i) := by
  have point := (h i (by omega) (by omega)).2.1
  by_cases a : ∃ w, Inside x i w
  · obtain ⟨⟨l,d⟩,hd⟩ := a
    have b : Reads x l d ∧ l ≤ i ∧ i < l+25 := hd
    have e := (h l (by omega) (by omega)).2
    have he : Inside y (r+i) (r+l,d) := by
      refine ⟨⟨e.1.symm.trans b.1.1,?_⟩,?_,?_⟩
      · intro j hj
        rw [add_assoc,← (h (l+j) (by omega) (by omega)).1]
        exact b.1.2 j hj
      · simp; omega
      · simp; omega
    rw [hd.put_eq,he.put_eq]
    simp only [e.2,point,show r+i-(r+l) = i-l by omega,add_right_inj]
  · have no : ¬ ∃ w, Inside y (r+i) w := by
      rintro ⟨⟨l,d⟩,hd⟩
      have b : Reads y l d ∧ l ≤ r+i ∧ r+i < l+25 := hd
      apply a
      refine ⟨(l-r,d),⟨?_,?_⟩,?_,?_⟩
      · change x.2 (l-r) = d.1
        rw [(h (l-r) (by omega) (by omega)).2.1,show r+(l-r) = l by omega]
        exact b.1.1
      · intro j hj
        change x.1 (l-r+j) = glyph d.2 j
        rw [(h _ (by omega : i-24 ≤ l-r+j) (by omega)).1,
          show r+(l-r+j) = l+j by omega]
        exact b.1.2 j hj
      · simp; omega
      · simp; omega
    rw [put,dif_neg a,put,dif_neg no,point,(h i (by omega) (by omega)).1]

theorem translates (f : Law) (x : Line) (r : ℤ) :
    step (fun i => f (r+i)) (shift r x) = shift r (step f x) := by
  have e (i : ℤ) := local_put (x := shift r x) (f := fun i => f (r+i))
    (g := f) (y := x) (r := r) (i := i) (fun _ _ _ => ⟨rfl,rfl,rfl⟩)
  exact Prod.ext (funext fun i => congrArg Prod.fst (e i))
    (funext fun i => congrArg Prod.snd (e i))

theorem reversible (s : Tape) (x : Line) :
    step (fun k c => pulse (trade (s k) c)) (step (fun k => tick (s k)) x) = x :=
  retreat _ _ (fun k c => by unfold tick; rw [trade_twice _ _,pulse_twice _]) x

end Distinctions.Observer.Renewal
