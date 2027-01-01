module

public import Distinctions.Probe.Modes

@[expose] public section

/-! # Removing real factors from the response recurrence -/
noncomputable section
namespace Distinctions.Probe.Modes
open Set
variable {f : Seq}

/-- Bounded in both time directions is essential here. -/
theorem ratio_unit {r : ℝ} (hf : Bounded f) (h : ∀ i, f (i+1)=r*f i)
    {j : ℤ} (hj : f j ≠ 0) : |r| = 1 := by
  let M := ⨆ i, |f i|
  have hb : BddAbove (range (fun i => |f i|)) := by
    obtain ⟨N,hN⟩ := hf
    exact ⟨N, by rintro _ ⟨i,rfl⟩; exact hN i⟩
  have hm : 0 < M := (abs_pos.mpr hj).trans_le (le_ciSup hb j)
  have he : M = |r| * M := by
    refine le_antisymm (ciSup_le fun i => ?_) ?_
    · calc
        |f i| = |r| * |f (i-1)| := by rw [← abs_mul, ← h, sub_add_cancel]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_ciSup hb _) (abs_nonneg _)
    · by_cases hr : r = 0
      · simpa [hr] using hm.le
      rw [mul_comm, ← le_div_iff₀ (abs_pos.mpr hr)]
      exact ciSup_le fun i => (le_div_iff₀ (abs_pos.mpr hr)).mpr (by
        rw [mul_comm, ← abs_mul, ← h]; exact le_ciSup hb _)
  exact mul_right_cancel₀ hm.ne' (he.symm.trans (one_mul M).symm)

/-- A bounded response cannot have a nonzero geometric two-step difference,
even if the ratio is 1 or -1. -/
theorem no_real {r : ℝ} (hf : Bounded f) (h : ∀ i, delta f (i+1)=r*delta f i)
    (j : ℤ) : delta f j = 0 := by
  by_contra hj
  have hr := ratio_unit hf.delta h hj
  have hsq : r^2 = 1 := by rw [← sq_abs,hr,one_pow]
  have hper (i : ℤ) : delta f (i+2) = delta f i := by
    rw [show i+2=i+1+1 by omega,h,h,← mul_assoc,← pow_two,hsq,one_mul]
  have hi (n : ℕ) : delta f (j+2*n) = delta f j ∧
      f (j+2*n) = f j + n * delta f j := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [show j+2*((n:ℤ)+1)=j+2*n+2 by ring,hper,ih.1]
      exact ⟨rfl,by unfold delta at *; linarith only [ih.1,ih.2]⟩
  obtain ⟨N,hN⟩ := hf
  obtain ⟨n,hn⟩ := exists_nat_gt ((N+N)/|delta f j|)
  rw [div_lt_iff₀ (abs_pos.mpr hj)] at hn
  have hh := (abs_sub (f (j+2*n)) (f j)).trans (add_le_add (hN _) (hN _))
  rw [(hi n).2,add_sub_cancel_left,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hh
  exact (not_le.mpr hn) hh

theorem cubic_root (a b c : ℝ) : ∃ r : ℝ, ((r+a)*r+b)*r+c=0 := by
  let N := 1+|a|+|b|+|c|
  have hp : 1 ≤ N := by unfold N; linarith [abs_nonneg a,abs_nonneg b,abs_nonneg c]
  have h1 : 1 ≤ N+a := by unfold N; linarith [neg_le_abs a,abs_nonneg b,abs_nonneg c]
  have h2 : 1 ≤ N-a := by unfold N; linarith [le_abs_self a,abs_nonneg b,abs_nonneg c]
  have h3 : 1 ≤ N+b := by unfold N; linarith [abs_nonneg a,neg_le_abs b,abs_nonneg c]
  have h4 : |c| ≤ N := by unfold N; linarith [abs_nonneg a,abs_nonneg b]
  let p := fun x : ℝ => ((x+a)*x+b)*x+c
  have aux (x : ℝ) (hx : 1 ≤ x) : |c| ≤ (x*N+b)*N := by
    have h : 1 ≤ x*N+b := by nlinarith
    nlinarith
  have lo : p (-N) ≤ 0 := by unfold p; linarith only [aux _ h2,le_abs_self c]
  have hi : 0 ≤ p N := by unfold p; linarith only [aux _ h1,neg_le_abs c]
  obtain ⟨r,_,hr⟩ := intermediate_value_Icc (show -N ≤ N by linarith)
    (show ContinuousOn p _ by unfold p; fun_prop) (show (0:ℝ) ∈ Icc _ _ from ⟨lo,hi⟩)
  exact ⟨r,hr⟩

def rel (a b c d : ℝ) (f : Seq) :=
  ∀ j : ℤ, a*delta f j+b*delta f (j+1)+c*delta f (j+2)+d*delta f (j+3)=0

/-- Any nontrivial order-at-most-three relation on the two-step differences
gives a common relation of order at most two, across all contexts. -/
theorem remove_cubic {a b c d : ℝ} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    ∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      ∀ f : Seq, Bounded f → rel a b c d f →
        ∀ j, x*delta f j + y*delta f (j+1) + z*delta f (j+2) = 0 := by
  by_cases hd : d = 0
  · subst d
    exact ⟨a,b,c,by tauto,fun f _ h j => by simpa using h j⟩
  obtain ⟨r,hr⟩ := cubic_root (c/d) (b/d) (a/d)
  field_simp at hr
  let y := c+d*r
  let x := b+y*r
  have hx : -r*x = a := by unfold x y; linarith only [hr]
  refine ⟨x,y,d,.inr (.inr hd),?_⟩
  intro f hf h j
  let g : Seq := fun i => x*f i + y*f (i+1) + d*f (i+2)
  have hb : Bounded g := ((hf.scale x).add ((hf.shift 1).scale y)).add ((hf.shift 2).scale d)
  have hg (i : ℤ) : delta g i = x*delta f i+y*delta f (i+1)+d*delta f (i+2) := by
    unfold delta g
    rw [show i+2+1=i+1+2 by omega]; ring
  rw [← hg]
  refine no_real (r := r) hb ?_ j
  intro i
  rw [hg,hg,show i+1+1=i+2 by omega,show i+1+2=i+3 by omega]
  have hh := h i
  rw [← hx] at hh
  unfold x y at *
  linarith only [hh]

end Distinctions.Probe.Modes
