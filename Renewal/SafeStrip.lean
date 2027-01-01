module

public import MatchingBridge

@[expose] public section

/-!
# A fixed work interval after either direction of surface formation

The interval has length m³. A whole neighborhood of m⁴ single edits
around every ideal table preserves all its recipients. At the cut
between sweeps the quotient changes and the suffix replaces it.
-/
namespace Strip
open Window Vacancy

variable {m s k r i : Int}

def Source (m i : Int) := center m ≤ i ∧ i < center m + cube m
def Sign (m s : Int) := s = 2*cube m ∨ s = -(2*cube m)

theorem room (a : 8 ≤ m) : 8*cube m ≤ radiusBase m := by
  obtain ⟨_,u,v,_⟩ := large (by omega : 4 ≤ m)
  rw [Int.mul_comm 8]
  exact Int.mul_le_mul_of_nonneg_left a (show 0 ≤ cube m by omega)

theorem chart_size (a : 8 ≤ m) {q : Int} (s₀ : Sign m s) (e : q=s ∨ q=s-1) :
    2*m+4 ≤ mag q ∧ span q m ≤ 4*radiusBase m := by
  obtain ⟨_,u,v,w⟩ := large (by omega : 4 ≤ m)
  unfold Sign at s₀
  have b : 2*m+4 ≤ mag q ∧ mag q ≤ 2*cube m+1 := by
    unfold mag;split <;> omega
  have t := Int.mul_le_mul_of_nonneg_left (show mag q+2 ≤ 2*cube m+3 by omega)
    (show 0 ≤ m+1 by omega)
  rw [Int.add_mul m 1 (2*cube m+3), Int.mul_add m (2*cube m), Int.mul_left_comm m 2,
    Int.mul_comm m (cube m), Int.one_mul] at t
  change 4*cube m ≤ cube m*m at w
  unfold span radiusBase
  exact ⟨b.1,by omega⟩

theorem away (a : 8 ≤ m) (hs : Sign m s) (u : Source m i) :
    0 < i ∧ i < cells m ∧ 0 < i+s ∧ i+s < cells m ∧
    (i+s+2 < center m ∨ center m+cube m+2 ≤ i+s) := by
  obtain ⟨_,x,y,z⟩ := large (by omega : 4 ≤ m)
  unfold Source center at u
  unfold cells center
  unfold Sign at hs
  omega

theorem plateau (a : 8 ≤ m) (hs : Sign m s)
    (low : -radiusBase m ≤ r) (high : r ≤ 3*radiusBase m)
    (eq : k = (cells m-1)*s+r) :
    Surface m k ∧ ∀ i, Source m i → state (cells m) k i = i+s := by
  have n : 3 ≤ cells m := by have := (enough (by omega : 4 ≤ m)).1;omega
  obtain ⟨_,x,y,z⟩ := large (by omega : 4 ≤ m)
  have splitRow : ∃ q t, (q=s ∧ t=r ∧ 0 ≤ r ∨ q=s-1 ∧ t=r+(cells m-1) ∧ r<0) ∧
      k=(cells m-1)*q+t := by
    by_cases h : 0 ≤ r
    · exact ⟨s,r,.inl ⟨rfl,rfl,h⟩,eq⟩
    · exact ⟨s-1,r+(cells m-1),.inr ⟨rfl,rfl,by omega⟩,by
        rw [Int.mul_sub,Int.mul_one];omega⟩
  obtain ⟨q,t,d,f⟩ := splitRow
  have b := chart_size (q:=q) a hs (by omega)
  unfold cells at d
  have pt : Part (cells m) t := by unfold Part cells;omega
  have C : Chart (cells m) q t (center m) m := by
    refine ⟨n,pt,by omega,b.1,?_,?_,?_⟩ <;> simp only [center,cells] <;> omega
  constructor
  · unfold Surface
    rw [at_coord n pt f]
    exact ⟨slope (cells m) q t (center m),
      fun _ _ _ _ h g e => C.injective h g e,
      fun _ _ i h => C.outbound h i,fun _ _ _ h v => C.inbound h v⟩
  · intro j h
    obtain ⟨u,v,g,l,_⟩ := away a hs h
    rw [at_coord n pt f, simple ⟨by omega,v⟩]
    have step : q + height (cells m) t j = j+s := by
      unfold Source center at h
      unfold height cells
      rw [ite_eq_right (by omega : j ≠ 0)]
      split <;> omega
    rw [step,Int.emod_eq_of_lt (by omega) l]

theorem robust (a : 8 ≤ m) (p : Inside m (cube m) k) :
    ∃ s, Sign m s ∧ ∀ d, -radiusBase m ≤ d → d ≤ radiusBase m →
      Surface m (k+d) ∧ ∀ i, Source m i → state (cells m) (k+d) i = i+s := by
  obtain ⟨r,lo,hi,e⟩ := p
  have z := room a
  unfold width at hi
  have E : ∃ s, Sign m s ∧ k = (cells m-1)*s + r := by
    rcases e with e|e
    · exact ⟨_,.inl rfl,e⟩
    · exact ⟨_,.inr rfl,by rw [Int.mul_neg]; exact e⟩
  obtain ⟨s,h,t⟩ := E
  exact ⟨s,h,fun d _ _ => plateau (r:=r+d) a h (by omega) (by omega) (by omega)⟩

/-- Elapsed distance at the later launch still fits the dispersion
    budget. Here the amplitude scale is m⁻². -/
theorem launch_budget (a : 8 ≤ m) :
    0 ≤ delay m (cube m) ∧ delay m (cube m)*sq m ≤ cube (width m) := by
  obtain ⟨_,p,q,r⟩ := large (by omega : 4 ≤ m)
  have n := (enough (by omega : 4 ≤ m)).1
  have t : 0 ≤ cube m := by omega
  constructor
  · exact Int.mul_nonneg (by omega) (by omega)
  · have y := Int.mul_le_mul_of_nonneg_right
      (show cells m - 1 ≤ 16*radiusBase m by unfold cells;omega)
      (show 0 ≤ 2*cube m by omega)
    have u := Int.mul_le_mul_of_nonneg_right y (show 0 ≤ sq m by omega)
    have e : 2*(16*radiusBase m*(2*cube m)*sq m) = cube (width m) := by
      rw [show (16:Int)=4*4 by decide]
      unfold radiusBase width cube sq
      rw [show (4:Int)=2*2 by decide]
      ac_rfl
    have b : 0 ≤ delay m (cube m)*sq m :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    unfold delay at *
    omega

end Strip
