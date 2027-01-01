module

public import VacancySheet
public import MarkCost

@[expose] public section

/-! # Growing charts throughout complete changes -/
namespace Window
open Vacancy Receiver

def sq (m : Int) := m*m
def cube (m : Int) := sq m * m
def radiusBase (m : Int) := cube m * m
def cells (m : Int) := 16*radiusBase m
def center (m : Int) := 8*radiusBase m
def width (m : Int) := 4*cube m
def delay (m j : Int) := (cells m - 1)*(2*j)
def Inside (m j k : Int) :=
  ∃ r, 0 ≤ r ∧ r < 4*width m ∧ (k = delay m j+r ∨ k = -delay m j+r)

structure Large (m : Int) : Prop where
  size : 4 ≤ m
  square : 4*m ≤ sq m
  third : 4*sq m ≤ cube m
  fourth : 4*cube m ≤ radiusBase m

theorem large {m : Int} (a : 4 ≤ m) : Large m := by
  have t : 4*m ≤ sq m := Int.mul_le_mul_of_nonneg_right a (by omega)
  have q := Int.mul_le_mul_of_nonneg_left a (show 0 ≤ sq m by omega)
  have q' : 4*sq m ≤ cube m := by unfold cube; omega
  have p := Int.mul_le_mul_of_nonneg_left a (show 0 ≤ cube m by omega)
  exact ⟨a,t,q',by unfold radiusBase;omega⟩

variable {m j k l : Int}
theorem enough (a : 4 ≤ m) : 8 ≤ cells m ∧ 4 ∣ cells m ∧ 4*width m < cells m-1 := by
  obtain ⟨_,u,v,w⟩ := large a
  unfold cells width
  exact ⟨by omega,⟨4*radiusBase m,by omega⟩,by omega⟩

theorem unwrap (a : 4 ≤ m) (p : Inside m j k) : band (cells m) j k := by
  obtain ⟨r,b,c,d⟩ := p
  have e : Part (cells m) r := ⟨b,Int.lt_trans c (enough a).2.2⟩
  rcases d with d|d
  · exact ⟨2*j,r,.inl rfl,e,d⟩
  · exact ⟨-(2*j),r,.inr rfl,e,by rw [Int.mul_neg];exact d⟩

theorem narrow (a : 4 ≤ m) {s : Int} (u : mag s ≤ 4*sq m) :
    span s m ≤ 8*cube m := by
  obtain ⟨_,h,g,_⟩ := large a
  have t := Int.mul_le_mul_of_nonneg_left (show mag s+2 ≤ 4*sq m+2 by omega)
    (show 0 ≤ m+1 by omega)
  rw [Int.add_mul m 1 (4*sq m+2),Int.mul_add m (4*sq m),Int.mul_left_comm m 4,Int.mul_comm m (sq m),
    Int.one_mul] at t
  unfold span
  change 4*sq m ≤ sq m*m at g
  unfold cube
  omega


def Surface (m k : Int) :=
  ∃ b, let f := lift (cells m) (center m) b
       let edge := Link (cells m) (state (cells m) k)
       (∀ u v x y, Box (m+1) u v → Box (m+1) x y → f u v = f x y → u=x ∧ v=y) ∧
       (∀ u v i, Box m u v → (edge (f u v) i ↔
         i=f u v ∨ i=f (u+1) v ∨ i=f u (v+1))) ∧
       (∀ u v i, Box m u v → Slot (cells m) i → (edge i (f u v) ↔
         i=f u v ∨ i=f (u-1) v ∨ i=f u (v-1)))

theorem sheet (a : 4 ≤ m) (lo : sq m ≤ j) (hi : j ≤ 2*sq m) (p : Inside m j k) :
    Surface m k := by
  obtain ⟨r,rl,rh,t⟩ := p
  have H : ∃ s, (s=2*j ∨ s= -(2*j)) ∧ k=(cells m-1)*s+r := by
    rcases t with t|t
    · exact ⟨_,.inl rfl,t⟩
    · exact ⟨_,.inr rfl,by rw [Int.mul_neg];exact t⟩
  obtain ⟨s,hs,f⟩ := H
  have q : Part (cells m) r := ⟨rl,Int.lt_trans rh (enough a).2.2⟩
  have z : 3 ≤ cells m := by have := (enough a).1;omega
  have e : mag s = 2*j := by
    have := (large a).square
    unfold mag;split <;> omega
  have y := narrow a (s:=s) (by omega)
  have C : Chart (cells m) s r (center m) m := by
    obtain ⟨_,u,v,w⟩ := large a
    unfold width at rh
    refine ⟨z,q,by omega,by omega,?_,?_,.inl ?_⟩ <;>
      simp only [center,cells] <;> omega
  unfold Surface
  rw [at_coord z q f]
  exact ⟨slope (cells m) s r (center m),
    fun _ _ _ _ h g e => C.injective h g e,
    fun _ _ i h => C.outbound h i,fun _ _ _ h v => C.inbound h v⟩

theorem renewal (a : 4 ≤ m) (lo : sq m ≤ j) (hi : j < 2*sq m)
    (p : Inside m j k) (q : Inside m (j+1) l) :
    Surface m k ∧ Surface m l ∧
    ∀ i, 0 < i → i < cells m →
      label (cells m) k i ≠ label (cells m) l i ∧
      state (cells m) k i ≠ state (cells m) l i := by
  obtain ⟨t,d,_⟩ := enough a
  exact ⟨sheet a lo (by omega) p,sheet a (by omega) hi q,
    simultaneous (by omega) d (unwrap a p) (unwrap a q)⟩

end Window
