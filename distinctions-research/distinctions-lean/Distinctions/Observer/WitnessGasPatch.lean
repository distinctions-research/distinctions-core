module

public import Distinctions.Observer.WitnessGasDiamond

@[expose] public section

/-!
# One sign per parity, determined on a finite patch

A square fixes the reading on its interior unless it supports a mixed
lift. Neighboring squares of the same parity must choose the same sign
if the shared square contains a single informative comparison. After the
traffic is fixed, these tests are uniform in the initial records.
-/
namespace Distinctions.Observer.WitnessGas.Echo.Line

open Cross

variable {d w : World} {v : History} {n : Nat} {x a b : Int}

def Overlap (d : World) (x : Int) (n : Nat) : Prop :=
  ∃ i, i+1 < n ∧ ∃ j, j+1 < n ∧ observed d x (i+1) j ≠ z

theorem glue {p q : Bool} (h : Fits d w n x p) (k : Fits d w n (x+2) q)
    (info : Overlap d x n) : p = q := by
  obtain ⟨i,hi,j,hj,e⟩ := info
  have l := h (i+1) hi j (by omega)
  have r := k i (by omega) (j+1) hj
  unfold diagonal at l r
  rw [show 2+i+(j+1) = 2+(i+1)+j by omega,
    show x+2+↑i-↑(j+1:Nat) = x+↑(i+1:Nat)-↑j by omega] at r
  unfold observed difference diagonal at e
  rw [show 4+(i+1)+j = 2+(i+1)+j+2 by omega] at e
  have f := l.symm.trans r
  cases p <;> cases q
  · rfl
  · exact (e ((same ..).mpr f)).elim
  · exact (e ((same ..).mpr f.symm)).elim
  · rfl

def shade (a : Int) (p q : Bool) (y : Int) : Bool :=
  if (y-a)%2 = 0 then p else q

def plan (d : World) (a : Int) (p q : Bool) : World :=
  fun t y => answer d (shade a p q (y+t)) t y

theorem alternating {f : Int → Bool} (step : ∀ y, a ≤ y → y+2 ≤ b → f y = f (y+2))
    (y : Int) (lo : a ≤ y) (hi : y ≤ b) :
    f y = shade a (f a) (f (a+1)) y := by
  generalize g : (y-a).toNat = k
  induction k using Nat.strongRecOn generalizing y with
  | ind k ih =>
    by_cases h : y = a
    · subst y; simp [shade]
    by_cases l : y = a+1
    · subst y; simp [shade]
    have z := ih (y-2-a).toNat (by omega) (y-2) (by omega) (by omega) rfl
    have u := step (y-2) (by omega) (by omega)
    rw [Int.sub_add_cancel] at u
    rw [← u, z]
    unfold shade
    rw [show (y-2-a)%2 = (y-a)%2 by omega]

def Reads (d w : World) (a b : Int) (n : Nat) (p q : Bool) : Prop :=
  ∀ t, 2 ≤ t → t ≤ 2*n → ∀ y, a ≤ y → y ≤ b → w t y = plan d a p q t y

theorem inside {p q : Bool} (hn : 2 ≤ n) (hab : a < b)
    (patch : ∀ x, a ≤ x → x ≤ b → Fits d w n x (shade a p q x)) :
    Reads d w a b n p q := by
  intro t ht hT y lo hi
  have cover : ∃ x : Int, a ≤ x ∧ x ≤ b ∧ ∃ i j : Nat, i < n ∧ j < n ∧
      2+i+j = t ∧ x+i-j = y := by
    by_cases even : t%2 = 0
    · exact ⟨y,lo,hi,t/2-1,t/2-1,by omega,by omega,by omega,by omega⟩
    by_cases edge : y = a
    · exact ⟨y+1,by omega,by omega,t/2-1,t/2,by omega,by omega,by omega,by omega⟩
    · exact ⟨y-1,by omega,by omega,t/2,t/2-1,by omega,by omega,by omega,by omega⟩
  obtain ⟨x,hx,hX,i,j,hi,hj,et,ey⟩ := cover
  have e := patch x hx hX i hi j hj
  unfold diagonal shade at e
  rw [et,ey,show (x-a)%2 = (y+t-a)%2 by omega] at e
  exact e

structure Regular (d : World) (a b : Int) (n : Nat) : Prop where
  marks : ∀ t y, WaveAt d t y
  separated : ∀ y, a ≤ y → y ≤ b → UniformSide n (observed d y)
  overlap : ∀ y, a ≤ y → y+2 ≤ b → Overlap d y n

def Tested (d : World) (v : History) (a b : Int) (n : Nat) : Prop :=
  ∀ y, a ≤ y → y ≤ b → Box d v y n

theorem two_choices (hn : 2 ≤ n) (hab : a < b) (h : Regular d a b n)
    (run : Runs d v) (passes : Tested d v a b n) :
    ∃ p q, Reads d (issued d v) a b n p q := by
  have localChoice : ∀ y : Int, ∃ u : Bool, a ≤ y → y ≤ b → Fits d (issued d v) n y u := by
    intro y
    by_cases u : a ≤ y ∧ y ≤ b
    · obtain ⟨s,e⟩ := choice run (passes y u.1 u.2) h.marks (h.separated y u.1 u.2)
      exact ⟨s,fun _ _ => e⟩
    exact ⟨false,fun l r => (u ⟨l,r⟩).elim⟩
  let f := fun y => Classical.choose (localChoice y)
  have good : ∀ y, a ≤ y → y ≤ b → Fits d (issued d v) n y (f y) :=
    fun y => Classical.choose_spec (localChoice y)
  have edge : ∀ y, a ≤ y → y+2 ≤ b → f y = f (y+2) :=
    fun y l r => glue (good y l (by omega)) (good (y+2) (by omega) r) (h.overlap y l r)
  refine ⟨f a, f (a+1), inside hn hab ?_⟩
  intro y l r
  rw [← alternating edge y l r]
  exact good y l r

def Started (d : World) (v : History) (a b : Int) (w : World) : Prop :=
  ∀ x, a+5 ≤ x → x+5 ≤ b → v 0 x = prepare d w x

theorem recover {p q : Bool} (hn : 2 ≤ n) (run : Runs d v) (passes : Tested d v a b n)
    (h : Reads d (issued d v) a b n p q) : Started d v a b (plan d a p q) := by
  intro x lo hi
  apply four d v run
  · intro y l r
    constructor <;> apply passes y (by omega) (by omega) <;> omega
  · intro y l r
    constructor <;> apply h <;> omega

theorem four_preparations (hn : 2 ≤ n) (hab : a < b) (h : Regular d a b n)
    (run : Runs d v) (passes : Tested d v a b n) :
    ∃ p q, Started d v a b (plan d a p q) := by
  obtain ⟨p,q,e⟩ := two_choices hn hab h run passes
  exact ⟨p,q,recover hn run passes e⟩

end Distinctions.Observer.WitnessGas.Echo.Line
