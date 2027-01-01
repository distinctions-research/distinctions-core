module

public import Std

@[expose] public section

/-!
# How fast can disjoint records disappear?

One layer matches disjoint nearest neighbors on a line. A fixed point
means no partner. A readout on S can be repeated after the next layer
on S and the partners of its sites. This operational hypothesis applies
to reversible pair gates with unrestricted joint readout.
-/
namespace Collision.Cones

abbrev Region := Int → Prop
abbrev Test := Region → Prop

structure Layer where
  mate : Int → Int
  mutualPair : ∀ i, mate (mate i) = i
  localPair : ∀ i, i - 1 ≤ mate i ∧ mate i ≤ i + 1

def touch (p : Layer) (a : Region) : Region :=
  fun i => a i ∨ a (p.mate i)

def site (x : Int) : Region := fun y => y = x

def cone (p : Nat → Layer) (x : Int) : Nat → Region
  | 0 => site x
  | s+1 => touch (p s) (cone p x s)

theorem speed (p : Nat → Layer) (x y : Int) (s : Nat)
    (h : cone p x s y) : x - (s : Int) ≤ y ∧ y ≤ x + (s : Int) := by
  induction s generalizing y with
  | zero =>
    change y = x at h
    omega
  | succ s ih =>
    change cone p x s y ∨ cone p x s ((p s).mate y) at h
    rcases h with h | h
    · have := ih y h
      omega
    · have := ih _ h
      have := (p s).localPair y
      omega

/-- The last layer can touch only two adjacent inputs at a single output. -/
theorem separated (p : Nat → Layer) (x y : Int) (t : Nat) (ht : 0 < t)
    (gap : x + 2*(t : Int) ≤ y) (z : Int)
    (a : cone p x t z) (b : cone p y t z) : False := by
  cases t with
  | zero => omega
  | succ s =>
    let u := (p s).mate z
    change cone p x s z ∨ cone p x s u at a
    change cone p y s z ∨ cone p y s u at b
    have near : z - 1 ≤ u ∧ u ≤ z + 1 := (p s).localPair z
    rcases a with a | a <;> rcases b with b | b <;>
      have ha := speed p x _ s a <;> have hb := speed p y _ s b <;> omega

def Packing (readable : Test) (k : Nat) : Prop :=
  ∃ f : Nat → Region, (∀ i, i < k → readable (f i)) ∧
    ∀ i j, i < j → j < k → ∀ z, f i z → f j z → False

def needed (n t : Nat) := (n - 1) / (2 * t) + 1

theorem ceiling (n t k : Nat) (hn : 0 < n) (ht : 0 < t) :
    needed n t ≤ k ↔ n ≤ k * (2*t) := by
  unfold needed
  change (n-1)/(2*t) < k ↔ _
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  omega

def Preserves (p : Nat → Layer) (read : Nat → Test) : Prop :=
  ∀ s a, read s a → read (s+1) (touch (p s) a)

theorem survive (p : Nat → Layer) (read : Nat → Test)
    (keep : Preserves p read) (x : Int) (h : read 0 (site x)) (s : Nat) :
    read s (cone p x s) := by
  induction s with
  | zero => exact h
  | succ s ih => exact keep s _ ih

theorem pack (p : Nat → Layer) (read : Nat → Test)
    (keep : Preserves p read) (n t : Nat) (hn : 0 < n) (ht : 0 < t)
    (copies : ∀ i : Nat, i < n → read 0 (site i)) :
    Packing (read t) (needed n t) := by
  refine ⟨fun i => cone p (↑(i*(2*t))) t, ?_, ?_⟩
  · intro i hi
    apply survive p read keep
    apply copies
    unfold needed at hi
    have : i * (2*t) ≤ n - 1 :=
      (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
    omega
  · intro i j ij _ z
    apply separated p _ _ t ht
    have h := Nat.mul_le_mul_right (2*t) (show i+1 ≤ j by omega)
    rw [Nat.add_mul, Nat.one_mul] at h
    omega

def Meets (a b : Region) : Prop := ∃ z, a z ∧ b z

def Incompatible (branch phase : Test) : Prop :=
  ∀ a b, branch a → phase b → Meets a b

theorem phase_width (p : Nat → Layer) (read : Nat → Test)
    (keep : Preserves p read) (n t : Nat) (hn : 0 < n)
    (copies : ∀ i : Nat, i < n → read 0 (site i))
    (phase : Test) (comp : Incompatible (read t) phase)
    (a : Region) (works : phase a) (left : Int) (w : Nat)
    (bounds : ∀ x, a x → left ≤ x ∧ x < left + w) :
    n ≤ w + 2*t := by
  obtain ⟨x,hx,hx'⟩ := comp _ _ (survive p read keep _ (copies 0 hn) t) works
  obtain ⟨y,hy,hy'⟩ := comp _ _ (survive p read keep _ (copies (n-1) (by omega)) t) works
  have := speed p _ _ t hx
  have := speed p _ _ t hy
  have := bounds x hx'
  have := bounds y hy'
  omega

theorem pigeon (m k : Nat) (f : Nat → Nat)
    (range : ∀ i, i < m → f i < k)
    (inj : ∀ i j, i < j → j < m → f i ≠ f j) : m ≤ k := by
  induction m generalizing f k with
  | zero => omega
  | succ m ih =>
    have last := range m (by omega)
    let g := fun i => if f i < f m then f i else f i - 1
    have small : m ≤ k - 1 := by
      apply ih (k-1) g
      · intro i hi
        have := range i (by omega)
        have := inj i m hi (by omega)
        unfold g
        split <;> omega
      · intro i j ij jm
        have := inj i j ij (by omega)
        have := inj i m (by omega) (by omega)
        have := inj j m jm (by omega)
        unfold g
        split <;> split <;> omega
    omega

theorem hitting_bound (read : Test) (m k : Nat) (points : Nat → Int)
    (hit : ∀ a, read a → ∃ i, i < k ∧ a (points i))
    (packets : Packing read m) : m ≤ k := by
  obtain ⟨f,good,disjoint⟩ := packets
  have sel : ∀ j, ∃ i, j < m → i < k ∧ f j (points i) := by
    intro j
    by_cases h : j < m
    · obtain ⟨i,hi⟩ := hit _ (good j h)
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun y => False.elim (h y)⟩
  let index := fun j => Classical.choose (sel j)
  have cert : ∀ j, j < m → index j < k ∧ f j (points (index j)) :=
    fun j => Classical.choose_spec (sel j)
  apply pigeon m k index (fun i hi => (cert i hi).1)
  intro i j ij jm same
  have v := (cert i (by omega)).2
  rw [same] at v
  exact disjoint i j ij jm _ v (cert j jm).2

/-- Even a disconnected phase reader needs enough sites to hit all
the disjoint regions that can still read the branch. -/
theorem phase_size (p : Nat → Layer) (read : Nat → Test)
    (keep : Preserves p read) (n t : Nat) (hn : 0 < n) (ht : 0 < t)
    (copies : ∀ i : Nat, i < n → read 0 (site i))
    (phase : Test) (comp : Incompatible (read t) phase)
    (a : Region) (works : phase a) (k : Nat) (points : Nat → Int)
    (cover : ∀ x, a x → ∃ i, i < k ∧ points i = x) :
    n ≤ k * (2*t) := by
  apply (ceiling n t k hn ht).mp
  refine hitting_bound _ _ _ points ?_ (pack p read keep n t hn ht copies)
  intro b ok
  obtain ⟨x,hx,hx'⟩ := comp _ _ ok works
  obtain ⟨i,hi,eq⟩ := cover x hx'
  exact ⟨i,hi,eq.symm ▸ hx⟩

end Collision.Cones
