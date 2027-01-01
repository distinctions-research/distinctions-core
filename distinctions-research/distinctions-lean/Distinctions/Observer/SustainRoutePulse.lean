module

public import Std

@[expose] public section

/-!
# Route selection by paired binary pulse strings

X is applied before Z when both occur in one time slot. A logical site
reappears every d rounds. We count the parity of all X and Z operations
at each site, and the parity of pairs "X no later than Z at that site".
The proof uses binary arithmetic only. The physical representation of
this sign by anticommuting operations is separate.
-/

namespace Distinctions.Observer.RoutePulse

/-- XOR of the tests on all subset sums, retaining multiplicities.
This is the linear functional for x^t ∏ (1 + x^k) over two elements. -/
def sample : List Nat → Nat → (Nat → Bool) → Bool
  | [], t, f => f t
  | k :: ks, t, f => sample ks t f ^^ sample ks (t+k) f

def pulse (ks : List Nat) (t i : Nat) : Bool :=
  sample ks t (fun x => decide (x = i))

def parity : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n+1, f => parity n f ^^ f n

theorem sample_xor (ks : List Nat) (t : Nat) (f g : Nat → Bool) :
    sample ks t (fun i => f i ^^ g i) = (sample ks t f ^^ sample ks t g) := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih =>
    simp only [sample,ih]
    generalize sample ks t f = a
    generalize sample ks t g = b
    generalize sample ks (t+k) f = c
    generalize sample ks (t+k) g = d
    cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem sample_zero (ks : List Nat) (t : Nat) :
    sample ks t (fun _ => false) = false := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih => simp [sample,ih]

theorem sample_congr (ks : List Nat) (t : Nat) (f g : Nat → Bool)
    (agree : ∀ x, t ≤ x → x ≤ t+ks.sum → f x = g x) :
    sample ks t f = sample ks t g := by
  induction ks generalizing t with
  | nil => exact agree t (by omega) (by simp)
  | cons k ks ih =>
    rw [List.sum_cons] at agree
    rw [sample,sample,ih t,ih (t+k)] <;> intro x h j <;> exact agree x (by omega) (by omega)

theorem vanish (ks : List Nat) (t : Nat) (f : Nat → Bool)
    (v : ∀ x, t ≤ x → x ≤ t+ks.sum → f x = false) :
    sample ks t f = false :=
  (sample_congr ks t f (fun _ => false) v).trans (sample_zero ks t)

theorem shift (ks : List Nat) (t k : Nat) (f : Nat → Bool) :
    sample ks (t+k) f = sample ks t (fun i => f (i+k)) := by
  induction ks generalizing t with
  | nil => rfl
  | cons j ks ih =>
    rw [sample,sample,show t+k+j = t+j+k by omega,ih t,ih (t+j)]

/-- This is precisely the coefficient update p XOR (p shifted by k). -/
theorem multiply_factor (ks : List Nat) (t k i : Nat) :
    pulse (k::ks) t i =
      (pulse ks t i ^^ (if k ≤ i then pulse ks t (i-k) else false)) := by
  unfold pulse
  rw [sample,shift]
  split
  · have e : (fun x : Nat => decide (x+k=i)) = (fun x : Nat => decide (x=i-k)) := by
      funext x
      simp only [decide_eq_decide]
      omega
    rw [e]
  · rw [vanish ks t (fun x => decide (x+k=i))]
    intro x _ _
    simp [show x+k ≠ i by omega]

theorem parity_xor (n : Nat) (f g : Nat → Bool) :
    parity n (fun i => f i ^^ g i) = (parity n f ^^ parity n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [parity,ih]
    generalize parity n f = a
    generalize parity n g = b
    generalize f n = c
    generalize g n = d
    cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem spike (n t : Nat) (f : Nat → Bool) :
    parity n (fun i => decide (t=i) && f i) = if t < n then f t else false := by
  induction n with
  | zero => simp [parity]
  | succ n ih =>
    rw [parity,ih]
    by_cases h : t = n
    · subst t; simp
    · have hh : t < n+1 ↔ t < n := by omega
      simp [h,hh]

/-- Cancelling repeated subset sums and then counting the surviving
pulses gives exactly the original parity against every test. -/
theorem expand (ks : List Nat) (t L : Nat) (f : Nat → Bool)
    (len : t+ks.sum < L) :
    parity L (fun i => pulse ks t i && f i) = sample ks t f := by
  induction ks generalizing t with
  | nil =>
    have lt : t < L := by simpa using len
    simp only [pulse,sample,spike,if_pos lt]
  | cons k ks ih =>
    rw [List.sum_cons] at len
    have form : (fun i => pulse (k::ks) t i && f i) =
        (fun i => (pulse ks t i && f i) ^^ (pulse ks (t+k) i && f i)) := by
      funext i
      change ((pulse ks t i ^^ pulse ks (t+k) i) && f i) = _
      cases f i <;> simp
    rw [form,parity_xor,ih t (by omega),ih (t+k) (by omega),sample]

/-- Every multiple of (1 + x^d) cancels on each residue class modulo d. -/
theorem periodic_zero (ks : List Nat) (t d : Nat) (f : Nat → Bool)
    (mem : d ∈ ks) (periodic : ∀ i, f (i+d) = f i) :
    sample ks t f = false := by
  induction ks generalizing t with
  | nil => simp at mem
  | cons k ks ih =>
    rcases List.mem_cons.mp mem with e|h
    · subst k
      rw [sample,shift,funext periodic,Bool.xor_self]
    · rw [sample,ih t h,ih (t+k) h,Bool.xor_self]

theorem cancel_slots (ks : List Nat) (t L d j : Nat)
    (mem : d ∈ ks) (len : t+ks.sum < L) :
    parity L (fun i => pulse ks t i && decide (i%d=j)) = false := by
  rw [expand ks t L (fun i => decide (i%d=j)) len]
  exact periodic_zero ks t d _ mem (by intro i; rw [Nat.add_mod_right])

/-- Near an endpoint of the support the next possible term is at least
m places away. These lemmas also certify the multiplicity of the endpoints. -/
theorem low (ks : List Nat) (t m : Nat) (f : Nat → Bool)
    (large : ∀ k ∈ ks, m ≤ k)
    (v : ∀ x, t+m ≤ x → x ≤ t+ks.sum → f x = false) :
    sample ks t f = f t := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have hk := large k (by simp)
    have hs : ∀ j ∈ ks, m ≤ j := fun j e => large j (by simp [e])
    rw [List.sum_cons] at v
    rw [sample,ih hs (by intro x a b; exact v x a (by omega)),
      vanish ks (t+k) f (by intro x a b; exact v x (by omega) (by omega)),Bool.xor_false]

theorem high (ks : List Nat) (t m : Nat) (f : Nat → Bool)
    (large : ∀ k ∈ ks, m ≤ k)
    (v : ∀ x, t ≤ x → x+m ≤ t+ks.sum → f x = false) :
    sample ks t f = f (t+ks.sum) := by
  induction ks generalizing t with
  | nil => simp [sample]
  | cons k ks ih =>
    have hk := large k (by simp)
    have hs : ∀ j ∈ ks, m ≤ j := fun j e => large j (by simp [e])
    rw [List.sum_cons] at v
    rw [sample,vanish ks t f (by intro x a b; exact v x a (by omega)),
      ih (t+k) hs (by intro x a b; exact v x (by omega) (by omega)),
      List.sum_cons,Nat.add_assoc,Bool.false_xor]

end Distinctions.Observer.RoutePulse

namespace Distinctions.Observer.RoutePulse

def before (d z x : Nat) : Bool := decide (x%d=z%d ∧ x ≤ z)
def after (d z x : Nat) : Bool := decide (x%d=z%d ∧ z < x)

theorem order_partition (d z x : Nat) :
    (before d z x ^^ after d z x) = decide (x%d=z%d) := by
  by_cases h : x%d=z%d
  · by_cases a : x ≤ z
    · simp [before,after,h,a,show ¬ z < x by omega]
    · simp [before,after,h,a,show z < x by omega]
  · simp [before,after,h]

theorem reverse_pairs (ks : List Nat) (d z : Nat) (mem : d ∈ ks) :
    sample ks 0 (before d z) = sample ks 0 (after d z) := by
  have h : (sample ks 0 (before d z) ^^ sample ks 0 (after d z)) = false := by
    rw [← sample_xor,funext (order_partition d z)]
    apply periodic_zero ks 0 d _ mem
    intro i
    rw [Nat.add_mod_right]
  generalize sample ks 0 (before d z) = a at *
  generalize sample ks 0 (after d z) = b at *
  cases a <;> cases b <;> simp_all

theorem gap_dvd (d z x : Nat) (h : x%d=z%d) : d ∣ x-z := by
  have a := Nat.mod_add_div x d
  have b := Nat.mod_add_div z d
  have e : x-z = d*(x/d)-d*(z/d) := by omega
  rw [e,← Nat.mul_sub_left_distrib]
  exact Nat.dvd_mul_right _ _

theorem small_gap (d z x : Nat) (h : x < z+d) : after d z x = false := by
  have t : ¬ (x%d=z%d ∧ z < x) := by
    rintro ⟨e,l⟩
    have := Nat.le_of_dvd (show 0 < x-z by omega) (gap_dvd d z x e)
    omega
  simp [after,t]

theorem endpoint (d D S : Nat) (hD : D ≤ S) (p : 0 < D) (h : D < 2*d) :
    after d (S-D) S = decide (d=D) := by
  have e : S%d=(S-D)%d ↔ d=D := by
    constructor
    · intro m
      have v := gap_dvd d (S-D) S m
      rw [show S-(S-D) = D by omega] at v
      obtain ⟨j,hj⟩ := v
      by_cases a : j ≤ 1
      · have one : j=1 := by
          by_cases b : j=0
          · simp [b] at hj
            omega
          · omega
        rw [one,Nat.mul_one] at hj
        exact hj.symm
      · have := Nat.mul_le_mul_left d (show 2 ≤ j by omega)
        rw [Nat.mul_comm d 2] at this
        omega
    · intro eq
      subst d
      exact (congrArg (fun i => i%D) (show S=(S-D)+D by omega)).trans
        (Nat.add_mod_right (S-D) D)
  simp [after,e,show S-D < S by omega]

/-- The X slot is necessarily the highest exponent S and the Z slot
is necessarily the lowest exponent S-D. The gap must be exactly d. -/
theorem unique_pair (ks : List Nat) (m d D x z : Nat)
    (large : ∀ k ∈ ks, m ≤ k)
    (hm : m ≤ d) (hd : D < 2*m) (pos : 0 < D) (target : D ≤ ks.sum)
    (hx : pulse ks 0 x = true) (hz : pulse ks (ks.sum-D) z = true)
    (hit : after d z x = true) :
    x=ks.sum ∧ z=ks.sum-D ∧ d=D := by
  have test := hit
  simp only [after,decide_eq_true_eq] at test
  have dist := Nat.le_of_dvd (show 0 < x-z by omega) (gap_dvd d z x test.1)
  have top : x ≤ ks.sum := by
    apply Classical.byContradiction
    intro b
    have h := vanish ks 0 (fun j => decide (j=x))
      (by intro j _ c; simp [show j ≠ x by omega])
    unfold pulse at hx
    rw [h] at hx
    contradiction
  have bot : ks.sum-D ≤ z := by
    apply Classical.byContradiction
    intro b
    have h := vanish ks (ks.sum-D) (fun j => decide (j=z))
      (by intro j c _; simp [show j ≠ z by omega])
    unfold pulse at hz
    rw [h] at hz
    contradiction
  have ex : x=ks.sum := by
    unfold pulse at hx
    rw [high ks 0 m _ large
      (by intro j _ c; simp [show j ≠ x by omega])] at hx
    simp at hx
    omega
  have ez : z=ks.sum-D := by
    unfold pulse at hz
    rw [low ks (ks.sum-D) m _ large
      (by intro j c _; simp [show j ≠ z by omega])] at hz
    simp at hz
    omega
  rw [ex,ez,endpoint d D ks.sum target pos (by omega)] at hit
  exact ⟨ex,ez,of_decide_eq_true hit⟩

/-- X is processed before Z on a tie, exactly as in the numerical replay.
The inner parity is the running X parity on the qubit seen by this Z. -/
def phase (ks : List Nat) (L d D : Nat) : Bool :=
  parity L (fun z => pulse ks (ks.sum-D) z &&
    parity L (fun x => pulse ks 0 x && before d z x))

theorem exact_phase (ks : List Nat) (m d D L : Nat)
    (large : ∀ k ∈ ks, m ≤ k)
    (mem : d ∈ ks) (hd : D < 2*m) (pos : 0 < D) (target : D ≤ ks.sum)
    (len : ks.sum-D+ks.sum < L) :
    phase ks L d D = decide (d=D) := by
  have hm := large d mem
  unfold phase
  rw [expand ks (ks.sum-D) L _ len]
  have hi : ∀ z, ks.sum-D ≤ z → z ≤ ks.sum-D+ks.sum →
      parity L (fun x => pulse ks 0 x && before d z x) = after d z ks.sum := by
    intro z p _
    rw [expand ks 0 L (before d z) (by omega),reverse_pairs ks d z mem,
      high ks 0 m _ large (by intro x _ h; exact small_gap d z x (by omega)),Nat.zero_add]
  rw [sample_congr ks (ks.sum-D) _ (fun z => after d z ks.sum) hi,
     low ks (ks.sum-D) m _ large (by intro z p _; exact small_gap d z ks.sum (by omega)),
     endpoint d D ks.sum target pos (by omega)]

end Distinctions.Observer.RoutePulse

namespace Distinctions.Observer.RoutePulse

def periods (n : Nat) := List.range' (n+1) (n+1)

theorem candidate (n d : Nat) : d ∈ periods n ↔ n+1 ≤ d ∧ d ≤ 2*n+1 := by
  rw [periods,List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨i,h,e⟩
    omega
  · intro h
    exact ⟨d-(n+1),by omega,by omega⟩

theorem mem_le_sum (ks : List Nat) (d : Nat) (h : d ∈ ks) : d ≤ ks.sum := by
  induction ks with
  | nil => simp at h
  | cons k ks ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with e|m
    · omega
    · have := ih m
      omega

def length (n D : Nat) := 2*(periods n).sum-D+1

/-- For every population size and every candidate cycle, every logical slot
has zero X and Z residues. The only negative phase is the target cycle. -/
theorem select (n d D : Nat)
    (per : n+1 ≤ d ∧ d ≤ 2*n+1)
    (target : n+1 ≤ D ∧ D ≤ 2*n+1) :
    (∀ j,
      parity (length n D) (fun i => pulse (periods n) 0 i && decide (i%d=j)) = false ∧
      parity (length n D) (fun i =>
        pulse (periods n) ((periods n).sum-D) i && decide (i%d=j)) = false) ∧
      phase (periods n) (length n D) d D = decide (d=D) := by
  have mem := (candidate n d).mpr per
  have le := mem_le_sum (periods n) D ((candidate n D).mpr target)
  have large : ∀ k ∈ periods n, n+1 ≤ k := fun k h => ((candidate n k).mp h).1
  have cut : (periods n).sum-D+(periods n).sum < length n D := by
    unfold length
    omega
  constructor
  · intro j
    exact ⟨cancel_slots _ 0 _ d j mem (by omega),cancel_slots _ _ _ d j mem cut⟩
  · exact exact_phase _ (n+1) d D _ large mem (by omega) (by omega) le cut

end Distinctions.Observer.RoutePulse
