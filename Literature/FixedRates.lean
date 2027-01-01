module

public import Std

@[expose] public section

/-!
# Finite contact calculations for The Price of a Perfect Return

The two amplitude components use a common integer scale. The identities
are homogeneous, so they also apply after clearing rational denominators.
Incidence rows are lists of input ports, with repetitions counted. A row
phase of i or -i has no effect on the quadratic form.

In the coordinate calculation m = N-1. All indices and quotients are
signed integers. The main finite statements are

* defect_identity, the port variance formula (3) on arbitrary finite rows
* Line.seam_iff and Line.missing_iff, the clipped line of (6)
* Ring.ring_defect and Ring.physical_ring, the two deficits and a bound
  on both colors at the white vacancy, plus the permanent gradients
* Ring.edit_norm, the two input combinations for one table change
* Ring.turnover_iff, the exact criterion for all mobile contacts to change

These finite results do not address the time integral inequalities, the
dynamics with audits, or either limiting assertion.
-/

namespace FixedRates

variable {α β : Type}

def total (xs : List α) (f : α → Int) : Int := (xs.map f).sum

@[simp] theorem total_nil (f : α → Int) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : α) (xs : List α) (f : α → Int) :
    total (x :: xs) f = f x + total xs f := by simp [total]

theorem total_add (xs : List α) (f g : α → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total_cons, ih]; omega

theorem total_sub (xs : List α) (f g : α → Int) :
    total xs (fun x => f x - g x) = total xs f - total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total_cons, ih]; omega

theorem total_scale (xs : List α) (f : α → Int) (k : Int) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [total_cons, ih, Int.mul_add]

theorem total_const (xs : List α) (k : Int) :
    total xs (fun _ => k) = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [total_cons, ih, List.length_cons, Int.natCast_add, Int.natCast_one,
      Int.add_mul, Int.one_mul]; omega

theorem total_nonneg (xs : List α) (f : α → Int) (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ total xs f := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    rw [total_cons]
    exact Int.add_nonneg (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem total_congr (xs : List α) (f g : α → Int) (h : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total_cons, total_cons, h _ List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem total_swap (xs : List α) (ys : List β) (f : α → β → Int) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total_const]
  | cons x xs ih => simp only [total_cons, ih, total_add]

structure Amp where
  re : Int
  im : Int
  deriving DecidableEq

def plus (z w : Amp) : Amp := ⟨z.re+w.re, z.im+w.im⟩
def minus (z w : Amp) : Amp := ⟨z.re-w.re, z.im-w.im⟩
def mass (z : Amp) : Int := z.re*z.re + z.im*z.im
def inner (z w : Amp) : Int := z.re*w.re + z.im*w.im
def incoming (row : List α) (u : α → Amp) : Amp :=
  ⟨total row (fun x => (u x).re), total row (fun x => (u x).im)⟩

theorem mass_nonneg (z : Amp) : 0 ≤ mass z := by
  have sq (x : Int) : 0 ≤ x*x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  exact Int.add_nonneg (sq _) (sq _)

theorem phase_mass (z : Amp) :
    mass ⟨-z.im,z.re⟩ = mass z ∧ mass ⟨z.im,-z.re⟩ = mass z := by
  simp [mass, Int.neg_mul, Int.mul_neg, Int.add_comm]

theorem mass_plus (z w : Amp) :
    mass (plus z w) = mass z + mass w + 2 * inner z w := by
  simp only [plus, mass, inner, Int.add_mul, Int.mul_add, Int.mul_comm]
  omega

theorem mass_minus (z w : Amp) :
    mass (minus z w) = mass z + mass w - 2 * inner z w := by
  simp only [minus, mass, inner, Int.sub_mul, Int.mul_sub, Int.mul_comm]
  omega

theorem incoming_cons (x : α) (row : List α) (u : α → Amp) :
    incoming (x :: row) u = plus (u x) (incoming row u) := by
  simp [incoming, plus]

def portMass (row : List α) (u : α → Amp) := total row (fun x => mass (u x))

/-- Pairs of *positions*, each counted once. Equal labels can occupy
different positions. No simplicity assumption on the graph is made. -/
def pairLoss (u : α → Amp) : List α → Int
  | [] => 0
  | x :: xs => total xs (fun y => mass (minus (u x) (u y))) + pairLoss u xs

theorem pairLoss_nonneg (u : α → Amp) (xs : List α) : 0 ≤ pairLoss u xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    rw [pairLoss]
    exact Int.add_nonneg (total_nonneg _ _ (fun _ _ => mass_nonneg _)) ih

theorem first_port (u : α → Amp) (xs : List α) (z : Amp) :
    total xs (fun y => mass (minus z (u y))) =
      xs.length * mass z + portMass xs u - 2 * inner z (incoming xs u) := by
  simp only [mass_minus, total_sub, total_add, total_const, total_scale,
    inner, incoming, portMass]

/-- Finite row variance at arbitrary degree. -/
theorem port_variance (u : α → Amp) (row : List α) :
    row.length * portMass row u - mass (incoming row u) = pairLoss u row := by
  induction row with
  | nil => rfl
  | cons x xs ih =>
    have p : portMass (x::xs) u = mass (u x) + portMass xs u := total_cons _ _ _
    rw [p, pairLoss, first_port, incoming_cons, mass_plus, List.length_cons,
      Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.mul_add]
    omega

section Incidence

variable [DecidableEq α]

def delta (x y : α) : Int := if x = y then 1 else 0

def degree (rows : List (List α)) (x : α) : Int :=
  total rows (fun row => total row (delta x))

theorem delta_eval (xs : List α) (f : α → Int) (x : α) (unique : xs.Nodup)
    (present : x ∈ xs) : total xs (fun y => f y * delta y x) = f x := by
  induction xs with
  | nil => simp at present
  | cons z xs ih =>
    obtain ⟨absent, nodup⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp present with e|e
    · subst x
      have z0 : total xs (fun y => f y * delta y z) = 0 := by
        rw [total_congr xs _ (fun _ => 0), total_const, Int.mul_zero]
        intro y hy
        have ne : y ≠ z := by intro ey; exact absent (ey ▸ hy)
        simp [delta, ne]
      rw [total_cons, z0]
      simp [delta]
    · have ne : z ≠ x := by intro ez; exact absent (ez ▸ e)
      rw [total_cons, ih nodup e]
      simp [delta, ne]

/-- Closed means every label occurring at an input port appears in the
list of vertices. Vertices of degree zero are allowed. -/
def Closed (vs : List α) (rows : List (List α)) : Prop :=
  ∀ row ∈ rows, ∀ x ∈ row, x ∈ vs

theorem mass_count (vs : List α) (rows : List (List α)) (u : α → Amp)
    (unique : vs.Nodup) (closed : Closed vs rows) :
    total vs (fun x => mass (u x) * degree rows x) =
    total rows (fun row => portMass row u) := by
  let f (x : α) := mass (u x)
  let h (x : α) (row : List α) := total row (fun y => f x * delta x y)
  have e (x : α) : mass (u x) * degree rows x = total rows (h x) := by
    simp only [degree, h, f, total_scale]
  simp only [e]
  rw [total_swap vs rows h]
  apply total_congr
  intro row hr
  unfold h portMass
  rw [total_swap vs row (fun x y => f x * delta x y)]
  exact total_congr _ _ _ (fun y hy => delta_eval vs f y unique (closed row hr y hy))

def inputLoss (vs : List α) (rows : List (List α)) (u : α → Amp) :=
  total vs (fun x => (3 - degree rows x) * mass (u x))

def rowLoss (rows : List (List α)) (u : α → Amp) :=
  total rows (fun row => (3 - (row.length : Int)) * portMass row u)

def defect (vs : List α) (rows : List (List α)) (u : α → Amp) :=
  9 * portMass vs u - total rows (fun row => mass (incoming row u))

/-- Equation (3), with the column degree and row degree distinguished.
For symmetric incidence these are the two occurrences of d in the note. -/
theorem defect_identity (vs : List α) (rows : List (List α)) (u : α → Amp)
    (unique : vs.Nodup) (closed : Closed vs rows) :
    defect vs rows u = 3 * inputLoss vs rows u + rowLoss rows u +
      total rows (pairLoss u) := by
  have left : inputLoss vs rows u = 3 * portMass vs u - total rows (fun row => portMass row u) := by
    unfold inputLoss
    simp only [Int.sub_mul, total_sub, total_scale]
    rw [← mass_count vs rows u unique closed]
    unfold portMass
    simp only [Int.mul_comm]
  have right : rowLoss rows u + total rows (pairLoss u) =
      3 * total rows (fun row => portMass row u) -
        total rows (fun row => mass (incoming row u)) := by
    unfold rowLoss
    rw [show pairLoss u = (fun row => row.length * portMass row u - mass (incoming row u))
      from funext fun row => (port_variance u row).symm]
    simp only [Int.sub_mul, total_sub, total_scale]
    omega
  unfold defect
  omega

/-- The sum of all pair differences is controlled by the global
defect. In particular the squared differences on permanent pairs are
included even at rows with no mobile contact. -/
theorem controls_pairs (vs : List α) (rows : List (List α)) (u : α → Amp)
    (unique : vs.Nodup) (closed : Closed vs rows)
    (inBound : ∀ x ∈ vs, degree rows x ≤ 3)
    (outBound : ∀ row ∈ rows, row.length ≤ 3) :
    total rows (pairLoss u) ≤ defect vs rows u := by
  rw [defect_identity vs rows u unique closed]
  have l : 0 ≤ inputLoss vs rows u := by
    apply total_nonneg
    intro x hx
    exact Int.mul_nonneg (by have := inBound x hx; omega) (mass_nonneg _)
  have r : 0 ≤ rowLoss rows u := by
    apply total_nonneg
    intro row hr
    exact Int.mul_nonneg (by have := outBound row hr; omega)
      (total_nonneg _ _ (fun _ _ => mass_nonneg _))
  omega

theorem contraction (vs : List α) (rows : List (List α)) (u : α → Amp)
    (unique : vs.Nodup) (closed : Closed vs rows)
    (inBound : ∀ x ∈ vs, degree rows x ≤ 3)
    (outBound : ∀ row ∈ rows, row.length ≤ 3) :
    total rows (fun row => mass (incoming row u)) ≤ 9 * portMass vs u := by
  have h := controls_pairs vs rows u unique closed inBound outBound
  have p := total_nonneg rows (pairLoss u) (fun x _ => pairLoss_nonneg u x)
  unfold defect at h
  omega

end Incidence

namespace Line

/-- The sheared coordinates retain k. In particular the inverse is
defined before any passage to a finite window or limit. -/
def lift (p : Int × Int) := (p.1, p.1 + p.2)
def lower (p : Int × Int) := (p.1, p.2 - p.1)

theorem coordinates (p : Int × Int) : lower (lift p) = p ∧ lift (lower p) = p := by
  obtain ⟨k,x⟩ := p
  simp [lower, lift] <;> omega

theorem hop (k x d : Int) : lift (k+d,x) = (k+d, k+x+d) := by
  simp [lift]; omega

def clip (b q : Int) := max (-b) (min b q)
def shift (m b r : Int) := clip b ((r-1)/m)
def mobile (m b r : Int) := r + shift m b r

theorem mobile_lift (m b k x : Int) :
    lift (k, x + clip b ((k+x-1)/m)) = (k, mobile m b (k+x)) := by
  simp [lift, mobile, shift, Int.add_assoc]

/-- Three times the black correction in (6). -/
def center3 (m b r : Int) := 1 + shift m b r

theorem barycenter (m b r : Int) :
    let c := center3 m b r
    (0-c) + (3-c) + (3*shift m b r-c) = 0 := by
  unfold center3; omega

variable {m b j r s : Int}

theorem clip_bounds (q : Int) (hb : 0 ≤ b) :
    -b ≤ clip b q ∧ clip b q ≤ b := by unfold clip; omega

theorem clip_inside (l : -b ≤ j) (h : j ≤ b) : clip b j = j := by
  unfold clip; omega

theorem monotone (hm : 0 < m) (h : r ≤ s) : shift m b r ≤ shift m b s := by
  have e : (r-1)/m ≤ (s-1)/m := Int.ediv_le_ediv hm (by omega)
  unfold shift clip; omega

theorem strictly_increasing (hm : 0 < m) (h : r < s) :
    mobile m b r < mobile m b s := by
  have e := monotone (b:=b) hm (Int.le_of_lt h)
  unfold mobile; omega

theorem floor_eq (hm : 0 < m) (l : j*m ≤ r) (h : r < (j+1)*m) : r/m = j := by
  have lo := (Int.le_ediv_iff_mul_le hm).mpr l
  have hi := (Int.ediv_lt_iff_lt_mul hm).mpr h
  omega

/-- Adjacent black rows on either side of a seam skip exactly jN. -/
theorem seam (hm : 0 < m) (l : -b < j) (h : j ≤ b) :
    shift m b (j*m) = j-1 ∧ shift m b (j*m+1) = j ∧
    mobile m b (j*m) = j*(m+1)-1 ∧ mobile m b (j*m+1) = j*(m+1)+1 := by
  have first : shift m b (j*m) = j-1 := by
    unfold shift
    have e : (j*m-1)/m = j-1 := by
      apply floor_eq hm
      · rw [Int.sub_mul,Int.one_mul]; omega
      · rw [show j-1+1=j by omega]; omega
    rw [e]; exact clip_inside (by omega) (by omega)
  have second : shift m b (j*m+1) = j := by
    unfold shift
    have e : (j*m+1-1)/m = j := by
      apply floor_eq hm
      · omega
      · rw [Int.add_mul,Int.one_mul]; omega
    rw [e]; exact clip_inside (by omega) h
  refine ⟨first, second, ?_⟩
  unfold mobile
  rw [first,second, Int.mul_add, Int.mul_one]
  omega

theorem seam_near_hole (l : -b < j) (h : j ≤ b) (m : Int) :
    let a := j*(m+1)
    a-(b+1) ≤ j*m ∧ j*m+1 ≤ a+(b+1) := by
  simp only [Int.mul_add, Int.mul_one]; omega

theorem gap (hm : 0 < m) (l : -b < j) (h : j ≤ b) (r : Int) :
    mobile m b r ≠ j*(m+1) := by
  obtain ⟨_,_,a,c⟩ := seam hm l h
  by_cases e : r ≤ j*m
  · have p := monotone (b:=b) hm e
    unfold mobile at *
    omega
  · have p := monotone (b:=b) hm (show j*m+1 ≤ r by omega)
    unfold mobile at *
    omega

/-- Candidate preimage of an arbitrary white address, on or off the
clipped tails. The same formula covers negative table positions. -/
def preimage (m b y : Int) := y - clip b (y/(m+1))

def Hole (m b y : Int) := ∃ j, -b < j ∧ j ≤ b ∧ y = j*(m+1)

theorem inverse_off_holes (hm : 0 < m) (hb : 0 ≤ b) {y : Int}
    (good : ¬ Hole m b y) : mobile m b (preimage m b y) = y := by
  let t := y / (m+1)
  have hp : 0 < m+1 := by omega
  have lo : t*(m+1) ≤ y := (Int.le_ediv_iff_mul_le hp).mp (Int.le_refl _)
  have hi : y < (t+1)*(m+1) := (Int.ediv_lt_iff_lt_mul hp).mp (by change t < t+1; omega)
  have e : shift m b (y - clip b t) = clip b t := by
    by_cases l : t ≤ -b
    · have c : clip b t = -b := by unfold clip; omega
      rw [c]
      have hi' : y < (-b+1)*(m+1) := Int.lt_of_lt_of_le hi
        (Int.mul_le_mul_of_nonneg_right (by omega) (by omega))
      have q : (y - -b - 1)/m < -b+1 := by
        apply (Int.ediv_lt_iff_lt_mul hm).mpr
        rw [Int.mul_add, Int.mul_one] at hi'
        omega
      unfold shift clip
      omega
    · by_cases h : b ≤ t
      · have c : clip b t = b := by unfold clip; omega
        rw [c]
        have ge : b*(m+1) ≤ y := Int.le_trans
          (Int.mul_le_mul_of_nonneg_right h (by omega)) lo
        have ne : y ≠ b*(m+1) := by
          intro eq
          by_cases z : b = 0
          · have tg : t < 1 := by
              apply (Int.ediv_lt_iff_lt_mul hp).mpr
              rw [eq,z,Int.zero_mul,Int.one_mul]; omega
            omega
          · exact good ⟨b, by omega, Int.le_refl _, eq⟩
        have q : b ≤ (y - b - 1)/m := by
          apply (Int.le_ediv_iff_mul_le hm).mpr
          rw [Int.mul_add, Int.mul_one] at ge ne
          omega
        unfold shift clip; omega
      · have c : clip b t = t := clip_inside (by omega) (by omega)
        rw [c]
        have ne : y ≠ t*(m+1) := fun e => good ⟨t, by omega, by omega, e⟩
        have q : (y-t-1)/m = t := by
          apply floor_eq hm
          · rw [Int.mul_add, Int.mul_one] at lo ne; omega
          · rw [Int.mul_add, Int.mul_one] at hi; omega
        unfold shift
        rw [q, c]
  change y - clip b t + shift m b (y - clip b t) = y
  omega

/-- The missing white sites are exactly jN for -b < j ≤ b. -/
theorem missing_iff (hm : 0 < m) (hb : 0 ≤ b) (y : Int) :
    (¬ ∃ x, mobile m b x = y) ↔ Hole m b y := by
  constructor
  · intro absent
    by_cases h : Hole m b y
    · exact h
    · exact False.elim (absent ⟨_, inverse_off_holes hm hb h⟩)
  · rintro ⟨t,l,h,rfl⟩ ⟨x,hx⟩
    exact gap hm l h x hx

theorem seam_iff (hm : 0 < m) (r : Int) :
    shift m b r ≠ shift m b (r+1) ↔
      ∃ j, -b < j ∧ j ≤ b ∧ r = j*m := by
  constructor
  · intro ne
    let t := r / m
    have f : (r-1)/m < t := by
      have p : (r-1)/m ≤ t := Int.ediv_le_ediv hm (by omega)
      change clip b ((r-1)/m) ≠ clip b ((r+1-1)/m) at ne
      rw [show r+1-1 = r by omega] at ne
      change clip b ((r-1)/m) ≠ clip b t at ne
      have h : (r-1)/m ≠ t := fun e => ne (congrArg (clip b) e)
      omega
    have p : t*m ≤ r := (Int.le_ediv_iff_mul_le hm).mp (Int.le_refl _)
    have q : r-1 < t*m := (Int.ediv_lt_iff_lt_mul hm).mp f
    have eq : r = t*m := by omega
    have d : (r-1)/m = t-1 := by
      apply floor_eq hm
      · rw [Int.sub_mul, Int.one_mul]; omega
      · rw [show t-1+1=t by omega]; omega
    refine ⟨t, ?_, ?_, eq⟩ <;>
      unfold shift at ne <;> rw [d, show r+1-1=r by omega] at ne <;>
      change clip b (t-1) ≠ clip b t at ne <;> unfold clip at ne <;> omega
  · rintro ⟨t,l,h,rfl⟩
    obtain ⟨a,c,_,_⟩ := seam hm l h
    omega

end Line

namespace Ring

variable {m k x y : Int}

/-- Physical mobile endpoint in white coordinates, represented in [0,N).
Only claimants 1 ≤ x ≤ m occur. -/
def target (m k x : Int) := (x + (k+x-1)/m) % (m+1)

def vacancy (m k : Int) := (-k) % (m+1)

/-- Adding the signed table coordinate removes the changing origin.
The new endpoint is 1 plus an ordinary remainder modulo N-1. -/
theorem relative (hm : 0 < m) (k x : Int) :
    (k + target m k x) % (m+1) = (k+x-1)%m + 1 := by
  let z := k+x-1
  have a := Int.emod_add_mul_ediv z m
  rw [Int.mul_comm m] at a
  have eq : k+(x+(k+x-1)/m) = (z%m+1) + (z/m)*(m+1) := by
    rw [Int.mul_add, Int.mul_one]
    change k + (x + z / m) = _
    have ez : z = k+x-1 := rfl
    omega
  unfold target
  rw [Int.add_emod_emod, eq, Int.add_mul_emod_self_right]
  exact Int.emod_eq_of_lt (by have := Int.emod_nonneg z (Int.ne_of_gt hm); omega)
    (by have := Int.emod_lt_of_pos z hm; omega)

theorem relative_zero (m k : Int) :
    (k+vacancy m k)%(m+1) = 0 := by
  unfold vacancy
  rw [Int.add_emod_emod, show k + -k = 0 by omega, Int.zero_emod]

theorem avoids_hole (hm : 0 < m) (k x : Int) : target m k x ≠ vacancy m k := by
  intro e
  have r := relative hm k x
  rw [e, relative_zero] at r
  have h := Int.emod_nonneg (k+x-1) (Int.ne_of_gt hm)
  omega

theorem canonical_shift (m k x : Int) :
    ((k+x)%m - k)%m = x%m := by
  rw [Int.emod_sub_emod, show k+x-k = x by omega]

theorem injective (hm : 0 < m) (lx : 1 ≤ x) (hx : x ≤ m)
    (ly : 1 ≤ y) (hy : y ≤ m) (e : target m k x = target m k y) : x = y := by
  have l := relative hm k x
  have h := relative hm k y
  rw [e] at l
  have r : (k+(x-1))%m = (k+(y-1))%m := by
    rw [show k+(x-1)=k+x-1 by omega, show k+(y-1)=k+y-1 by omega]
    omega
  have c := canonical_shift m k (x-1)
  rw [r,canonical_shift, Int.emod_eq_of_lt (a:=y-1) (by omega) (by omega),
    Int.emod_eq_of_lt (a:=x-1) (by omega) (by omega)] at c
  omega

def claimant (m k y : Int) := (((k+y)%(m+1)-1-k)%m)+1

theorem claimant_bounds (hm : 0 < m) (k y : Int) :
    1 ≤ claimant m k y ∧ claimant m k y ≤ m := by
  let p := (k+y)%(m+1)-1-k
  have l := Int.emod_nonneg p (Int.ne_of_gt hm)
  have h := Int.emod_lt_of_pos p hm
  change 1 ≤ p%m+1 ∧ p%m+1 ≤ m
  omega

theorem covers (hm : 0 < m) (ly : 0 ≤ y) (hy : y ≤ m) (ne : y ≠ vacancy m k) :
    target m k (claimant m k y) = y := by
  let z := (k+y)%(m+1)
  have hn : 0 < m+1 := by omega
  have l : 0 ≤ z := Int.emod_nonneg (k+y) (Int.ne_of_gt hn)
  have u : z < m+1 := Int.emod_lt_of_pos (k+y) hn
  have low : 1 ≤ z := by
    by_cases e : z = 0
    · have c := canonical_shift (m+1) k y
      change (z-k)%(m+1) = _ at c
      rw [e, Int.zero_sub, Int.emod_eq_of_lt ly (by omega)] at c
      exact False.elim (ne c.symm)
    · omega
  have rel : (k+target m k (claimant m k y))%(m+1) = z := by
    rw [relative hm]
    change (k+((z-1-k)%m+1)-1)%m+1 = z
    rw [show k+((z-1-k)%m+1)-1 = k + (z-1-k)%m by omega,
      Int.add_emod_emod, show k+(z-1-k) = z-1 by omega,
      Int.emod_eq_of_lt (a:=z-1) (by omega) (by omega)]
    omega
  have c := canonical_shift (m+1) k (target m k (claimant m k y))
  rw [rel, show z = (k+y)%(m+1) from rfl, canonical_shift,
    Int.emod_eq_of_lt ly (by omega)] at c
  unfold target at *
  simpa only [Int.emod_emod] using c.symm

/-- The two colors use different constructors, including when the
black and white vacancies have identical numerical coordinates. -/
inductive Site where
  | black (x : Int)
  | white (x : Int)
  deriving DecidableEq

open Site

def valid (m : Int) : Site → Prop
  | black x | white x => 0 ≤ x ∧ x ≤ m

def ports (m k : Int) : Site → List Site
  | black x => white x :: white ((x+1)%(m+1)) ::
      (if x = 0 then [] else [white (target m k x)])
  | white y => black y :: black ((y-1)%(m+1)) ::
      (if y = vacancy m k then [] else [black (claimant m k y)])

variable {m k : Int} {vs : List Site}

theorem bounds (hm : 0 < m) (x : Int) : 0 ≤ x%(m+1) ∧ x%(m+1) ≤ m := by
  have p : 0 < m+1 := by omega
  have h := Int.emod_lt_of_pos x p
  exact ⟨Int.emod_nonneg _ (Int.ne_of_gt p), by omega⟩

theorem ports_valid (hm : 0 < m) (k : Int) {x : Site} (ok : valid m x) :
    ∀ y ∈ ports m k x, valid m y := by
  cases x with
  | black x =>
    unfold ports
    intro y hy
    rcases List.mem_cons.mp hy with e|hy
    · subst y; exact ok
    rcases List.mem_cons.mp hy with e|hy
    · subst y; exact bounds hm _
    split at hy
    · simp at hy
    · rw [List.mem_singleton.mp hy]
      exact bounds hm _
  | white x =>
    unfold ports
    intro y hy
    rcases List.mem_cons.mp hy with e|hy
    · subst y; exact ok
    rcases List.mem_cons.mp hy with e|hy
    · subst y; exact bounds hm _
    split at hy
    · simp at hy
    · rw [List.mem_singleton.mp hy]
      have p := claimant_bounds hm k x
      change 0 ≤ claimant m k x ∧ claimant m k x ≤ m
      omega

theorem permanent_reciprocal {x y : Int} (lx : 0 ≤ x) (hx : x ≤ m)
    (ly : 0 ≤ y) (hy : y ≤ m) :
    y = (x+1)%(m+1) ↔ x = (y-1)%(m+1) := by
  constructor
  · intro e
    rw [e, Int.emod_sub_emod, show x+1-1=x by omega, Int.emod_eq_of_lt lx (by omega)]
  · intro e
    rw [e, Int.emod_add_emod, show y-1+1=y by omega, Int.emod_eq_of_lt ly (by omega)]

theorem mobile_reciprocal (hm : 0 < m) {x y : Int} (lx : 0 ≤ x) (hx : x ≤ m)
    (ly : 0 ≤ y) (hy : y ≤ m) :
    (x ≠ 0 ∧ y = target m k x) ↔ (y ≠ vacancy m k ∧ x = claimant m k y) := by
  constructor
  · rintro ⟨ne,e⟩
    have ok : y ≠ vacancy m k := e ▸ avoids_hole hm k x
    have b := claimant_bounds hm k y
    exact ⟨ok, injective hm (by omega) hx b.1 b.2 (e.symm.trans (covers hm ly hy ok).symm)⟩
  · rintro ⟨ne,e⟩
    have b := claimant_bounds hm k y
    exact ⟨by omega, by rw [e, covers hm ly hy ne]⟩

theorem cross_count (hm : 0 < m) {x y : Int} (lx : 0 ≤ x) (hx : x ≤ m)
    (ly : 0 ≤ y) (hy : y ≤ m) :
    total (ports m k (black x)) (delta (white y)) =
      total (ports m k (white y)) (delta (black x)) := by
  have p := permanent_reciprocal lx hx ly hy
  have d := mobile_reciprocal (k:=k) hm lx hx ly hy
  have base : delta (white y) (white x) = delta (black x) (black y) := by
    simp only [delta, Site.white.injEq, Site.black.injEq]
    split <;> split <;> omega
  have second : delta (white y) (white ((x+1)%(m+1))) =
      delta (black x) (black ((y-1)%(m+1))) := by
    simp only [delta, Site.white.injEq, Site.black.injEq, p]
  have l : total (if x = 0 then [] else [white (target m k x)]) (delta (white y)) =
      if x ≠ 0 ∧ y = target m k x then 1 else 0 := by
    by_cases e : x = 0 <;> simp [e, delta]
  have r : total (if y = vacancy m k then [] else [black (claimant m k y)]) (delta (black x)) =
      if y ≠ vacancy m k ∧ x = claimant m k y then 1 else 0 := by
    by_cases e : y = vacancy m k <;> simp [e, delta]
  simp only [ports, total_cons, base, second, l, r, d]

theorem reciprocal (hm : 0 < m) {x y : Site} (lx : valid m x) (ly : valid m y) :
    total (ports m k x) (delta y) = total (ports m k y) (delta x) := by
  cases x <;> cases y
  · simp only [ports]; split <;> split <;> simp [total, delta]
  · exact cross_count hm lx.1 lx.2 ly.1 ly.2
  · exact (cross_count hm ly.1 ly.2 lx.1 lx.2).symm
  · simp only [ports]; split <;> split <;> simp [total, delta]

/-- Arbitrary enumeration order with every legal address exactly once. -/
structure Listing (m : Int) (vs : List Site) : Prop where
  unique : vs.Nodup
  all : ∀ x, x ∈ vs ↔ valid m x

theorem total_map {α β : Type} (xs : List α) (g : α → β) (f : β → Int) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by simp [total, Function.comp_def]

theorem closed_ports (hm : 0 < m) (e : Listing m vs) :
    Closed vs (vs.map (ports m k)) := by
  intro row hr y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  exact (e.all y).mpr (ports_valid hm k ((e.all x).mp hx) y hy)

theorem column_degree (hm : 0 < m) (e : Listing m vs) {x : Site} (hx : x ∈ vs) :
    degree (vs.map (ports m k)) x = (ports m k x).length := by
  unfold degree
  rw [total_map]
  rw [total_congr vs _ (fun y => total (ports m k x) (delta y))
    (fun y hy => reciprocal hm ((e.all y).mp hy) ((e.all x).mp hx))]
  rw [total_swap vs (ports m k x) delta]
  have unit (y : Site) (hy : y ∈ ports m k x) : total vs (fun z => delta z y) = 1 := by
    have ok := (e.all y).mpr (ports_valid hm k ((e.all x).mp hx) y hy)
    simpa using delta_eval vs (fun _ => 1) y e.unique ok
  rw [total_congr (ports m k x) _ (fun _ => 1) unit, total_const, Int.mul_one]

theorem deficit_count (m k : Int) (x : Site) :
    3 - ((ports m k x).length : Int) =
      delta x (black 0) + delta x (white (vacancy m k)) := by
  cases x <;> simp only [ports] <;> split <;> simp_all [delta]

theorem deficit_support (hm : 0 < m) (e : Listing m vs) (k : Int) (f : Site → Int) :
    total vs (fun x => (3 - ((ports m k x).length : Int)) * f x) =
      f (black 0) + f (white (vacancy m k)) := by
  have h₁ : black 0 ∈ vs := (e.all _).mpr (show 0 ≤ (0:Int) ∧ 0 ≤ m by omega)
  have h₂ : white (vacancy m k) ∈ vs := (e.all _).mpr (bounds hm _)
  simp only [deficit_count, Int.add_mul, total_add]
  rw [← delta_eval vs f (black 0) e.unique h₁,
      ← delta_eval vs f (white (vacancy m k)) e.unique h₂]
  simp only [Int.mul_comm]

/-- Only the amplitudes on the two missing endpoints enter the first
sum in (3). The second sum, over input ports of deficient rows, is a
different term. -/
theorem two_inputs (hm : 0 < m) (e : Listing m vs) (k : Int) (u : Site → Amp) :
    inputLoss vs (vs.map (ports m k)) u = mass (u (black 0)) + mass (u (white (vacancy m k))) := by
  unfold inputLoss
  rw [total_congr vs _ (fun x => (3 - ((ports m k x).length : Int)) * mass (u x))
    (fun x hx => by rw [column_degree hm e hx])]
  exact deficit_support hm e k (fun x => mass (u x))

theorem two_rows (hm : 0 < m) (e : Listing m vs) (k : Int) (u : Site → Amp) :
    rowLoss (vs.map (ports m k)) u =
      portMass (ports m k (black 0)) u + portMass (ports m k (white (vacancy m k))) u := by
  unfold rowLoss
  rw [total_map]
  exact deficit_support hm e k (fun x => portMass (ports m k x) u)

/-- Specialization of the full quadratic form to a physical ring. -/
theorem ring_defect (hm : 0 < m) (e : Listing m vs) (k : Int) (u : Site → Amp) :
    defect vs (vs.map (ports m k)) u =
      3 * (mass (u (black 0)) + mass (u (white (vacancy m k)))) +
      (portMass (ports m k (black 0)) u + portMass (ports m k (white (vacancy m k))) u) +
      total (vs.map (ports m k)) (pairLoss u) := by
  rw [defect_identity _ _ _ e.unique (closed_ports hm e), two_inputs hm e, two_rows hm e]

/-- A canonical listing, indexed by one less than the ring size. -/
def sites : Nat → List Site
  | 0 => [black 0, white 0]
  | n+1 => black (n+1) :: white (n+1) :: sites n

theorem listing (n : Nat) : Listing n (sites n) := by
  induction n with
  | zero =>
    constructor
    · simp [sites, List.nodup_cons]
    · intro x
      cases x <;> simp [sites, valid] <;> omega
  | succ n ih =>
    constructor
    · rw [sites, List.nodup_cons, List.nodup_cons, List.mem_cons, ih.all, ih.all]
      simp [valid, ih.unique]; omega
    · intro x
      rw [sites, List.mem_cons, List.mem_cons, ih.all]
      cases x <;> simp [valid] <;> omega

/-- Completing the matching by the absent edge gives an independent
way to identify exactly which two amplitudes enter the operator change. -/
def filled (m k : Int) (x : Site) :=
  if x = black 0 then white (vacancy m k) :: ports m k x
  else if x = white (vacancy m k) then black 0 :: ports m k x
  else ports m k x

def change (m k : Int) (u : Site → Amp) (x : Site) :=
  minus (incoming (filled m k x) u) (incoming (ports m k x) u)

theorem changed_coordinates (m k : Int) (u : Site → Amp) (x : Site) :
    change m k u x =
      if x = black 0 then u (white (vacancy m k))
      else if x = white (vacancy m k) then u (black 0)
      else ⟨0,0⟩ := by
  unfold change filled
  split
  · rw [incoming_cons]; simp [minus, plus]
  · split
    · rw [incoming_cons]; simp [minus, plus]
    · simp [minus]

theorem change_norm (hm : 0 < m) (e : Listing m vs) (k : Int) (u : Site → Amp) :
    portMass vs (change m k u) = mass (u (black 0)) + mass (u (white (vacancy m k))) := by
  have h₁ : black 0 ∈ vs := (e.all _).mpr (show 0 ≤ (0:Int) ∧ 0 ≤ m by omega)
  have h₂ : white (vacancy m k) ∈ vs := (e.all _).mpr (bounds hm _)
  let f := fun (_ : Site) => mass (u (black 0))
  let g := fun (_ : Site) => mass (u (white (vacancy m k)))
  have h (x : Site) : mass (change m k u x) =
      f x * delta x (white (vacancy m k)) + g x * delta x (black 0) := by
    rw [changed_coordinates]
    by_cases a : x = black 0
    · simp [a, f, g, delta]
    · by_cases b : x = white (vacancy m k)
      · simp [b, f, g, delta]
      · simp [a, b, delta, mass]
  unfold portMass
  simp only [h, total_add]
  rw [delta_eval vs f _ e.unique h₂, delta_eval vs g _ e.unique h₁]

/-- Squared differences on the permanent ports, one per row on each
color. -/
def gradient (m : Int) (u : Site → Amp) : Site → Int
  | black x => mass (minus (u (white x)) (u (white ((x+1)%(m+1)))))
  | white y => mass (minus (u (black y)) (u (black ((y-1)%(m+1)))))

theorem permanent_bound (m k : Int) (u : Site → Amp) (x : Site) :
    gradient m u x ≤ pairLoss u (ports m k x) := by
  have aux (y z : Site) (rest : List Site) :
      mass (minus (u y) (u z)) ≤ pairLoss u (y::z::rest) := by
    rw [pairLoss, total_cons]
    have p := pairLoss_nonneg u (z :: rest)
    have q := total_nonneg rest (fun w => mass (minus (u y) (u w))) (fun _ _ => mass_nonneg _)
    omega
  cases x <;> apply aux

theorem control (hm : 0 < m) (e : Listing m vs) (k : Int) (u : Site → Amp) :
    3 * (mass (u (black 0)) + mass (u (white (vacancy m k)))) +
      mass (u (black (vacancy m k))) + total vs (gradient m u) ≤
      defect vs (vs.map (ports m k)) u := by
  rw [ring_defect hm e, total_map]
  have g : total vs (gradient m u) ≤ total vs (fun x => pairLoss u (ports m k x)) := by
    have p := total_nonneg vs (fun x => pairLoss u (ports m k x) - gradient m u x)
      (fun x _ => by have := permanent_bound m k u x; omega)
    rw [total_sub] at p
    omega
  have l : 0 ≤ portMass (ports m k (black 0)) u := total_nonneg _ _ (fun _ _ => mass_nonneg _)
  have r : mass (u (black (vacancy m k))) ≤ portMass (ports m k (white (vacancy m k))) u := by
    simp only [ports, portMass, total_cons, ↓reduceIte, total_nil]
    have p := mass_nonneg (u (black ((vacancy m k-1)%(m+1))))
    omega
  omega

theorem physical_ring (n : Nat) (hn : 0 < n) (k : Int) (u : Site → Amp) :
    3 * portMass (sites n) (change n k u) +
      mass (u (black (vacancy n k))) + total (sites n) (gradient n u) ≤
      defect (sites n) ((sites n).map (ports n k)) u := by
  have hm : 0 < (n : Int) := by omega
  rw [change_norm hm (listing n)]
  exact control hm (listing n) k u

/-! ## One edit between consecutive tables -/

/-- The sole claimant changing its mobile contact in k → k+1. -/
def moving (m k : Int) := m - k%m

theorem moving_bounds (hm : 0 < m) (k : Int) :
    1 ≤ moving m k ∧ moving m k ≤ m := by
  have a := Int.emod_nonneg k (Int.ne_of_gt hm)
  have c := Int.emod_lt_of_pos k hm
  unfold moving; omega

theorem successive_offsets (hm : 0 < m) (k : Int) {x : Int}
    (lo : 1 ≤ x) (hi : x ≤ m) :
    (k+x-1)/m = k/m + (if moving m k < x then 1 else 0) ∧
    (k+1+x-1)/m = k/m + (if moving m k ≤ x then 1 else 0) := by
  have l := Int.emod_nonneg k (Int.ne_of_gt hm)
  have h := Int.emod_lt_of_pos k hm
  have eq := Int.emod_add_mul_ediv k m
  rw [Int.mul_comm m] at eq
  unfold moving
  constructor <;> split <;> apply Line.floor_eq hm <;>
    simp only [Int.add_mul, Int.one_mul, Int.zero_mul] <;> omega

theorem stationary (hm : 0 < m) (k : Int) {x : Int} (lo : 1 ≤ x) (hi : x ≤ m)
    (ne : x ≠ moving m k) : target m (k+1) x = target m k x := by
  obtain ⟨a,c⟩ := successive_offsets hm k lo hi
  unfold target
  rw [a,c]; split <;> split <;> first | rfl | omega

/-- At the active row, the old and new white addresses are the new
and old vacancies, respectively. This includes negative k. -/
theorem endpoint_swap (hm : 0 < m) (k : Int) :
    target m k (moving m k) = vacancy m (k+1) ∧
    target m (k+1) (moving m k) = vacancy m k := by
  obtain ⟨l,h⟩ := moving_bounds hm k
  obtain ⟨a,c⟩ := successive_offsets hm k l h
  have e := Int.emod_add_mul_ediv k m
  rw [Int.mul_comm m] at e
  have p : moving m k + (k/m + 0) = -(k+1) + (k/m+1)*(m+1) := by
    unfold moving
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  have q : moving m k + (k/m + 1) = -k + (k/m+1)*(m+1) := by omega
  unfold target vacancy
  rw [a,c, ite_eq_right (show ¬moving m k < moving m k by omega),
      ite_eq_left (Int.le_refl _), p,q,Int.add_mul_emod_self_right,Int.add_mul_emod_self_right]
  exact ⟨rfl,rfl⟩

theorem distinct_vacancies (hm : 0 < m) (k : Int) :
    vacancy m k ≠ vacancy m (k+1) := by
  intro eq
  exact avoids_hole hm k (moving m k) ((endpoint_swap hm k).1.trans eq.symm)

theorem other_claimant (hm : 0 < m) {y : Int} (lo : 0 ≤ y) (hi : y ≤ m)
    (old : y ≠ vacancy m k) (new : y ≠ vacancy m (k+1)) :
    claimant m (k+1) y = claimant m k y := by
  obtain ⟨a,c⟩ := claimant_bounds hm k y
  have ne : claimant m k y ≠ moving m k := by
    intro h
    have e := covers hm lo hi old
    rw [h,(endpoint_swap hm k).1] at e
    exact new e.symm
  obtain ⟨d,g⟩ := claimant_bounds hm (k+1) y
  exact injective hm d g a c
    ((covers hm lo hi new).trans ((stationary hm k a c ne).trans (covers hm lo hi old)).symm)

/-- Strip the common row phase ±i from both tables. -/
def edit (m k : Int) (u : Site → Amp) (x : Site) :=
  minus (incoming (ports m (k+1) x) u) (incoming (ports m k x) u)

theorem edit_black (hm : 0 < m) (k : Int) (u : Site → Amp) {x : Int}
    (lo : 0 ≤ x) (hi : x ≤ m) :
    edit m k u (black x) =
    if x = moving m k then minus (u (white (vacancy m k))) (u (white (vacancy m (k+1))))
    else ⟨0,0⟩ := by
  by_cases h : x = moving m k
  · have p := (moving_bounds hm k).1
    have nz : x ≠ 0 := by omega
    rw [ite_eq_left h]
    simp only [edit, ports, ite_eq_right nz]
    rw [h, (endpoint_swap hm k).1, (endpoint_swap hm k).2]
    simp only [incoming, minus, total_cons, total_nil, Amp.mk.injEq]; omega
  · rw [ite_eq_right h]
    by_cases z : x = 0
    · simp [edit, ports, z, minus]
    · simp [edit, ports, z, stationary hm k (by omega : 1 ≤ x) hi h, minus]

theorem edit_white (hm : 0 < m) (k : Int) (u : Site → Amp) {y : Int}
    (lo : 0 ≤ y) (hi : y ≤ m) :
    edit m k u (white y) =
    if y = vacancy m k then u (black (moving m k))
    else if y = vacancy m (k+1) then minus ⟨0,0⟩ (u (black (moving m k)))
    else ⟨0,0⟩ := by
  obtain ⟨a,b⟩ := moving_bounds hm k
  have ne := distinct_vacancies hm k
  by_cases old : y = vacancy m k
  · have new : y ≠ vacancy m (k+1) := fun e => ne (old.symm.trans e)
    have p := ((mobile_reciprocal (k:=k+1) hm (by omega : 0 ≤ moving m k) b lo hi).mp
      ⟨by omega, old.trans (endpoint_swap hm k).2.symm⟩).2
    simp only [edit, ports, ite_eq_left old, ite_eq_right new, ← p, incoming, minus,
      total_cons, total_nil]
    rw [show u (black (moving m k)) = ⟨(u (black (moving m k))).re,
      (u (black (moving m k))).im⟩ from rfl]
    simp only [Amp.mk.injEq]; omega
  · by_cases new : y = vacancy m (k+1)
    · have p := ((mobile_reciprocal (k:=k) hm (by omega : 0 ≤ moving m k) b lo hi).mp
        ⟨by omega, new.trans (endpoint_swap hm k).1.symm⟩).2
      simp only [edit, ports, ite_eq_right old, ite_eq_left new, ← p, incoming, minus,
        total_cons, total_nil, Amp.mk.injEq]
      omega
    · simp [edit, ports, ite_eq_right old, ite_eq_right new, other_claimant hm lo hi old new, minus]

theorem mass_neg (v : Amp) : mass (minus ⟨0,0⟩ v) = mass v := by
  simp [minus, mass, Int.neg_mul, Int.mul_neg]

/-- The edit acts on three sites. Only two input combinations matter,
one black amplitude and one white difference. -/
theorem edit_norm (hm : 0 < m) (e : Listing m vs) (k : Int) (u : Site → Amp) :
    portMass vs (edit m k u) =
    mass (minus (u (white (vacancy m k))) (u (white (vacancy m (k+1))))) +
      2 * mass (u (black (moving m k))) := by
  let f := fun (_ : Site) =>
    mass (minus (u (white (vacancy m k))) (u (white (vacancy m (k+1)))))
  let g := fun (_ : Site) => mass (u (black (moving m k)))
  have mv := moving_bounds hm k
  have h₁ : black (moving m k) ∈ vs := (e.all _).mpr
    (show 0 ≤ moving m k ∧ moving m k ≤ m by omega)
  have h₂ : white (vacancy m k) ∈ vs := (e.all _).mpr (bounds hm _)
  have h₃ : white (vacancy m (k+1)) ∈ vs := (e.all _).mpr (bounds hm _)
  have point (x : Site) (hx : x ∈ vs) : mass (edit m k u x) =
      f x * delta x (black (moving m k)) +
      g x * delta x (white (vacancy m k)) +
      g x * delta x (white (vacancy m (k+1))) := by
    have v := (e.all _).mp hx
    cases x with
    | black x =>
      rw [edit_black hm k u v.1 v.2]
      split <;> rename_i t <;> simp [t, delta, f, mass]
    | white y =>
      rw [edit_white hm k u v.1 v.2]
      by_cases z : y = vacancy m k
      · simp [z, delta, g, distinct_vacancies hm k]
      · by_cases w : y = vacancy m (k+1)
        · have a := (distinct_vacancies hm k).symm
          simp [w, a, delta, mass_neg, g]
        · simp [z, w, delta, mass]
  unfold portMass
  rw [total_congr _ _ _ point, total_add, total_add, delta_eval vs f _ e.unique h₁,
    delta_eval vs g _ e.unique h₂, delta_eval vs g _ e.unique h₃]
  unfold f g
  omega

/-- Relative coordinates of all three potentially affected output sites
at the earlier table. -/
theorem edit_coordinates (m k : Int) :
    (k+vacancy m k)%(m+1) = 0 ∧
    (k+vacancy m (k+1))%(m+1) = (-1)%(m+1) ∧
    (k+moving m k)%(m+1) = (- (k/m) - 1)%(m+1) := by
  refine ⟨relative_zero _ _, ?_, ?_⟩
  · unfold vacancy
    rw [Int.add_emod_emod, show k + -(k+1) = -1 by omega]
  · have e := Int.emod_add_mul_ediv k m
    rw [Int.mul_comm m] at e
    have eq : k + moving m k = (- (k/m) - 1) + (k/m+1)*(m+1) := by
      unfold moving
      simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      omega
    rw [eq, Int.add_mul_emod_self_right]

/-! ## Complete turnover in one period -/

def Turnover (m k : Int) : Prop :=
  ∀ x, 1 ≤ x → x ≤ m → target m k x ≠ x

theorem same_recipient {x : Int} (lo : 1 ≤ x) (hi : x ≤ m) :
    target m k x = x ↔ ((k+x-1)/m)%(m+1) = 0 := by
  have e : x%(m+1) = x := Int.emod_eq_of_lt (by omega) (by omega)
  have h := Int.emod_eq_emod_iff_emod_sub_eq_zero
    (m:=x + (k+x-1)/m) (n:=m+1) (k:=x)
  rw [e, show x+(k+x-1)/m-x = (k+x-1)/m by omega] at h
  exact h

theorem turnover_periodic (hm : 0 < m) (k t : Int) :
    Turnover m (k + t*(m*(m+1))) ↔ Turnover m k := by
  have eq (x : Int) : target m (k+t*(m*(m+1))) x = target m k x := by
    have d : k+t*(m*(m+1))+x-1 = k+x-1 + (t*(m+1))*m := by
      rw [show t*(m*(m+1)) = t*(m+1)*m by ac_rfl]
      omega
    unfold target
    rw [d, Int.add_mul_ediv_right _ _ (Int.ne_of_gt hm), ← Int.add_assoc,
      Int.add_mul_emod_self_right]
  simp only [Turnover, eq]

theorem turnover_first_period (hm : 0 < m) (l : 0 ≤ k) (h : k < m*(m+1)) :
    Turnover m k ↔ m ≤ k ∧ k ≤ m*m := by
  constructor
  · intro yes
    constructor
    · by_cases e : m ≤ k
      · exact e
      · have p : (k+1-1)/m = 0 := by
          apply Line.floor_eq hm
          · rw [Int.zero_mul]; omega
          · rw [Int.zero_add, Int.one_mul]; omega
        apply False.elim
        apply yes 1 (by omega) (by omega)
        rw [same_recipient (m:=m) (x:=1) (by omega) (by omega), p, Int.zero_emod]
    · by_cases e : k ≤ m*m
      · exact e
      · have p : (k+m-1)/m = m+1 := by
          apply Line.floor_eq hm
          · rw [Int.add_mul, Int.one_mul]; omega
          · rw [Int.mul_add, Int.mul_one] at h
            simp only [Int.add_mul, Int.one_mul]
            omega
        apply False.elim
        apply yes m hm (Int.le_refl _)
        rw [same_recipient hm (Int.le_refl _), p, Int.emod_self]
  · rintro ⟨a,b⟩ x lo hi fix
    have u : 1 ≤ (k+x-1)/m := by
      apply (Int.le_ediv_iff_mul_le hm).mpr
      rw [Int.one_mul]; omega
    have v : (k+x-1)/m < m+1 := by
      apply (Int.ediv_lt_iff_lt_mul hm).mpr
      rw [Int.add_mul, Int.one_mul]; omega
    have z := (same_recipient lo hi).mp fix
    rw [Int.emod_eq_of_lt (by omega) v] at z
    omega

/-- The modulo criterion handles forward and backward travel. The two
ends of the first period correspond to incomplete turnover. -/
theorem turnover_iff (hm : 0 < m) (k : Int) :
    Turnover m k ↔ m ≤ k%(m*(m+1)) ∧ k%(m*(m+1)) ≤ m*m := by
  let p := m*(m+1)
  have hp : 0 < p := Int.mul_pos hm (by omega)
  have periodic := turnover_periodic hm (k%p) (k/p)
  have t : k%p + k/p*p = k := by rw [Int.mul_comm (k/p)]; exact Int.emod_add_mul_ediv _ _
  change Turnover m (k%p + k/p*p) ↔ Turnover m (k%p) at periodic
  rw [t] at periodic
  exact periodic.trans (turnover_first_period hm (Int.emod_nonneg k (Int.ne_of_gt hp))
    (Int.emod_lt_of_pos k hp))

end Ring
end FixedRates
