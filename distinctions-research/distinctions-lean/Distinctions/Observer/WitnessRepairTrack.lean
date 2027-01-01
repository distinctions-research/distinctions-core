module

public import Distinctions.Observer.WitnessRepair
public import Distinctions.Observer.WitnessRepairCycle
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# From the private return gate to the finite price

A clean start stays clean and an arbitrary start with an idle label
is captured immediately. The labels, incident records and controls can
vary at later visits. No assumption of unbiased controls is made here.
-/
namespace Distinctions.Observer.WitnessRepair

variable {H : Type} (L : Law H)

theorem recover_pair (y : Word) :
    Function.Injective (fun t : Word × H => nextPair L t.1 y t.2) := by
  rintro ⟨a,x⟩ ⟨b,z⟩ h
  have e := congrArg (fun t : Word × H => previousPair L t.1 y t.2) h
  simpa only [previous_next] using e

/-- Capture for arbitrary discrepancies and any initially available label
requires four times as many labels as are available at launch. -/
theorem four_labels [Fintype H] {K : Type} [Fintype K] (embed : K → H)
    (distinct : Function.Injective embed) (y : Word)
    (capture : ∀ e i, (nextPair L e y (embed i)).1 = zero) :
    4 * Fintype.card K ≤ Fintype.card H := by
  let write (p : Word × K) := (nextPair L p.1 y (embed p.2)).2
  have inj : Function.Injective write := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    have p : (a,embed i) = (b,embed j) := recover_pair L y
      (Prod.ext ((capture a i).trans (capture b j).symm) h)
    have a₁ : a = b := congrArg Prod.fst p
    have a₂ : embed i = embed j := congrArg Prod.snd p
    exact Prod.ext a₁ (distinct a₂)
  simpa [Fintype.card_prod, Word] using Fintype.card_le_of_injective write inj

structure Ready (idle : H) : Prop where
  masked : L.D idle = zero
  clean : ∀ y, nextPair L zero y idle = (zero,idle)
  capture : ∀ e y, (nextPair L e y idle).1 = zero

structure Journey (idle : H) where
  packet : ℕ → Word × H
  control : ℕ → Word
  outside : packet 0 ≠ (zero,idle)
  follows : ∀ i, packet (i+1) = nextPair L (packet i).1 (control i) (packet i).2

variable {L} {idle : H} (ready : Ready L idle) (J : Journey L idle)

include ready

theorem separate (i : ℕ) : J.packet i ≠ (zero,idle) := by
  induction i with
  | zero => exact J.outside
  | succ i ih =>
    intro eq
    rw [J.follows, ← ready.clean (J.control i)] at eq
    exact ih (recover_pair L (J.control i) eq)

theorem current (i : ℕ) (h : (J.packet i).2 = idle) : (J.packet i).1 ≠ zero :=
  fun e => separate ready J i (Prod.ext e h)

theorem before (i : ℕ) (h : (J.packet (i+1)).2 = idle) : (J.packet i).1 ≠ zero := by
  intro z
  apply current ready J (i+1) h
  rw [J.follows] at h ⊢
  change (L.turn _ _).f _ = idle at h
  dsimp only [nextPair]
  rw [h, ready.masked, z, S_zero, zero_add]

theorem distinct (i : ℕ) (h : (J.packet i).2 = idle) : (J.packet (i+1)).2 ≠ idle := by
  intro e
  apply current ready J (i+1) e
  rw [J.follows, h, ready.capture]

/-- A trajectory of the actual return protocol always gives a legal
packed track, even if the controls are chosen from the records. -/
def track [DecidableEq H] : Window.Track where
  mark i := if (J.packet i).2 = idle then 1 else 0
  bad i := if (J.packet i).1 = zero then 0 else 1
  binary _ := by split <;> omega
  pair i := by
    by_cases a : (J.packet i).2 = idle
    · rw [if_pos a, if_neg (distinct ready J i a), if_neg (current ready J i a)]
    · rw [if_neg a]
      by_cases b : (J.packet (i+1)).2 = idle
      · rw [if_pos b, if_neg (before ready J i b)]
      · rw [if_neg b]
        omega

omit ready in
/-- Start a history at the right end of a finite diagonal. The endpoint
at step m exists whenever the diagonal has at least m turns remaining. -/
def follow (L : Law H) (B : ℕ → Visit H) (i n : ℕ) : ℕ → Word × H
  | 0 => (err (grid L B i n), (grid L B i n).h)
  | m+1 =>
    let t := follow L B i n m
    nextPair L t.1 (grid L B (i-m) (n+2*m)).y t.2

omit ready in
theorem diagonal (L : Law H) (B : ℕ → Visit H) (i n m : ℕ) (bound : m ≤ i) :
    follow L B i n m =
    let t := grid L B (i-m) (n+2*m)
    (err t,t.h) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only
    rw [follow, ih (by omega), show i-m = i-(m+1)+1 by omega,
      show n+2*(m+1) = n+2*m+2 by omega]
    exact (grid_law L B (i-(m+1)) (n+2*m)).symm

omit ready in
theorem live (n : ℕ) : Ready (device n) Label.idle :=
  ⟨rfl, fun _ => rfl, finite_idle n⟩

end Distinctions.Observer.WitnessRepair
