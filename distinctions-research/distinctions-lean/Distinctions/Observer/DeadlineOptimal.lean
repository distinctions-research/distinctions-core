module

public import Distinctions.Observer.DeadlineLower
public import Distinctions.Observer.DeadlinePolicy

@[expose] public section

/-!
# The exact price of isolated missing reports

A known launch permits an arbitrary pair of public initial supplies.
An unknown launch uses a single pair of strategies for all four possible
supplies. Its first block always starts with opposite letters, so a
missed opportunity on the first edge is free after charging discovery.

These optima quantify over local deterministic binary encoders and
decoders with classical private history. No reduction from general
quantum protocols to deterministic codes is assumed.
-/

namespace Distinctions.Observer.Deadline

theorem asymmetric (ds : List Bool) (a b : Bool) (x y : ℕ) :
    (∃ A B : Strategy ds, Safe A B a b x y) ↔ 2 * gaps ds ≤ potential x y := by
  constructor
  · rintro ⟨A,B,h⟩
    exact lower h
  · intro h
    exact ⟨_,_,attaining ds x y a b (some a) (some b) x y h rfl rfl
      (Nat.le_refl _) (Nat.le_refl _)⟩

theorem known (ds : List Bool) (a b : Bool) :
    IsLeast {m : ℕ | ∃ A B : Strategy ds, Safe A B a b m m} (cap ds) := by
  constructor
  · apply (asymmetric ds a b _ _).mpr
    unfold potential cap
    omega
  · rintro m ⟨A,B,h⟩
    have ht := lower h
    unfold potential at ht
    unfold cap
    omega

/-- During launch both stations predict a zero first flag, which
follows from the opposite-letter code even before any report. -/
def launch (d s : Bool) (ds : List Bool) (x y : ℕ) : Strategy (d :: ds) :=
  .step (rule .protect none) fun p =>
    plan s ds (x-1) (y-1) (catchUp d .protect none p)

theorem discover (d a b : Bool) (u v : PairJob) :
    let B := side d (rule .protect none) (rule .protect none) a b u v
    let z := catchUp d .protect none B.packet
    ready (moved a B.packet) z ∧ B.errors + reserve z ≤ 1 := by
  have hp : firstFlag (rule .protect none) b v = false :=
    quiet_flag false none b v.1 (Or.inr rfl)
  have hl := service d .protect none a u (firstFlag (rule .protect none) b v)
    (visit d (rule .protect none) b v (firstFlag (rule .protect none) a u)).seen.flag
    (by trivial) (fun _ => hp) (by simp)
  have hf (q r : Bool) : debit d .protect q r = 0 := by cases d <;> rfl
  simp only [reserve,hf] at hl
  exact hl

theorem launch_safe (d : Bool) (ds : List Bool) (x y : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (h : 2*gaps ds ≤ potential (x-1) (y-1)) (a b : Bool) :
    Safe (launch d false ds x y) (launch d true ds y x) a b x y := by
  rw [launch,launch,Safe]
  intro u v
  let l := side d (rule .protect none) (rule .protect none) a b u v
  let r := side d (rule .protect none) (rule .protect none) b a v u
  let z := catchUp d .protect none l.packet
  let w := catchUp d .protect none r.packet
  obtain ⟨hz,hl⟩ : ready (moved a l.packet) z ∧ l.errors + reserve z ≤ 1 :=
    discover d a b u v
  obtain ⟨hw,hr⟩ : ready (moved b r.packet) w ∧ r.errors + reserve w ≤ 1 :=
    discover d b a v u
  refine ⟨?_,?_,attaining ds _ _ _ _ z w _ _ h hz hw ?_ ?_⟩
  · change l.errors ≤ _
    omega
  · change r.errors ≤ _
    omega
  · change _ ≤ x - l.errors
    omega
  · change _ ≤ y - r.errors
    omega

theorem hidden_asymmetric (d : Bool) (ds : List Bool) (x y : ℕ) :
    (∃ A B : Strategy (d::ds), ∀ a b, Safe A B a b x y) ↔
      1 ≤ x ∧ 1 ≤ y ∧ 2*gaps ds ≤ potential (x-1) (y-1) := by
  constructor
  · rintro ⟨A,B,h⟩
    exact hidden_slack h
  · rintro ⟨hx,hy,h⟩
    exact ⟨_,_,launch_safe d ds x y hx hy h⟩

theorem unknown (d : Bool) (ds : List Bool) :
    IsLeast {m : ℕ | ∃ A B : Strategy (d :: ds), ∀ a b, Safe A B a b m m} (1 + cap ds) := by
  constructor
  · apply (hidden_asymmetric d ds _ _).mpr
    unfold potential cap
    omega
  · rintro m ⟨A,B,h⟩
    exact hidden_lower h

/-- Three visits and one timely report in each direction. Losing
the first edge costs one error per side. Losing the second costs two. -/
theorem three :
    IsLeast {m : ℕ | ∃ A B : Strategy [true,false], ∀ a b, Safe A B a b m m} 1 ∧
    IsLeast {m : ℕ | ∃ A B : Strategy [false,true], ∀ a b, Safe A B a b m m} 2 :=
  ⟨unknown true [false],unknown false [true]⟩

end Distinctions.Observer.Deadline
