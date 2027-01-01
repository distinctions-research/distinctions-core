module

public import Distinctions.Observer.CollisionCut
public import Distinctions.Observer.QuantumSchedule

@[expose] public section

/-!
# From one repeated collision to a limit on scheduled writes

The input consists of blocks of one collision, a common launch support,
clean and erasure tests, and a mistake guarantee on complete records.
There is no encoder, private program, exposed alphabet of codewords or
pair of adversarial histories among the hypotheses. The last call uses
a fixed flush input, with no further service duty.
-/

noncomputable section
namespace Distinctions.Observer.CollisionSchedule

open CollisionCut QuantumDate QuantumSchedule
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable (C : Collision K)

abbrev MaterialSpace (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :=
  Submodule ℂ (Material K)

/-- A possible old answer tested with fresh input zero. On service
dates the clean tests imply the same possibility for either fresh input. -/
def answers (s : MaterialSpace K) (y : Bool) : Prop :=
  ∃ u ∈ s, C.U false y u ≠ 0

theorem answer_iff (s : MaterialSpace K) (y : Bool) :
    answers C s y ↔ slice C s y ≠ ⊥ := by
  constructor
  · rintro ⟨u,hu,h⟩ he
    have hz : pack (C.U false y u) ∈ slice C s y := ⟨u,hu,rfl⟩
    rw [he,Submodule.mem_bot] at hz
    exact h (pack.injective (hz.trans (map_zero _).symm))
  intro h
  obtain ⟨_,⟨u,hu,rfl⟩,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨u,hu,?_⟩
  intro hz
  apply hn
  change pack (C.U false y u) = 0
  rw [hz,map_zero]

/-- Test only the incoming supports that can occur. At the terminal
flush we do not ask for erasure of yet another message. -/
def Tests (b : Bool) : ℕ → MaterialSpace K → Bool → Prop
  | 0, _, _ => True
  | n+1, s, y => Clean C s ∧ Erased C s ∧
    ∀ x e z, answers C (after C b s y x e) z →
      Tests b n (after C b s y x e) z

/-- Cost of a complete possible record. All hidden reset indices at
each step stay inside the same unobserved physical support. -/
inductive Record (b : Bool) : ℕ → MaterialSpace K → Bool → ℕ → Prop
  | flush {s y} : answers C s y → Record b 0 s y 0
  | visit {n s y k} (x : Bool) (e : Exposure) (z : Bool) :
    answers C s y → Record b n (after C b s y x e) z k →
    Record b (n+1) s y (cost x z + k)

variable {C} {s : MaterialSpace K} {b y : Bool} {n m : ℕ}

theorem step (hc : Clean C s) (b y x : Bool) (e : Exposure) (z : Bool) :
    Possible (day C) b (slice C s y) x e z ↔ answers C (after C b s y x e) z := by
  rw [Possible,next_slice hc,answer_iff]

theorem finish (hv : Tests C b n s y) (hy : answers C s y) :
    ∃ k, Record C b n s y k := by
  induction n generalizing s y with
  | zero => exact ⟨_,.flush hy⟩
  | succ n ih =>
    obtain ⟨hc,he,ht⟩ := hv
    obtain ⟨z,hz⟩ := some_clean (valid_slice hc he y) ((answer_iff C s y).mp hy) b false
    have h := (step hc _ _ _ _ _).mp hz
    obtain ⟨k,hk⟩ := ih (ht _ _ _ h) h
    exact ⟨_,.visit false .clean z hy hk⟩

theorem reduce (hv : Tests C b n s y) (hy : answers C s y)
    (hm : ∀ k, Record C b n s y k → k ≤ m) :
    Safe b (List.replicate n (day C)) (slice C s y) m := by
  induction n generalizing m s y with
  | zero => trivial
  | succ n ih =>
    obtain ⟨hc,he,ht⟩ := hv
    rw [List.replicate_succ,Safe]
    refine ⟨valid_slice hc he y,?_⟩
    intro x e z hp
    have h := (step hc b y x e z).mp hp
    have hn := ht x e z h
    have bound (k) (hk : Record C b n (after C b s y x e) z k) :=
      hm _ (.visit x e z hy hk)
    obtain ⟨k,hk⟩ := finish hn h
    rw [next_slice hc]
    refine ⟨(Nat.le_add_right _ _).trans (bound k hk),ih hn h ?_⟩
    intro j hj
    have := bound j hj
    omega

/-- Count the dates after any common first output. A change in the zero
pattern of the exposed probabilities already witnesses a changed state. -/
theorem calendar (hy : answers C s y) {m : Bool → ℕ}
    (hv : ∀ b, Tests C b n s y)
    (hm : ∀ b k, Record C b n s y k → k ≤ m b) :
    let dates := List.replicate n (day C)
    let R := start (slice C s y)
    count Fixed R dates ≤ m false + m true + min (m false) (m true) ∧
    count Rigid R dates ≤ m false + m true := by
  have hs := (answer_iff C s y).mp hy
  have ok (b) := reduce (hv b) hy (hm b)
  exact ⟨asymmetric hs (ok false) (ok true),response hs (ok false) (ok true)⟩

theorem forced (hs : s ≠ ⊥)
    (hv : ∀ y, answers C s y → ∀ b, Tests C b n s y)
    (hm : ∀ y b k, Record C b n s y k → k ≤ m) :
    ∃ y, answers C s y ∧
      n - 3*m ≤ n - count Fixed (start (slice C s y)) (List.replicate n (day C)) ∧
      n - 2*m ≤ n - count Rigid (start (slice C s y)) (List.replicate n (day C)) := by
  obtain ⟨y,hy⟩ := some_slice C hs
  have h := (answer_iff C s y).mpr hy
  obtain ⟨ha,hb⟩ := calendar (m := fun _ => m) h (hv y h) (hm y)
  exact ⟨y,h,by omega,by omega⟩

end Distinctions.Observer.CollisionSchedule
