module

public import Distinctions.Observer.RenewalTrace

@[expose] public section

/-!
# A compulsory loss of freshness in every block and cycle

Compare a prepared word with the word in flight. One packet has
advanced a trit. Hence a mobile mark moves to the right on launch
or on receipt. Its two outer neighbors stay empty. If job routing
leaves those neighbors alone, the zero job from the left guard
must revisit old cores at five successive meetings.
-/

noncomputable section
namespace Distinctions.Observer.Renewal.Sweep

def offset (r : Fin 4) : ℤ := 12 + 15*r.val

theorem offset_range (r : Fin 4) :
    1 ≤ offset r ∧ offset r + 2 < 69 ∧ offset r % 3 = 0 := by
  unfold offset
  omega

theorem guards : ∀ r : Fin 4, ∀ a b : Trit,
    word (a,b) (offset r-1) = false ∧ word (a,b) (offset r+2) = false := by decide

theorem rightward : ∀ x : Trit, ∀ b : Bool, ∃ r : Fin 4,
    (word (x,x) (offset r) = true ∧ word (flying b x).2 (offset r+1) = true) ∨
    (word (flying b x).2 (offset r) = true ∧ word (x,x) (offset r+1) = true) := by decide

def display (s : ℤ → Tape) (b : Tape) (x : ℤ → Trit) (t : ℤ) : Tape :=
  (state s (ready b x) t).1

variable (s : ℤ → Tape) (b : Tape) (x : ℤ → Trit) (n : ℕ) (k : ℤ)

theorem guard_sites (r : Fin 4) (t : ℤ) :
    display s b x t (69*k+offset r-1) = false ∧
    display s b x t (69*k+offset r+2) = false := by
  obtain ⟨hl,hu,_⟩ := offset_range r
  unfold display state row
  simp only [add_assoc,sub_eq_add_neg]
  rw [read_site _ _ _ (by omega) (by omega),read_site _ _ _ (by omega) (by omega)]
  exact guards _ _ _

theorem sites (t i : ℤ) (hi : 0 ≤ i) (hu : i < 69) :
    display s b x t (69*k+i) =
      word (evolve s (ready b x) ((t-1)/3).toNat k).2 i :=
  read_site _ _ _ hi hu

theorem crossing :
    ∃ (r : Fin 4) (t : ℤ), (t = 6*n+3 ∨ t = 6*n+6) ∧
    display s b x t (69*k+offset r) = true ∧
    display s b x (t+1) (69*k+offset r+1) = true := by
  obtain ⟨a,ha⟩ := returns s b x n
  let d := a k ^^ s (3*((↑(2*n:ℕ):ℤ)+1)) (69*k)
  have fly : evolve s (ready b x) (2*n+1) k = flying d (x k) := by
    rw [evolve]
    dsimp only
    rw [ha,tick,launch,in_transit]
  obtain ⟨z,hz⟩ := returns s b x (n+1)
  obtain ⟨r,h⟩ := rightward (x k) d
  obtain ⟨hl,hu,_⟩ := offset_range r
  rcases h with h|h
  · refine ⟨r,6*n+3,Or.inl rfl,?_⟩
    rw [add_assoc (69*k),sites _ _ _ _ _ _ (by omega) (by omega),
        sites _ _ _ _ _ _ (by omega) (by omega),
        show ((6*(n:ℤ)+3-1)/3).toNat = 2*n by omega,
        show ((6*(n:ℤ)+3+1-1)/3).toNat = 2*n+1 by omega,ha,fly]
    exact h
  · refine ⟨r,6*n+6,Or.inr rfl,?_⟩
    rw [add_assoc (69*k),sites _ _ _ _ _ _ (by omega) (by omega),
        sites _ _ _ _ _ _ (by omega) (by omega),
        show ((6*(n:ℤ)+6-1)/3).toNat = 2*n+1 by omega,
        show ((6*(n:ℤ)+6+1-1)/3).toNat = 2*(n+1) by omega,fly,hz]
    exact h

/-- Any timely gate incurs the revisit. Even the restriction on
extra job motion is only needed at the guards of the chosen block. -/
theorem every_cycle {g : ℤ → ℤ → Prop} (h : Timely (display s b x) lower g)
    (move : ℤ → ℤ → ℤ) (still : ∀ t r,
      move t (69*k+offset r-1) = 69*k+offset r-1 ∧
      move t (69*k+offset r+2) = 69*k+offset r+2) :
    ∃ (r : Fin 4) (t : ℤ), (t = 6*n+3 ∨ t = 6*n+6) ∧
      display s b x t (69*k+offset r) = true ∧
      display s b x (t+1) (69*k+offset r+1) = true ∧
      Repeats g move t := by
  obtain ⟨r,t,ht,hl,hr⟩ := crossing s b x n k
  refine ⟨r,t,ht,hl,hr,?_⟩
  let p := 69*k + offset r
  have hp := (offset_range r).2.2
  have hj : (t-p)%3 = 0 := by unfold p; omega
  have eq : p+(t-p) = t := by omega
  rw [← eq] at hl hr ⊢
  exact obstruction (p := p) h hj
    (fun u => (guard_sites s b x k r u).1) (fun u => (guard_sites s b x k r u).2)
    hl hr move (fun u => (still u r).1) (fun u => (still u r).2)

end Distinctions.Observer.Renewal.Sweep
