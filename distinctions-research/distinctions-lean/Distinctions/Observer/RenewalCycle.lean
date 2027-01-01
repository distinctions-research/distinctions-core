module

public import Distinctions.Observer.RenewalUpdate

@[expose] public section

/-!
# A repeated receipt with live service

The comparator sees the row before the event. The current lower
color at the detected boundary triggers the packet operation after
that encounter. The switch field can vary with both place and stroke.
-/

noncomputable section
namespace Distinctions.Observer.Renewal.Sweep

def view (t : ℤ) : Tape := fun i => lower (t-i)

def evolve (s : ℤ → Tape) (v : ℤ → Cell) : ℕ → ℤ → Cell
  | 0 => v
  | n+1 => fun k => tick (s (3*((n:ℤ)+1)) (69*k)) (evolve s v n k)

def schedule (s : ℤ → Tape) (v : ℤ → Cell) : Choices :=
  fun a => encode (evolve s v a.toNat)

def state (s : ℤ → Tape) (v : ℤ → Cell) (t : ℤ) :=
  row (evolve s v ((t-1)/3).toNat)

theorem local_clock (t k : ℤ) : view t (69*k) = false ↔ t%3 = 0 := by
  simp [view,lower]
  omega

theorem dynamics (s : ℤ → Tape) (v : ℤ → Cell) (t : ℤ) (ht : 1 ≤ t) :
    update (event (view t) (s t)) (state s v t) = state s v (t+1) := by
  unfold state
  rw [update_row]
  apply congrArg row
  funext k
  unfold event
  split
  next h =>
    have he : t%3 ≠ 0 := fun e => by rw [(local_clock t k).mpr e] at h; contradiction
    rw [show ((t+1-1)/3).toNat = ((t-1)/3).toNat by omega]
  next h =>
    have he := (local_clock t k).mp (Bool.eq_false_iff.mpr h)
    rw [show ((t+1-1)/3).toNat = ((t-1)/3).toNat+1 by omega,evolve,
        show 3*((((t-1)/3).toNat:ℤ)+1)=t by omega]

theorem frequency (v : ℤ → Cell) (i : ℤ) :
    ∃! k, i ≤ k ∧ k < i+69 ∧ start (row v).1 k := by
  simp only [row,inferred]
  refine ⟨69*((i+68)/69),by omega,?_⟩
  intro j hj
  omega

def ready (b : Tape) (x : ℤ → Trit) : ℤ → Cell := fun k => rest (b k) (x k)

/-- The same material trits return after any number of complete cycles. -/
theorem returns (s : ℤ → Tape) (b : Tape) (x : ℤ → Trit) (n : ℕ) :
    ∃ a : Tape, ∀ k, evolve s (ready b x) (2*n) k = rest (a k) (x k) := by
  induction n with
  | zero => exact ⟨b,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨fun k => a k ^^ s (3*((↑(2*n:ℕ):ℤ)+1)) (69*k),fun k => ?_⟩
    rw [show 2*(n+1)=2*n+2 by omega,evolve,evolve]
    dsimp only
    rw [ha,two_ticks]

theorem cycle (s : ℤ → Tape) (b : Tape) (x : ℤ → Trit) :
    Timely (fun t => (state s (ready b x) t).1) lower (meet (schedule s (ready b x))) ∧
    (∀ t, 1 ≤ t → update (event (view t) (s t)) (state s (ready b x) t) =
      state s (ready b x) (t+1)) ∧
    (∀ t i, ∃! k, i ≤ k ∧ k < i+69 ∧ start (state s (ready b x) t).1 k) ∧
    (∀ k, (loadCell (state s (ready b x) 4) (69*k)).1 = false) ∧
    state s (ready b x) 7 = row (ready (fun k => b k ^^ s 3 (69*k)) x) := by
  refine ⟨deadlines (schedule s (ready b x)),dynamics _ _,fun _ => frequency _,?_,?_⟩
  · intro k
    unfold state
    rw [read_row]
    change (tick (s 3 (69*k)) (rest (b k) (x k))).1 = false
    rw [tick,launch,in_transit]
    cases b k ^^ s 3 (69*k) <;> rfl
  · apply congrArg row
    funext k
    exact two_ticks (b k) (s 3 (69*k)) (s 6 (69*k)) (x k)

end Distinctions.Observer.Renewal.Sweep
