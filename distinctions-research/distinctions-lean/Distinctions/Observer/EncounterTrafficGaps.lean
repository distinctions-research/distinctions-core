module

public import Distinctions.Observer.EncounterTrafficFresh

@[expose] public section

/-!
# Sharp waiting times

A window counts its initial contact. At a phase near the end of
the period the offset can carry into the next period.
-/

namespace Distinctions.Observer.EncounterTraffic

def offset (t : Phase) (d : ℕ) : Phase := ⟨(t.val + d) % 9, by omega⟩

def Within (A : ℤ → Phase → Prop) (k : ℕ) : Prop :=
  ∀ (n : ℤ) (t : Phase), ∃ d : Fin k, A (n + ((t.val + d.val) / 9 : ℕ)) (offset t d.val)

def SharpFive (A : ℤ → Phase → Prop) : Prop := Within A 5 ∧ ¬ Within A 4

abbrev Hits (P : Phase → Prop) (k : ℕ) : Prop :=
  ∀ t, ∃ d : Fin k, P (offset t d.val)

theorem waiting (A : ℤ → Phase → Prop) (P : Phase → Prop)
    (ha : ∀ n t, A n t ↔ P t) (k : ℕ) : Within A k ↔ Hits P k := by
  constructor
  · intro h t
    obtain ⟨d,hd⟩ := h 0 t
    exact ⟨d, (ha _ _).1 hd⟩
  · intro h n t
    obtain ⟨d,hd⟩ := h t
    exact ⟨d, (ha _ _).2 hd⟩

theorem phase_gaps : ∀ r, (Hits (bodyDates r) 5 ∧ ¬ Hits (bodyDates r) 4) ∧
    (Hits (rivalDates r) 5 ∧ ¬ Hits (rivalDates r) 4) := by decide

theorem sharp (r f : Bool) (a b : ℤ) :
    SharpFive (Fresh (bodyAt r f a b)) ∧ SharpFive (Fresh (rivalAt r f a b)) := by
  simp only [SharpFive, waiting _ _ (first_body r f a b), waiting _ _ (first_rival r f a b)]
  exact phase_gaps r

theorem turn_gaps : ∀ r f, Hits (fun t => turn r (rep r f t)) 3 := by decide

theorem changes_sleeve (r f : Bool) (a b : ℤ) :
    Within (fun n t => turn r (path r f a b n t)) 3 := by
  intro n t
  obtain ⟨d, hd⟩ := turn_gaps r f t
  exact ⟨d, by simpa only [path, turn_move] using hd⟩

theorem never_own_rival : ∀ r t, (rivals r t).1 = true → (rivals r t).2 ≠ 0 := by decide

theorem distinct (r : Bool) (x : Slot) : job r (opposite x) ≠ job r x := by
  obtain ⟨f, a, b, t, rfl⟩ := cover r x
  intro h
  have eq := read_rival r f a b 0 t
  unfold rivalAt at eq
  rw [h, job_path] at eq
  have ha : (rivals r t).1 = true := by
    simpa [readRival, orient, visit] using (congrArg Prod.fst eq).symm
  have hb : (rivals r t).2 = 0 := by
    simpa [readRival, orient, visit] using (congrArg Prod.snd eq).symm
  exact never_own_rival r t ha hb

theorem rep_date : ∀ r f t, (rep r f t).i + (rep r f t).j = t.val := by decide

theorem date (r f : Bool) (a b n : ℤ) (t : Phase) :
    (path r f a b n t).i + (path r f a b n t).j = 3*(a+b) + 9*n + t.val := by
  have h := rep_date r f t
  cases f <;> simp [path, move, east, north] <;> omega

/-- Any two occurrences with the same job label lie on a common
translated path, even if the second date precedes the first. -/
theorem same_job (r : Bool) (x y : Slot) :
    job r x = job r y ↔ ∃ f a b n t u,
      x = path r f a b 0 t ∧ y = path r f a b n u := by
  constructor
  · obtain ⟨f, a, b, t, rfl⟩ := cover r x
    obtain ⟨g, c, d, u, rfl⟩ := cover r y
    rw [job_path, job_path, Prod.mk.injEq]
    rintro ⟨rfl, he⟩
    obtain ⟨n, hc, hd⟩ := (period_kernel f c d a b).1 he.symm
    refine ⟨f, a, b, n, t, u, rfl, ?_⟩
    simp [path, hc, hd, east, north]
  · rintro ⟨f,a,b,n,t,u,rfl,rfl⟩
    rw [job_path, job_path]

end Distinctions.Observer.EncounterTraffic
