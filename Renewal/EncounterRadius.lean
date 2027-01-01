import EncounterProgress

namespace BoundedEncounter

theorem zero_tail (k : Nat) (z : Word) :
    lag (List.replicate k false ++ true::z) = some k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,lag,ih,bump]

theorem blocked {h : Nat} {l r : Word} (ok : scan h none (down l r)) :
    ¬clear h l ↔ l.reverse.take (h+1) = List.replicate h false ++ [true] := by
  have e : pass h (lag l.reverse) := ((join _ _ _).mp ok).2.1
  constructor
  · intro bad
    unfold clear at bad
    have t : lag l.reverse = some h := by
      cases q : lag l.reverse with
      | none => simp [q,pass,bump] at bad
      | some k =>
        simp [q,pass,bump] at bad e
        congr; omega
    obtain ⟨z,k⟩ := find_one t
    rw [k]
    simpa using (@List.take_append Bool (List.replicate h false) (true::z) 1)
  · intro top
    have k := List.take_append_drop (h+1) l.reverse
    rw [top,List.append_assoc,List.singleton_append] at k
    unfold clear
    rw [← k,zero_tail]
    simp [bump,pass]

theorem zeros (h k : Nat) (x : Option Nat) : scan h x (List.replicate k false) := by
  induction k generalizing x with
  | zero => trivial
  | succ k ih => rw [List.replicate_succ,scan]; exact ih _

theorem ones (h k : Nat) (x : Option Nat) (a : pass h x) :
    scan h x (List.replicate k true) := by
  induction k generalizing x with
  | zero => trivial
  | succ k ih =>
    rw [List.replicate_succ,scan]
    exact ⟨a,ih _ (Nat.zero_le _)⟩

theorem from_zero (h k : Nat) (w : Word) :
    scan h none (List.replicate k false ++ w) ↔ scan h none w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,scan]
    exact ih


theorem full_run {h k j : Nat} (cap : j+k < h) (r : Word) (rest : scan h (some 0) r) :
    scan h (some j) (List.replicate k false ++ false::true::r) := by
  induction k generalizing j with
  | zero => exact ⟨cap,rest⟩
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,scan]
    exact ih (j:=j+1) (by omega)

theorem example_ok {k h : Nat} (a : k < h) (r : Nat) :
    legal h (meet (true::List.replicate k false) (List.replicate r true)) := by
  constructor
  · exact ⟨trivial,full_run (j:=0) (by omega : 0+k < h) _ (ones h r _ (Nat.zero_le _))⟩
  · rw [(reflect _ _).1]
    simp [mirror,meet,List.map_replicate,from_zero,scan,bump,pass]
    clear a
    induction k with
    | zero => trivial
    | succ k ih =>
      rw [List.replicate_succ,List.cons_append,scan]
      exact ⟨Nat.zero_le _,ih⟩

theorem sorted_ok (k h r : Nat) :
    legal h (meet (List.replicate k false) (List.replicate r true)) := by
  constructor
  · rw [meet,from_zero,scan,scan]
    exact ⟨trivial,ones _ _ _ (Nat.zero_le _)⟩
  · rw [(reflect _ _).1]
    simp [mirror,meet,List.map_replicate,from_zero,scan,bump,pass]
    exact ones _ _ _ (Nat.zero_le _)


theorem sharp {k h : Nat} (a : k < h) :
    ∃ l m r : Word, legal h (meet l r) ∧ legal h (meet m r) ∧
      k < l.length ∧ k < m.length ∧ k < r.length ∧
      l.reverse.take k = m.reverse.take k ∧
      true ∈ l ∧ true ∉ m ∧ false ∉ r := by
  refine ⟨true::List.replicate k false,List.replicate (k+1) false,
    List.replicate (k+1) true,example_ok a _,sorted_ok _ _ _,?_⟩
  have t := @List.take_append Bool (List.replicate k false) [true] 0
  simp at t
  simp [t]

end BoundedEncounter
