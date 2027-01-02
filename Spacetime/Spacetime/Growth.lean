module

public import Spacetime.Router

@[expose] public section

/-!
A four-body rule. The witness participates only in the guard.
The two donor slots and the writable target undergo the symmetric scatter.
The order on slots lists the six possible pairs once each.
-/
namespace Formation.Growth
open Formation.Router

abbrev Slot := Fin 4
abbrev Quartet := Slot → Fin 4
abbrev Pair := {p : Slot × Slot // p.1 < p.2}

def hit (u v z w : Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  if u ≠ v ∧ z = w then scatter (u,v,z) else (u,v,z)

/-- An update either preserves or reverses the donor order. -/
theorem donor_pair (u v z w : Fin 4) :
    let r := hit u v z w
    (r.1 = u ∧ r.2.1 = v) ∨ (r.1 = v ∧ r.2.1 = u) := by
  simp only [hit, scatter]
  grind

/-- The same witness cannot drive a nontrivial hit back, even if the
next donor pair differs from the original pair. -/
theorem no_reverse (u v z w a b : Fin 4)
    (changed : (hit u v z w).2.2 ≠ z) :
    hit a b (hit u v z w).2.2 w = (a,b,(hit u v z w).2.2) := by
  have hw : z = w := by
    by_cases bad : z = w
    · exact bad
    · simp [hit,bad] at changed
  subst w
  have off : ∀ r, r ≠ z → hit a b r z = (a,b,r) := by
    intro r hr
    simp [hit,hr]
  exact off _ changed

def donors (D : Quartet) (p : Pair) (z w : Fin 4) : Quartet :=
  let i := p.val.1
  let j := p.val.2
  let r := hit (D i) (D j) z w
  fun k => if k = i then r.1 else if k = j then r.2.1 else D k

def output (D : Quartet) (p : Pair) (z w : Fin 4) :=
  (hit (D p.val.1) (D p.val.2) z w).2.2

def present (D : Quartet) (x : Fin 4) : Prop := ∃ k, D k = x

instance (D : Quartet) (x : Fin 4) : Decidable (present D x) := by
  unfold present
  infer_instance

theorem donor_support (D : Quartet) (p : Pair) (z w x : Fin 4) :
    present (donors D p z w) x ↔ present D x := by
  obtain ⟨⟨i,j⟩,hij⟩ := p
  have neq : i ≠ j := Fin.ne_of_lt hij
  have h := donor_pair (D i) (D j) z w
  dsimp only [present, donors] at *
  constructor
  · rintro ⟨k,hk⟩
    by_cases hi : k = i
    · exact (h.elim (fun _ => ⟨i, by grind⟩) (fun _ => ⟨j, by grind⟩))
    by_cases hj : k = j
    · exact (h.elim (fun _ => ⟨j, by grind⟩) (fun _ => ⟨i, by grind⟩))
    exact ⟨k, by grind⟩
  · rintro ⟨k,hk⟩
    by_cases hi : k = i
    · exact (h.elim (fun _ => ⟨i, by grind⟩) (fun _ => ⟨j, by grind⟩))
    by_cases hj : k = j
    · exact (h.elim (fun _ => ⟨j, by grind⟩) (fun _ => ⟨i, by grind⟩))
    exact ⟨k, by grind⟩

theorem donor_injective (D : Quartet) (p : Pair) (z w : Fin 4)
    (hd : Function.Injective D) : Function.Injective (donors D p z w) := by
  obtain ⟨⟨i,j⟩,hij⟩ := p
  have neq : i ≠ j := Fin.ne_of_lt hij
  have h := donor_pair (D i) (D j) z w
  intro k l he
  dsimp only [donors] at he
  have inj : ∀ s t, D s = D t → s = t := fun _ _ e => hd e
  grind

private theorem full (a b c d x : Fin 4)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    x = a ∨ x = b ∨ x = c ∨ x = d := by
  omega

theorem covers (D : Quartet) (hd : Function.Injective D) (x : Fin 4) :
    present D x := by
  have h := full (D 0) (D 1) (D 2) (D 3) x
    (hd.ne (by decide)) (hd.ne (by decide)) (hd.ne (by decide))
    (hd.ne (by decide)) (hd.ne (by decide)) (hd.ne (by decide))
  rcases h with h|h|h|h
  · exact ⟨0,h.symm⟩
  · exact ⟨1,h.symm⟩
  · exact ⟨2,h.symm⟩
  · exact ⟨3,h.symm⟩

theorem output_iff (D : Quartet) (p : Pair) (z w t : Fin 4)
    (hz : z = w) (ht : t ≠ z) :
    output D p z w = t ↔
      (D p.val.1 = z ∧ D p.val.2 = t) ∨
      (D p.val.1 = t ∧ D p.val.2 = z) := by
  simp only [output, hit, scatter]
  grind

theorem unique_writer (D : Quartet) (hd : Function.Injective D)
    (z w t : Fin 4) (hz : z = w) (ht : t ≠ z) :
    ∃ p : Pair, output D p z w = t ∧
        ∀ q : Pair, output D q z w = t → q = p := by
  obtain ⟨i,hi⟩ := covers D hd z
  obtain ⟨j,hj⟩ := covers D hd t
  have ne : i ≠ j := by grind
  have existsPair : ∃ p : Pair, output D p z w = t := by
    rcases Fin.lt_or_lt_of_ne ne with hij|hji
    · exact ⟨⟨(i,j),hij⟩, (output_iff _ _ _ _ _ hz ht).mpr (Or.inl ⟨hi,hj⟩)⟩
    · exact ⟨⟨(j,i),hji⟩, (output_iff _ _ _ _ _ hz ht).mpr (Or.inr ⟨hj,hi⟩)⟩
  obtain ⟨p,hp⟩ := existsPair
  refine ⟨p,hp,?_⟩
  intro q hq
  rw [output_iff D p z w t hz ht] at hp
  rw [output_iff D q z w t hz ht] at hq
  have inj : ∀ s t, D s = D t → s = t := fun _ _ e => hd e
  have lp := p.property
  have lq := q.property
  apply Subtype.ext
  apply Prod.ext <;> grind

/-- Change one target position. Position j supplies the witness and is untouched. -/
def write (D : Quartet) (p : Pair) (T : Quartet) (i j : Slot) : Quartet :=
  fun k => if k = i then output D p (T i) (T j) else T k

theorem witness_fixed (D : Quartet) (p : Pair) (T : Quartet) (i j : Slot)
    (hij : i ≠ j) : write D p T i j j = T j := by
  simp [write,Ne.symm hij]

theorem target_support (D : Quartet) (p : Pair) (T : Quartet) (i j : Slot)
    (hij : i ≠ j) (twins : T i = T j) (x : Fin 4) :
    present (write D p T i j) x ↔ present T x ∨ x = output D p (T i) (T j) := by
  constructor
  · rintro ⟨k,hk⟩
    by_cases h : k = i
    · exact Or.inr (by simpa [write,h] using hk.symm)
    · exact Or.inl ⟨k,by simpa [write,h] using hk⟩
  · rintro (⟨k,hk⟩|he)
    · by_cases h : k = i
      · exact ⟨j, by rw [witness_fixed D p T i j hij, ← twins, ← h, hk]⟩
      · exact ⟨k, by simp [write,h,hk]⟩
    · exact ⟨i, by simp [write,he]⟩

def bit (T : Quartet) (x : Fin 4) : Nat := if present T x then 1 else 0
def rank (T : Quartet) : Nat := bit T 0 + bit T 1 + bit T 2 + bit T 3

private theorem rank_union (A T : Quartet) (r : Fin 4)
    (h : ∀ x, present A x ↔ present T x ∨ x = r) :
    rank A = rank T + if present T r then 0 else 1 := by
  have same (x : Fin 4) (hne : x ≠ r) : bit A x = bit T x := by
    simp [bit,h,hne]
  have newBit : bit A r = bit T r + if present T r then 0 else 1 := by
    by_cases hr : present T r <;> simp [bit,h,hr]
  have cases := full 0 1 2 3 r (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  unfold rank
  rcases cases with e|e|e|e <;> subst r <;> grind

theorem rank_step (D : Quartet) (p : Pair) (T : Quartet) (i j : Slot)
    (hij : i ≠ j) (twins : T i = T j) :
    rank (write D p T i j) =
      rank T + if present T (output D p (T i) (T j)) then 0 else 1 :=
  rank_union _ _ _ (target_support D p T i j hij twins)

theorem rank_mono (D : Quartet) (p : Pair) (T : Quartet) (i j : Slot)
    (hij : i ≠ j) (twins : T i = T j) :
    rank T ≤ rank (write D p T i j) := by
  rw [rank_step D p T i j hij twins]
  exact Nat.le_add_right _ _

theorem grow_missing (D : Quartet) (hd : Function.Injective D)
    (T : Quartet) (i j : Slot) (hij : i ≠ j) (twins : T i = T j)
    (t : Fin 4) (missing : ¬ present T t) :
    ∃ p : Pair, Function.Injective (donors D p (T i) (T j)) ∧
      write D p T i j i = t ∧ write D p T i j j = T j ∧
      rank (write D p T i j) = rank T + 1 ∧
      ∀ q : Pair, write D q T i j i = t → q = p := by
  have ht : t ≠ T i := fun h => missing ⟨i,h.symm⟩
  obtain ⟨p,hp,uniq⟩ := unique_writer D hd (T i) (T j) t twins ht
  refine ⟨p, donor_injective D p _ _ hd, ?_, witness_fixed D p T i j hij, ?_, ?_⟩
  · simp [write,hp]
  · rw [rank_step D p T i j hij twins, hp]
    simp [missing]
  · intro q hq
    exact uniq q (by simpa [write] using hq)

end Formation.Growth
