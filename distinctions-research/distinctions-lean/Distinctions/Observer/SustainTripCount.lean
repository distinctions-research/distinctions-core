module

public import Distinctions.Observer.SustainTripLift
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Counting independent commands

Read the entire wait, one near date in each other column, and the far
date in each column whose distance to the right edge is nonzero modulo
three. These slots are freely assignable and together decide qualification.
-/

namespace Distinctions.Observer.WitnessTurn.Route.Trip

abbrev Far (d : ℕ) := {j : Fin d // j.val % 3 ≠ 0}
abbrev Slot (d : ℕ) := Fin (2*d+1) ⊕ Fin d ⊕ Far d
abbrev Tape (d : ℕ) := Slot d → Bool

variable {d : ℕ}

def atSlot (e : Field) : Tape d
  | .inl t => e 0 t
  | .inr (.inl j) => e (d-j.val) 0
  | .inr (.inr j) => e (d-j.val.val) (2*d+(d-j.val.val))

def record {α : Type} (history : α → Patch) (d : ℕ) (x : α) : Tape d :=
  atSlot (flags (history x))

abbrev read (x : Ω d) : Tape d := record (population d) d x

theorem available (d : ℕ) : Function.Surjective (read (d := d)) := by
  intro r
  let a : Row := fun t => if h : t < 2*d+1 then r (.inl ⟨t,h⟩) else false
  let x : Row := fun j => if h : d-j < d then r (.inr (.inl ⟨d-j,h⟩)) else false
  let y : Row := fun j => if h : d-j < d ∧ (d-j)%3 ≠ 0 then
    r (.inr (.inr ⟨⟨d-j,h.1⟩,h.2⟩)) else false
  obtain ⟨e,h,first,other⟩ := fill d (2*d) a x y
  refine ⟨point (colored e d),?_⟩
  have ok (j t : ℕ) (le : j ≤ d) (lt : t ≤ 2*d+j) :
      flags (trim d (paint e)) j t = e j t := by
    unfold flags
    rw [inside _ le lt]
    exact congrFun (reads h j le) t
  funext s
  change atSlot (flags (trim d (paint e))) s = r s
  rcases s with t|j|⟨j,nz⟩
  · rw [atSlot,ok 0 t (by omega) (by omega),first]
    exact dif_pos t.isLt
  · rw [atSlot,ok _ _ (by omega) (by omega),(other _ (by omega) (by omega)).1]
    unfold x
    simp only [show d-(d-j.val) = j.val by omega, dif_pos j.isLt]
  · simp only [atSlot]
    rw [ok _ _ (by omega) (by omega),(other _ (by omega) (by omega)).2 (by omega)]
    unfold y
    simp only [show d-(d-j.val) = j.val by omega,dif_pos (And.intro j.isLt nz)]

theorem same {e f : Field} (h : Law e d) (g : Law f d) (q : Qualifies f d) :
    atSlot (d := d) e = atSlot (d := d) f ↔ Qualifies e d := by
  have waiting (v : Field) (p : Qualifies v d) (t : ℕ) (le : t ≤ 2*d) :
      v 0 t = wait d t := by
    by_cases z : t = 0
    · subst t
      exact p.depart.trans (decide_eq_true (Or.inl rfl)).symm
    by_cases top : t = 2*d
    · subst t
      exact p.left.trans (decide_eq_true (Or.inr rfl)).symm
    exact (p.wait _ (by omega) (by omega)).trans (decide_eq_false (by omega)).symm
  constructor
  · intro eq
    have left (t : ℕ) (le : t ≤ 2*d) : e 0 t = f 0 t :=
      congrFun eq (.inl ⟨t,by omega⟩)
    have near (j : ℕ) (pos : 0 < j) (le : j ≤ d) : e j 0 = f j 0 := by
      have c := congrFun eq (.inr (.inl ⟨d-j,by omega⟩))
      simpa only [atSlot,show d-(d-j) = j by omega] using c
    have mir : Mirror (e 0) (2*d) := by
      have w := wait_mirror d q.pos
      constructor
      · intro i j ij
        rw [left i (by omega),left j (by omega),waiting f q i (by omega),
          waiting f q j (by omega),w.pair i j ij]
      · intro i ii
        rw [left i (by omega),waiting f q i (by omega),w.center i ii]
    have paired := joined h mir (by
      intro j pos le nz
      have lt : j < d := by omega
      have c := congrFun eq (.inr (.inr ⟨⟨d-j,by omega⟩,by dsimp; omega⟩))
      simp only [atSlot,show d-(d-j) = j by omega] at c
      rw [near j pos le,c,q.back j pos lt,q.out j pos lt])
    exact ⟨q.pos, (paired d le_rfl).symm.trans ((near _ q.pos le_rfl).trans
      (fourth g q)),
      (left _ le_rfl).trans q.left,(left _ (by omega)).trans q.depart,
      fun t a b => (left t b.le).trans (q.wait t a b),
      fun j a b => (paired j b.le).symm.trans ((near _ a b.le).trans (q.back j a b)),
      fun j a b => (near _ a b.le).trans (q.back j a b)⟩
  · intro p
    funext s
    rcases s with t|j|⟨j,nz⟩
    · exact (waiting _ p t (by omega)).trans (waiting _ q t (by omega)).symm
    · rw [atSlot,atSlot]
      by_cases z : j.val = 0
      · rw [z,Nat.sub_zero,fourth h p,fourth g q]
      rw [p.back _ (by omega) (by omega),q.back _ (by omega) (by omega)]
    · simp only [atSlot]
      rw [p.out _ (by omega) (by omega),q.out _ (by omega) (by omega)]


theorem actual (x : Ω d) : Law (flags x.val) d := by
  obtain ⟨_,w⟩ := x.property.1
  exact w.law

theorem read_shift (y x : Ω d) (s : Slot d) :
    read (shift y x) s = (read x s ^^ read y s) := by
  have par : ∀ a b : Color, turns (add a b) = (turns a ^^ turns b) := by decide
  rcases s with t|j|j <;> exact par _ _

/-- One translation pairs each tape with the desired tape. Store the original
tape separately so that the same translation also decodes the sample. -/
theorem partition {α : Type} (history : α → Patch)
    (law : ∀ x, Law (flags (history x)) d)
    (translate : α → α → α) (twice : ∀ y, Function.Involutive (translate y))
    (linear : ∀ y x s, record history d (translate y x) s =
      (record history d x s ^^ record history d y s))
    (all : Function.Surjective (record history d)) (q : OnRoute history d) :
    Nonempty (α ≃ Tape d × OnRoute history d) := by
  let read := record history d
  choose seed ok using all
  let swap (r : Tape d) (x : α) := translate (translate q.val (seed r)) x
  have command (r : Tape d) (x : α) :
      read (swap r x) = fun s => read x s ^^ (r s ^^ read q.val s) := by
    funext s
    unfold swap read
    rw [linear,linear,ok]
  have match_q (x : α) : read x = read q.val ↔ Qualifies (flags (history x)) d :=
    same (law x) (law q.val) q.property
  have good (x : α) : Qualifies (flags (history (swap (read x) x))) d := by
    apply (match_q _).mp
    rw [command]
    funext s
    exact (show ∀ a b : Bool, (a ^^ (a ^^ b)) = b by decide) _ _
  have decode (r : Tape d) (x : OnRoute history d) :
      read (swap r x.val) = r := by
    rw [command,(match_q _).mpr x.property]
    funext s
    exact (show ∀ a b : Bool, (b ^^ (a ^^ b)) = a by decide) _ _
  refine ⟨{ toFun := fun x => (read x,⟨swap (read x) x,good x⟩)
            invFun := fun y => swap y.1 y.2.val
            left_inv := fun x => twice _ x
            right_inv := ?_ }⟩
  rintro ⟨r,x⟩
  apply Prod.ext (decode r x)
  apply Subtype.ext
  change swap (read (swap r x.val)) (swap r x.val) = x.val
  rw [decode r x]
  exact twice _ _

theorem factor (q : OnRoute (population d) d) :
    Nonempty (Ω d ≃ Tape d × OnRoute (population d) d) :=
  partition (population d) actual shift shift_twice read_shift (available d) q

theorem slots (d : ℕ) :
    Fintype.card (Slot d) = 4*d+1 - (d+2)/3 := by
  let e : {j : Fin d // j.val % 3 = 0} ≃ Fin ((d+2)/3) :=
    { toFun := fun j => ⟨j.val.val/3,by omega⟩
      invFun := fun j => ⟨⟨3*j.val,by omega⟩,by dsimp; omega⟩
      left_inv := by
        intro j
        apply Subtype.ext
        apply Fin.ext
        dsimp
        omega
      right_inv := by
        intro j
        apply Fin.ext
        dsimp
        omega }
  have c := Fintype.card_congr e
  rw [Fintype.card_fin] at c
  unfold Slot Far
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_subtype_compl,c,
    Fintype.card_fin,Fintype.card_fin]
  omega

/-- Exact frequency for the uniform distribution on distinct legal patches. -/
theorem frequency (d : ℕ) (pos : 0 < d) :
    Fintype.card (Ω d) = 2^(4*d+1 - (d+2)/3) * Fintype.card (OnRoute (population d) d) := by
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp (positive d pos)
  obtain ⟨bijection⟩ := factor q
  rw [Fintype.card_congr bijection,Fintype.card_prod]
  unfold Tape
  rw [Fintype.card_fun,Fintype.card_bool,slots]

end Distinctions.Observer.WitnessTurn.Route.Trip
