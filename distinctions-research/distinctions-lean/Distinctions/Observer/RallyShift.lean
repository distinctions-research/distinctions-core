module

public import Distinctions.Observer.RallyTwinSharp
public import Distinctions.Observer.RallyInverse

@[expose] public section

/-!
# The exact ring size for a reversible unit shift

At time t, cell i shows the initial bit at i+t. A nonempty window
therefore reveals one contiguous word of length w+T. For any window
origin, precisely the periods of that word are possible ring sizes.
The same single-bit launch forces the full length at every deadline.
-/

namespace Distinctions.Observer.RallyTwin.Shift

variable {w n : Nat}

def shift (w : Nat) : Protocol Bool Unit 1 w where
  choose q _ := q
  update _ near := near ⟨1,by decide⟩

def back (w : Nat) : Protocol Bool Unit 1 w where
  choose q _ := q
  update _ near := near ⟨-1,by decide⟩

def inverse (w : Nat) : LocalInverse (shift w) 1 where
  back := (back w).update
  undo _ f := by
    funext x
    change f (x + -1 + 1) = f x
    rw [show x + -1 + 1 = x by omega]
  redo _ f := by
    funext x
    change f (x + 1 + -1) = f x
    rw [Int.add_neg_cancel_right]

theorem on_line (w : Nat) (s : Unit × (Int → Bool)) :
    (back w).step ((shift w).step s) = s ∧ (shift w).step ((back w).step s) = s :=
  ⟨Prod.ext rfl ((inverse w).undo s.1 s.2), Prod.ext rfl ((inverse w).redo s.1 s.2)⟩

theorem on_ring (w : Nat) (pos : 0 < n) (m : Nat) (s : Unit × (Fin n → Bool)) :
    (back w).ringStep pos m ((shift w).ringStep pos m s) = s ∧
      (shift w).ringStep pos m ((back w).ringStep pos m s) = s := by
  have canonical (i : Fin n) : wrap pos i.val = i := by
    apply Fin.ext
    simp [wrap,← Int.ofNat_emod,Nat.mod_eq_of_lt i.isLt]
  constructor
  · refine Prod.ext rfl ?_
    funext i
    change s.2 (wrap pos ((wrap pos (i.val + -1)).val + (1 : Int))) = s.2 i
    rw [move,show (i.val : Int) + -1 + 1 = i.val by omega,canonical]
  · refine Prod.ext rfl ?_
    funext i
    change s.2 (wrap pos ((wrap pos (i.val + 1)).val + (-1 : Int))) = s.2 i
    rw [move,Int.add_neg_cancel_right,canonical]

theorem reads (w : Nat) (q : Unit) (f : Int → Bool) (t : Nat) (x : Int) :
    ((shift w).run (q,f) t).2 x = f (x + t) := by
  induction t generalizing x with
  | zero => simp [Protocol.run]
  | succ t ih =>
    change ((shift w).run (q,f) t).2 (x+1) = _
    rw [ih,show x+1+t = x+↑(t+1 : Nat) by omega]

/-- All and only the initial cells indexed from zero through w+T−1
matter. The window may have width one and the deadline may be zero. -/
theorem recover (hw : 0 < w) (T : Nat) (q : Unit) (f g : Int → Bool) :
    (shift w).diary ((),f) T = (shift w).diary (q,g) T ↔
      ∀ i : Nat, i < w+T → f i = g i := by
  constructor
  · intro eq i hi
    let t := min i T
    let j : Fin w := ⟨i-t, by dsimp [t]; omega⟩
    have hit : (j.val : Int)+t = i := by dsimp [j,t]; omega
    have h := congrArg (fun s => s.2 j)
      (congrFun eq (⟨t,by dsimp [t]; omega⟩ : Fin (T+1)))
    change ((shift w).run ((),f) t).2 j.val = ((shift w).run (q,g) t).2 j.val at h
    rwa [reads,reads,hit] at h
  · intro eq
    funext t
    refine Prod.ext (Subsingleton.elim _ _) ?_
    funext j
    change ((shift w).run ((),f) t.val).2 j.val = ((shift w).run (q,g) t.val).2 j.val
    rw [reads,reads,← Int.natCast_add]
    exact eq _ (by omega)

def Period (f : Int → Bool) (len n : Nat) : Prop :=
  ∀ i : Nat, i+n < len → f i = f ↑(i+n : Nat)

theorem periodic (pos : 0 < n) (m i : Nat) (z : Fin n → Bool) :
    liftRing pos m z i = liftRing pos m z ↑(i+n : Nat) := by
  unfold liftRing
  apply congrArg
  apply Fin.ext
  rw [show (↑(i+n : Nat) : Int) + m = i + (m : Int) + n by omega]
  simp [wrap,Int.add_emod]

theorem residue (pos : 0 < n) (f : Int → Bool) (len : Nat) (per : Period f len n)
    (i : Nat) (hi : i < len) : f i = f ↑(i % n) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i < n
    · rw [Nat.mod_eq_of_lt small]
    obtain ⟨k,rfl⟩ : ∃ k, i = k+n := ⟨i-n,by omega⟩
    rw [← per k hi, Nat.add_mod_right]
    exact ih k (by omega) (by omega)

/-- For a prescribed ring origin m, undo that rotation before copying. -/
def launch (pos : 0 < n) (m : Nat) (f : Int → Bool) (j : Fin n) : Bool :=
  f (wrap pos ((j.val : Int) + -(m : Int))).val

theorem launch_read (pos : 0 < n) (m : Nat) (f : Int → Bool) (i : Nat) :
    liftRing pos m (launch pos m f) i = f ↑(i % n) := by
  unfold liftRing launch
  rw [move,Int.add_neg_cancel_right]
  simp [wrap,← Int.ofNat_emod]

theorem matches_iff (hw : 0 < w) (T : Nat) (pos : 0 < n) (m : Nat)
    (q : Unit) (f : Int → Bool) :
    (∃ z : Fin n → Bool, (shift w).diary ((),f) T =
      (shift w).ringDiary pos m (q,z) T) ↔ Period f (w+T) n := by
  constructor
  · rintro ⟨z,eq⟩
    rw [unroll,recover hw] at eq
    intro i hi
    rw [eq i (by omega),eq (i+n) hi,periodic pos m i z]
  · intro per
    refine ⟨launch pos m f, ?_⟩
    rw [unroll,recover hw]
    intro i hi
    rw [launch_read]
    exact residue pos _ _ per i hi

def pulse (x : Int) : Bool := decide (x = 0)

theorem sharp (hw : 0 < w) (T : Nat) (pos : 0 < n) (m : Nat) (q : Unit)
    (z : Fin n → Bool) (same : (shift w).diary ((),pulse) T =
      (shift w).ringDiary pos m (q,z) T) : w+T ≤ n := by
  have per := (matches_iff hw T pos m q pulse).mp ⟨z,same⟩
  apply Nat.le_of_not_gt
  intro short
  have h := per 0 (by omega)
  simp [pulse] at h
  omega

/-- The lower bound is attained for every line, with any ring origin. -/
theorem exact_size (hw : 0 < w) (T : Nat) (pos : 0 < n) (m : Nat) (q : Unit) :
    (∀ f : Int → Bool, ∃ z : Fin n → Bool, (shift w).diary ((),f) T =
      (shift w).ringDiary pos m (q,z) T) ↔ w+T ≤ n := by
  constructor
  · intro h
    obtain ⟨z,same⟩ := h pulse
    exact sharp hw T pos m q z same
  · intro bound f
    apply (matches_iff hw T pos m q f).mpr
    intro i hi
    omega

end Distinctions.Observer.RallyTwin.Shift
