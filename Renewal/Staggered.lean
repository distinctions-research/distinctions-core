module

public import ConeSelect

@[expose] public section

/-!
# A copy-free sector of the paired vacancy generator

An edge flips its two endpoint signs with the coefficient from
Cone.edge, up to a phase. At pure conversion, a single defect relative
to the alternating word moves along incident edges. The word without
defects is killed by every work term separately.
-/
namespace Staggered

def ordered (J h : Int) (b w : Int → Bool) (n : Int) :=
  ∀ i, 0 ≤ i → i < n →
    Cone.edge J h (b i) (w i) = 0 ∧ Cone.edge J h (b i) (w ((i+1)%n)) = 0

theorem dark (J h : Int) (s : Bool) (a : Cone.common J h) (u : Cone.creates J h) :
    Cone.edge J h s (!s) = 0 ∧ Cone.edge J h s s ≠ 0 := by
  obtain ⟨r,q⟩ := (Cone.selection J h).mp ⟨a,u⟩
  cases s <;> simp [Cone.edge,r,q]

theorem mixed {J h : Int} (a : Cone.common J h) (u : Cone.creates J h)
    (s t : Bool) : Cone.edge J h s t = 0 ↔ t = !s := by
  obtain ⟨r,q⟩ := (Cone.selection J h).mp ⟨a,u⟩
  cases s <;> cases t <;> simp [Cone.edge,r,q]

theorem only_words {J h n : Int} (a : Cone.common J h) (u : Cone.creates J h)
    (b w : Int → Bool) (ok : ordered J h b w n) (i : Int) (lo : 0 ≤ i) (hi : i < n) :
    b i = b 0 ∧ w i = !b 0 := by
  have step (j : Int) (p : 0 ≤ j) (q : j+1 < n) : b (j+1) = b j := by
    have e := (mixed a u _ _).mp (ok j p (by omega)).2
    rw [Int.emod_eq_of_lt (by omega) q] at e
    have f := (mixed a u _ _).mp (ok (j+1) (by omega) q).1
    rw [e] at f
    exact (Bool.not_inj f).symm
  have const (m : Nat) (hm : (m:Int) < n) : b (m:Int) = b 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Int.natCast_succ]
      exact (step m (by omega) (by omega)).trans (ih (by omega))
  have e : b i = b 0 := by simpa [Int.toNat_of_nonneg lo] using const i.toNat (by omega)
  exact ⟨e,by rw [(mixed a u _ _).mp (ok i lo hi).1,e]⟩

/-- Defect bits relative to black=false, white=true. -/
theorem defect {J h : Int} (a : Cone.common J h) (u : Cone.creates J h)
    (p q : Bool) :
    (Cone.edge J h p (!q) ≠ 0 ↔ p ≠ q) ∧
    (Cone.edge J h p (!q) ≠ 0 → (!p, !!q) = (q, !p)) := by
  obtain ⟨r,v⟩ := (Cone.selection J h).mp ⟨a,u⟩
  cases p <;> cases q <;> simp [Cone.edge,r,v]


/- The matrix sum can use arbitrary phases, including spectator signs.
Entries with zero reduced coefficient send zero amplitude.
No positivity, cancellation between different edges or trace is used. -/
variable {A : Type} [Zero A] [Add A]
def workSum (J h : Int) (s : Bool) (applyEdge : (Int × Int) → Int → A)
    : List (Int × Int) → A
  | [] => 0
  | e::es => applyEdge e (Cone.edge J h s (!s)) + workSum J h s applyEdge es

theorem all_edges (J h : Int) (s : Bool) (a : Cone.common J h) (u : Cone.creates J h)
    (addZero : ∀ x : A, x+0=x) (applyEdge : (Int × Int) → Int → A)
    (kill : ∀ e, applyEdge e 0 = 0) (contacts : List (Int × Int)) :
    workSum J h s applyEdge contacts = 0 := by
  induction contacts with
  | nil => rfl
  | cons e es ih => rw [workSum,(dark J h s a u).1,kill,ih,addZero]

/-- A whole power of the generator intertwines as soon as one step does.
In the finite dimensional application this identifies every Taylor term. -/
def iter {X : Type} (g : X → X) (v : X) : Nat → X
  | 0 => v
  | t+1 => g (iter g v t)

theorem powers {X Y : Type} (small : X → X) (large : Y → Y) (embed : X → Y)
    (h : ∀ x, large (embed x) = embed (small x)) (x : X) (t : Nat) :
    iter large (embed x) t = embed (iter small x t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iter,iter,ih,h]

end Staggered
