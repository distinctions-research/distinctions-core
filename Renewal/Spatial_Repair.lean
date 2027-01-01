module

public import Std

@[expose] public section

/- A station holding two inherited bits. Their syndrome is a XOR b.
   Each transition below is defined on the entire state, including inputs
   outside the special agreement subspaces used in the experiments. -/
namespace SpatialRepair

structure Local (ι : Type) where
  a : Bool
  b : Bool
  y : Bool
  peers : ι → Bool
  spare : ι → Bool

variable {ι : Type}

def syndrome (u : Local ι) : Bool := u.a ^^ u.b

def damage (P : (ι → Bool) → Bool) (u : Local ι) : Local ι :=
  { u with b := u.b ^^ (u.y ^^ P u.peers) }

def share (u : Local ι) : Local ι :=
  { u with spare := fun i => u.spare i ^^ syndrome u }

def clear (P : (ι → Bool) → Bool) (u : Local ι) : Local ι :=
  { u with y := u.y ^^ (syndrome u ^^ P u.peers) }

def exchange (u : Local ι) : Local ι :=
  { u with b := u.a ^^ u.y, y := syndrome u }

theorem damage_sq (P : (ι → Bool) → Bool) (u : Local ι) :
    damage P (damage P u) = u := by
  rcases u with ⟨a,b,y,p,s⟩
  simp [damage, Bool.xor_assoc]

theorem share_sq (u : Local ι) : share (share u) = u := by
  rcases u with ⟨a,b,y,p,s⟩
  simp [share,syndrome,Bool.xor_assoc]

theorem clear_sq (P : (ι → Bool) → Bool) (u : Local ι) :
    clear P (clear P u) = u := by
  rcases u with ⟨a,b,y,p,s⟩
  simp [clear,syndrome,Bool.xor_assoc]

theorem exchange_sq (u : Local ι) : exchange (exchange u) = u := by
  rcases u with ⟨a,b,y,p,s⟩
  cases a <;> cases b <;> cases y <;> rfl

def service (P : (ι → Bool) → Bool) (u : Local ι) :=
  exchange (clear P (share (damage P u)))

def undo (P : (ι → Bool) → Bool) (u : Local ι) :=
  damage P (share (clear P (exchange u)))

theorem left_inverse (P : (ι → Bool) → Bool) (u : Local ι) :
    undo P (service P u) = u := by
  simp [undo, service, exchange_sq, clear_sq, share_sq, damage_sq]

theorem right_inverse (P : (ι → Bool) → Bool) (u : Local ι) :
    service P (undo P u) = u := by
  simp [undo, service, exchange_sq, clear_sq, share_sq, damage_sq]

theorem station_restored (P : (ι → Bool) → Bool) (u : Local ι) :
    (service P u).a = u.a ∧ (service P u).b = u.b := by
  constructor
  · rfl
  · change (u.a ^^ (u.y ^^ ((u.a ^^ (u.b ^^ (u.y ^^ P u.peers))) ^^ P u.peers))) = u.b
    generalize P u.peers = z
    cases u.a <;> cases u.b <;> cases u.y <;> cases z <;> rfl

theorem failure_and_receipts (P : (ι → Bool) → Bool) (u : Local ι)
    (clean : u.a = u.b) (available : ∀ i, u.spare i = false) :
    syndrome (damage P u) = (u.y ^^ P u.peers) ∧
    (service P u).y = (u.y ^^ P u.peers) ∧
    (∀ i, (service P u).spare i = (u.y ^^ P u.peers)) ∧
    (service P u).peers = u.peers := by
  have e : syndrome (damage P u) = (u.y ^^ P u.peers) := by
    change (u.a ^^ (u.b ^^ (u.y ^^ P u.peers))) = _
    rw [clean]
    cases u.b <;> cases u.y ^^ P u.peers <;> rfl
  refine ⟨e,e,?_,rfl⟩
  intro i
  change (u.spare i ^^ syndrome (damage P u)) = _
  rw [available, e]; simp

/- A second scheme, using incoming correlations instead of local space. -/
def star (d y : Bool) (peers : ι → Bool) :=
  (y, d, fun i => peers i ^^ (y ^^ d))

theorem star_sq (d y : Bool) (peers : ι → Bool) :
    let v := star d y peers
    star v.1 v.2.1 v.2.2 = (d,y,peers) := by
  simp only [star, Prod.mk.injEq, true_and]
  funext i
  cases d <;> cases y <;> cases peers i <;> rfl

theorem star_replicates (d y : Bool) (peers : ι → Bool)
    (h : ∀ i, peers i = y) : star d y peers = (y,d,fun _ => d) := by
  simp only [star, Prod.mk.injEq, true_and]
  funext i
  rw [h i]
  cases y <;> cases d <;> rfl

/- Reversal of the joint circuit with opposite orientation sectors. -/
theorem turn {S : Type} (R C F : S → S)
    (cr : ∀ x, C (R (C x)) = R x)
    (fr : ∀ x, F (R (F x)) = R x)
    (rr : ∀ x, R (R x) = x) (x : S) :
    let D := F ∘ C
    let θ := R ∘ C
    θ (θ x) = x ∧ D (θ (D (θ x))) = x ∧ θ (D (θ (D x))) = x := by
  simp only [Function.comp_apply, cr, fr, rr, and_self]
end SpatialRepair
