module

public import CollisionArms

@[expose] public section

/-!
# What a conserved diagonal site charge can price

A local charge table has eight entries, one for each computational
basis word of three tracks. Translation invariance uses the same table
at each site. Conservation means equality on every input/output pair
with nonzero matrix entry. On a finite register this is equivalent to
commutation with the diagonal sum. The proof uses a ring of three
sites. A universal table must in particular work there. The converse
splits the charge into independently transported terms.
-/

namespace Collision.Price

structure Site where
  mark : Bool
  east : Bool
  west : Bool
  deriving DecidableEq

def empty : Site := ⟨false,false,false⟩
def left : Site := ⟨true,true,false⟩
def right : Site := ⟨false,false,true⟩

def moved (prev here next : Site) : Site :=
  ⟨here.mark ^^ here.east ^^ here.west, prev.east, next.west⟩

/-- The right neighbor in the control is read after motion. Both
Hadamard diagonal entries are nonzero. Flips preserve blankness. -/
def support (x next y : Site) : Prop :=
  y = x ∨ (next = empty ∧
    ((x = left ∧ y = right) ∨ (x = right ∧ y = left)))

def conserved (q : Site → Int) : Prop :=
  ∀ a b c u v w : Site,
    support (moved c a b) (moved a b c) u →
    support (moved a b c) (moved b c a) v →
    support (moved b c a) (moved c a b) w →
    q a + q b + q c = q u + q v + q w

def table (base price : Int) (a : Site) : Int :=
  base + (if a.east then price else 0) + (if a.west then price else 0)

theorem motion (q : Site → Int) (h : conserved q) (a b c : Site) :
    q a + q b + q c = q (moved c a b) + q (moved a b c) + q (moved b c a) :=
  h a b c _ _ _ (.inl rfl) (.inl rfl) (.inl rfl)

theorem equal_directions (q : Site → Int) (h : conserved q) : q left = q right := by
  let dot : Site := ⟨true,false,false⟩
  have a : q left + q dot + q empty = q empty + q left + q empty :=
    motion q h left dot empty
  have b : q left + q dot + q empty = q empty + q right + q empty :=
    h left dot empty empty right empty (.inl rfl) (.inr ⟨rfl, .inl ⟨rfl,rfl⟩⟩) (.inl rfl)
  omega

theorem rigid (q : Site → Int) (h : conserved q) :
    q = table (q empty) (q right - q empty) := by
  have m := equal_directions q h
  have one := motion q h ⟨false,true,false⟩ empty empty
  have two := motion q h left empty empty
  have three := motion q h ⟨true,false,true⟩ empty empty
  have four := motion q h ⟨false,true,true⟩ empty empty
  have five := motion q h ⟨true,true,true⟩ empty empty
  simp [moved,empty,left,right] at m one two three four five
  funext ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> simp [table,right,empty] <;> omega

theorem block_price (base p : Int) {x next y : Site} (ok : support x next y) :
    table base p y = table base p x := by
  rcases ok with rfl | ⟨_,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ <;> simp [table,left,right]

/-- A local balance equation independent of the ring size. -/
theorem flow (base p : Int) (a b c y : Site) {z : Site}
    (ok : support (moved a b c) z y) :
    table base p y = base + (if a.east then p else 0) + (if c.west then p else 0) :=
  block_price base p ok

theorem sufficient (base p : Int) : conserved (table base p) := by
  intro a b c u v w hu hv hw
  rw [flow base p c a b u hu, flow base p a b c v hv, flow base p b c a w hw]
  unfold table
  omega

theorem classification (q : Site → Int) :
    conserved q ↔ ∃ base p, q = table base p := by
  constructor
  · intro h
    exact ⟨_,_,rigid q h⟩
  · rintro ⟨base,p,rfl⟩
    exact sufficient base p

theorem free_mark (q : Site → Int) (h : conserved q) (e w : Bool) :
    q ⟨true,e,w⟩ = q ⟨false,e,w⟩ := by rw [rigid q h]; rfl

end Collision.Price
