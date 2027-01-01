module

public import Std

@[expose] public section

/-!
Seven-letter compiler for the return law. Lean 4.19 with Std alone.

The binary table and its inverse are parameters. The gate assumptions are
explicit below. No finiteness of the set of sites is required. The theorems
do not prove locality of an arbitrary supplied gate, any particular gate's
dynamics, or probability estimates.
-/
namespace Distinctions.Observer.WitnessMerge.Seven

abbrev Color := Fin 4
abbrev Letter := Fin 7

/-- Two-bit exchange. -/
def S (r : Color) : Color := if r = 1 then 2 else if r = 2 then 1 else r

def plus (r s : Color) : Color := Fin.ofNat' 4 (Nat.xor r.val s.val)

def active (r : Color) : Letter := Fin.ofNat' 7 r.val

def dormant (r : Color) : Letter := if r = 0 then 0 else Fin.ofNat' 7 (r.val + 3)

def exposure (h : Letter) : Bool := decide (0 < h.val ∧ h.val < 4)

def delta (h : Letter) : Color :=
  if h.val < 4 then S (Fin.ofNat' 4 h.val) else 0

def raw (h : Letter) : Color :=
  Fin.ofNat' 4 (if h.val < 4 then h.val else h.val - 3)

def bypass (h : Letter) : Letter :=
  if h.val < 4 then active (S (raw h)) else h

def publicBit (r : Color) (c : Bool) : Color := if c then r else 0

def slot (r : Color) (u c : Bool) : Letter :=
  if u then (if c then 0 else active (S r))
  else (if c then active (S r) else dormant r)

def push (e : Color) (z : Letter) : Color := plus (S e) (delta z)
def pull (e : Color) (z : Letter) : Color := S (plus e (delta z))

theorem public_inverse :
    ∀ e : Color, ∀ z : Letter, pull (push e z) z = e ∧ push (pull e z) z = e := by
  decide

theorem S_involution : ∀ r : Color, S (S r) = r := by decide

theorem code_law :
    ∀ (r : Color) (c v : Bool),
    push (publicBit r c) (slot (S r) c v) = publicBit (S r) v := by
  decide

theorem active_law :
    ∀ (r : Color) (u c : Bool), r ≠ 0 → exposure (slot r u c) = (u ^^ c) := by
  decide

/-- Read either side of the label permutation at fixed incoming e.
    rev = true reads the output side. Invalid pairs carry color zero. -/
def read (rev : Bool) (e : Color) (h : Letter) : Color × Bool :=
  if e = 0 then
    (if exposure h == rev then raw h else S (raw h), exposure h)
  else if h = 0 ∨ h = active (if rev then e else S e) then
    (e, decide (h = 0))
  else (0,false)

def mask (e r : Color) : Bool := decide (e ≠ 0 ∧ r ≠ 0)

/-- Write to the opposite side. A color-zero slot bypasses the gate. -/
def write (rev : Bool) (e : Color) (h : Letter) (b : Bool) : Letter :=
  let r := (read rev e h).1
  if r = 0 then bypass h
  else if rev then slot r b (mask e r)
  else slot (S r) (mask e r) b

theorem read_valid :
    ∀ (rev : Bool) (e : Color) (h : Letter),
    (read rev e h).1 = 0 → (read rev e h).2 = false := by decide

theorem decode_written :
    ∀ (rev : Bool) (e : Color) (h : Letter) (b : Bool),
    ((read rev e h).1 = 0 → b = false) →
    read (!rev) e (write rev e h b) = ((read rev e h).1,b) := by
  decide

theorem restore_letter :
    ∀ (rev : Bool) (e : Color) (h : Letter) (b : Bool),
    ((read rev e h).1 = 0 → b = false) →
    write (!rev) e (write rev e h b) (read rev e h).2 = h := by
  decide

theorem read_slot :
    ∀ (r : Color) (u c : Bool),
    (r = 0 → u = false) → (r = 0 → c = false) →
    read false (publicBit r c) (slot r u c) = (r,u) ∧ mask (publicBit r c) r = c := by
  decide

theorem write_slot :
    ∀ (r : Color) (u c v : Bool),
    (r = 0 → u = false) → (r = 0 → c = false) → (r = 0 → v = false) →
    write false (publicBit r c) (slot r u c) v = slot (S r) c v := by
  decide

abbrev Bits (I : Type) := I → Bool
abbrev Colors (I : Type) := I → Color
abbrev Letters (I : Type) := I → Letter
abbrev State (I : Type) := Colors I × Letters I

variable {I : Type}
def off : Bits I := fun _ => false
def add (x y : Bits I) : Bits I := fun i => x i ^^ y i
def allowed (r : Colors I) (x : Bits I) : Prop := ∀ i, r i = 0 → x i = false

theorem cancel (x y : Bits I) : add (add x y) y = x := by
  funext i
  simp [add]

theorem plus_self (x : Bits I) : add x x = off := by
  funext i
  simp [add, off]

theorem plus_off (x : Bits I) : add x off = x := by
  funext i
  simp [add, off]

theorem off_plus (x : Bits I) : add off x = x := by
  funext i
  simp [add, off]

theorem add_allowed {r : Colors I} {x y : Bits I} (a : allowed r x) (b : allowed r y) :
    allowed r (add x y) := by
  intro i h
  simp [add,a i h,b i h]

/-- W false is the ordinary gate. W true is its inverse.
The masked table fixes zero and its mask, and it leaves unsupported
coordinates unused in both directions. -/
structure Gates (I : Type) where
  W : Bool → Colors I → Bits I → Bits I → Bits I
  inv : ∀ rev r c u, W (!rev) r c (W rev r c u) = u
  legal : ∀ rev r c u, allowed r c → allowed r u → allowed r (W rev r c u)
  fixes_zero : ∀ r c, allowed r c → W false r c off = off
  fixes_mask : ∀ r c, allowed r c → W false r c c = c

def op (G : Gates I) (rev : Bool) (r : Colors I) (c u : Bits I) : Bits I :=
  if rev then G.W true r c (add u c) else add (G.W false r c u) c

theorem op_inverse (G : Gates I) (rev : Bool) (r : Colors I) (c u : Bits I) :
    op G (!rev) r c (op G rev r c u) = u := by
  cases rev
  · change G.W true r c (add (add (G.W false r c u) c) c) = u
    rw [cancel]
    exact G.inv false r c u
  · change add (G.W false r c (G.W true r c (add u c))) c = u
    have h : G.W false r c (G.W true r c (add u c)) = add u c :=
      G.inv true r c _
    rw [h, cancel]

theorem op_allowed (G : Gates I) (rev : Bool) {r : Colors I} {c u : Bits I}
    (hc : allowed r c) (hu : allowed r u) : allowed r (op G rev r c u) := by
  cases rev
  · exact add_allowed (G.legal false r c u hc hu) hc
  · exact G.legal true r c _ hc (add_allowed hu hc)

def colors (rev : Bool) (e : Colors I) (h : Letters I) : Colors I :=
  fun i => (read rev (e i) (h i)).1

def bits (rev : Bool) (e : Colors I) (h : Letters I) : Bits I :=
  fun i => (read rev (e i) (h i)).2

def flags (e r : Colors I) : Bits I := fun i => mask (e i) (r i)

def extracted (G : Gates I) (rev : Bool) (e : Colors I) (h : Letters I) : Bits I :=
  let r := colors rev e h
  op G rev r (flags e r) (bits rev e h)

def labels (G : Gates I) (rev : Bool) (e : Colors I) (h : Letters I) : Letters I :=
  fun i => write rev (e i) (h i) (extracted G rev e h i)

theorem extract_allowed (G : Gates I) (rev : Bool) (e : Colors I) (h : Letters I) :
    allowed (colors rev e h) (extracted G rev e h) := by
  apply op_allowed
  · intro i hi
    simp [flags,mask,hi]
  · intro i
    exact read_valid rev (e i) (h i)

/-- Reversibility on all words, including those outside the encoded sector. -/
theorem labels_inverse (G : Gates I) (rev : Bool) (e : Colors I) (h : Letters I) :
    labels G (!rev) e (labels G rev e h) = h := by
  have hv := extract_allowed G rev e h
  have rd (i : I) := decode_written rev (e i) (h i) (extracted G rev e h i) (hv i)
  have hr : colors (!rev) e (labels G rev e h) = colors rev e h := by
    funext i
    have hh := congrArg Prod.fst (rd i)
    exact hh
  have hb : bits (!rev) e (labels G rev e h) = extracted G rev e h := by
    funext i
    exact congrArg Prod.snd (rd i)
  have hx : extracted G (!rev) e (labels G rev e h) = bits rev e h := by
    unfold extracted
    dsimp only
    rw [hr,hb]
    exact op_inverse G rev _ _ _
  funext i
  change write (!rev) (e i) (labels G rev e h i)
    (extracted G (!rev) e (labels G rev e h) i) = h i
  rw [hx]
  exact restore_letter rev (e i) (h i) _ (hv i)

def forward (e : Colors I) (h : Letters I) : Colors I := fun i => push (e i) (h i)
def backward (e : Colors I) (h : Letters I) : Colors I := fun i => pull (e i) (h i)

def tick (G : Gates I) (x : State I) : State I :=
  let z := labels G false x.1 x.2
  (forward x.1 z, z)

def untick (G : Gates I) (x : State I) : State I :=
  let e := backward x.1 x.2
  (e, labels G true e x.2)

theorem tick_inverse (G : Gates I) (x : State I) :
    untick G (tick G x) = x ∧ tick G (untick G x) = x := by
  have h₁ (e : Colors I) (z : Letters I) : backward (forward e z) z = e :=
    funext (fun i => (public_inverse (e i) (z i)).1)
  have h₂ (e : Colors I) (z : Letters I) : forward (backward e z) z = e :=
    funext (fun i => (public_inverse (e i) (z i)).2)
  have h₃ (e : Colors I) (z : Letters I) :
      labels G true e (labels G false e z) = z := labels_inverse G false e z
  have h₄ (e : Colors I) (z : Letters I) :
      labels G false e (labels G true e z) = z := labels_inverse G true e z
  simp [tick,untick,h₁,h₂,h₃,h₄]

def reflect (r : Colors I) : Colors I := fun i => S (r i)
def showBits (r : Colors I) (x : Bits I) : Colors I := fun i => publicBit (r i) (x i)
def record (r : Colors I) (u c : Bits I) : Letters I :=
  fun i => slot (r i) (u i) (c i)
def encode (r : Colors I) (u c : Bits I) : State I := (showBits r c, record r u c)

theorem reflect_twice (r : Colors I) : reflect (reflect r) = r :=
  funext (fun i => S_involution (r i))

theorem reflect_allowed {r : Colors I} {x : Bits I} (h : allowed r x) :
    allowed (reflect r) x := by
  intro i hi
  apply h i
  have hh := congrArg S hi
  exact (S_involution (r i)).symm.trans hh

theorem tick_encoded (G : Gates I) (r : Colors I) (u c : Bits I)
    (hu : allowed r u) (hc : allowed r c) :
    tick G (encode r u c) = encode (reflect r) c (op G false r c u) := by
  have rd (i : I) := read_slot (r i) (u i) (c i) (hu i) (hc i)
  have hr : colors false (showBits r c) (record r u c) = r := by
    funext i
    exact congrArg Prod.fst (rd i).1
  have hb : bits false (showBits r c) (record r u c) = u := by
    funext i
    exact congrArg Prod.snd (rd i).1
  have hm : flags (showBits r c) r = c := funext (fun i => (rd i).2)
  have hx : extracted G false (showBits r c) (record r u c) = op G false r c u := by
    unfold extracted
    dsimp only
    rw [hr,hb,hm]
  have hy : labels G false (showBits r c) (record r u c) =
      record (reflect r) c (op G false r c u) := by
    unfold labels
    rw [hx]
    funext i
    exact write_slot (r i) (u i) (c i) _ (hu i) (hc i) (op_allowed G false hc hu i)
  change (forward (showBits r c) (labels G false (showBits r c) (record r u c)),
    labels G false (showBits r c) (record r u c)) = _
  rw [hy]
  apply Prod.ext
  · funext i
    exact code_law (r i) (c i) _
  · rfl

def V (G : Gates I) (r : Colors I) (x : Bits I) : Bits I := G.W false r off x

theorem off_allowed (r : Colors I) : allowed r off := fun _ _ => rfl

/-- The binary phase identities, with color held fixed. -/
theorem binary_triple (G : Gates I) (r : Colors I) (x : Bits I)
    (hx : allowed r x) :
    op G false r x x = off ∧ op G false r off x = V G r x ∧
    op G false r (V G r x) off = V G r x := by
  have hv : allowed r (V G r x) := G.legal false r off x (off_allowed r) hx
  refine ⟨?_,?_,?_⟩
  · change add (G.W false r x x) x = off
    rw [G.fixes_mask r x hx,plus_self]
  · exact plus_off (V G r x)
  · change add (G.W false r (V G r x) off) (V G r x) = V G r x
    rw [G.fixes_zero r (V G r x) hv,off_plus]

/-- Physical colors alternate. The single ordinary table call therefore uses
the reflected color. A gate depending only on the tag classes has the same
ordinary action in either orientation. -/
theorem three_returns (G : Gates I) (r : Colors I) (x : Bits I) (hx : allowed r x) :
    let y := V G (reflect r) x
    tick G (encode r x x) = encode (reflect r) x off ∧
    tick G (tick G (encode r x x)) = encode r off y ∧
    tick G (tick G (tick G (encode r x x))) = encode (reflect r) y y := by
  let y := V G (reflect r) x
  have hy' : allowed (reflect r) y :=
    G.legal false (reflect r) off x (off_allowed _) (reflect_allowed hx)
  have hy : allowed r y := by
    have h := reflect_allowed hy'
    rw [reflect_twice] at h
    exact h
  have f : tick G (encode r x x) = encode (reflect r) x off := by
    rw [tick_encoded G r x x hx hx,(binary_triple G r x hx).1]
  have s : tick G (tick G (encode r x x)) = encode r off y := by
    rw [f,tick_encoded G (reflect r) x off (reflect_allowed hx) (off_allowed _),
      reflect_twice,(binary_triple G (reflect r) x (reflect_allowed hx)).2.1]
  have last : op G false r y off = y := by
    change add (G.W false r y off) y = y
    rw [G.fixes_zero r y hy,off_plus]
  exact ⟨f,s,by rw [s,tick_encoded G r off y (off_allowed _) hy,last]⟩

def occupied (r : Colors I) : Bits I := fun i => decide (r i ≠ 0)

theorem launch (r : Colors I) :
    allowed r (occupied r) ∧ encode r (occupied r) (occupied r) = (r,fun _ => 0) := by
  constructor
  · intro i h
    simp [occupied,h]
  · have h : ∀ a : Color,
        publicBit a (decide (a ≠ 0)) = a ∧ slot a (decide (a ≠ 0)) (decide (a ≠ 0)) = 0 := by
      decide
    exact Prod.ext (funext (fun i => (h (r i)).1)) (funext (fun i => (h (r i)).2))

theorem immediate_capture (G : Gates I) (r : Colors I) :
    (tick G (r,fun _ => 0)).1 = (fun _ => 0) := by
  rw [← (launch r).2,(three_returns G r (occupied r) (launch r).1).1]
  rfl

/-- Orientation independence is needed only for the ordinary gate. -/
def TagInvariant (G : Gates I) : Prop :=
  ∀ r x, V G (reflect r) x = V G r x

def iterate {A : Type} (f : A → A) (x : A) : Nat → A
  | 0 => x
  | n+1 => f (iterate f x n)

def triple (G : Gates I) (s : State I) := tick G (tick G (tick G s))

theorem reflect_orbit (r : Colors I) (n : Nat) :
    iterate reflect r n = r ∨ iterate reflect r n = reflect r := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [iterate]
    cases ih with
    | inl h => exact Or.inr (congrArg reflect h)
    | inr h => exact Or.inl ((congrArg reflect h).trans (reflect_twice r))

/-- The entire physical trajectory at the three-return cuts, for a single
ordinary gate independent of the two orientations. -/
theorem compile_all (G : Gates I) (hs : TagInvariant G) (r : Colors I)
    (x : Bits I) (hx : allowed r x) (n : Nat) :
    let rₙ := iterate reflect r n
    let xₙ := iterate (V G r) x n
    allowed rₙ xₙ ∧ iterate (triple G) (encode r x x) n = encode rₙ xₙ xₙ := by
  induction n with
  | zero => exact ⟨hx,rfl⟩
  | succ n ih =>
    let a := iterate reflect r n
    let b := iterate (V G r) x n
    have hab : allowed a b := ih.1
    have hv : V G (reflect a) b = V G r b := by
      rw [hs a b]
      change V G (iterate reflect r n) b = _
      cases reflect_orbit r n with
      | inl h => rw [h]
      | inr h => rw [h,hs r b]
    change allowed (reflect a) (V G r b) ∧
      triple G (iterate (triple G) (encode r x x) n) =
        encode (reflect a) (V G r b) (V G r b)
    rw [← hv,ih.2]
    exact ⟨G.legal false (reflect a) off b (off_allowed _) (reflect_allowed hab),
      (three_returns G a b hab).2.2⟩

theorem compile_launch (G : Gates I) (hs : TagInvariant G) (r : Colors I) (n : Nat) :
    let xₙ := iterate (V G r) (occupied r) n
    iterate (triple G) (r,fun _ => 0) n = encode (iterate reflect r n) xₙ xₙ := by
  rw [← (launch r).2]
  exact (compile_all G hs r (occupied r) (launch r).1 n).2

end Distinctions.Observer.WitnessMerge.Seven
