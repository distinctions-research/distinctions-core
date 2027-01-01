module

public import Std

@[expose] public section

/-!
# Reciprocal demands, two triangles and one joint block

A direct integer argument for the six-column program in
*What should three readers remember?*, §§1–3. Readers are 0, 1, 2.
The pair numbered i omits i. Forward jobs are 12,20,01 respectively,
and reverse jobs are 21,02,10. The tail requests the bit, the head owns it.

The proof avoids the polyhedral enumeration of the six-reader paper.
First derive 15 resource cuts. Then construct an integer packing realizing
every target permitted by those cuts. This proves integrality of the best
value even against rational packings. It makes no claim about each vertex.
-/

namespace Distinctions.Networks

structure Caps where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  b0 : Nat
  b1 : Nat
  b2 : Nat
  s0 : Nat
  s1 : Nat
  s2 : Nat

def Caps.jobs (c : Caps) := c.a0 + c.a1 + c.a2 + c.b0 + c.b1 + c.b2

def Caps.scale (c : Caps) (n : Nat) : Caps :=
  ⟨n*c.a0, n*c.a1, n*c.a2, n*c.b0, n*c.b1, n*c.b2, n*c.s0, n*c.s1, n*c.s2⟩

/-- Three pair counts, two oriented cycle counts, joint block count. -/
def Pack (c : Caps) (h : Nat) : Prop :=
  ∃ p q r u v z : Nat,
    p + u + z ≤ c.a0 ∧ q + u + z ≤ c.a1 ∧ r + u + z ≤ c.a2 ∧
    p + v + z ≤ c.b0 ∧ q + v + z ≤ c.b1 ∧ r + v + z ≤ c.b2 ∧
    q + r + u + v + z ≤ c.s0 ∧ p + r + u + v + z ≤ c.s1 ∧
    p + q + u + v + z ≤ c.s2 ∧
    h = p + q + r + u + v + 2*z

/-- Two stores, one store and one word, or three jobs forming an acyclic tournament. -/
def Cuts (c : Caps) (h : Nat) : Prop :=
  h ≤ c.s0 + c.s1 ∧ h ≤ c.s0 + c.s2 ∧ h ≤ c.s1 + c.s2 ∧
  h ≤ c.s0 + c.a0 ∧ h ≤ c.s1 + c.a1 ∧ h ≤ c.s2 + c.a2 ∧
  h ≤ c.s0 + c.b0 ∧ h ≤ c.s1 + c.b1 ∧ h ≤ c.s2 + c.b2 ∧
  h ≤ c.a0 + c.a1 + c.b2 ∧ h ≤ c.a0 + c.b1 + c.a2 ∧
  h ≤ c.b0 + c.a1 + c.a2 ∧ h ≤ c.a0 + c.b1 + c.b2 ∧
  h ≤ c.b0 + c.a1 + c.b2 ∧ h ≤ c.b0 + c.b1 + c.a2

theorem pack_cuts {c : Caps} {h : Nat} (H : Pack c h) : Cuts c h := by
  obtain ⟨p,q,r,u,v,z,_,_,_,_,_,_,_,_,_,_⟩ := H
  unfold Cuts
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
         by omega, by omega, by omega, by omega, by omega, by omega,
         by omega, by omega, by omega⟩

private theorem fill (l m n a b c u v h : Nat)
    (ha : l ≤ a) (hb : m ≤ b) (hc : n ≤ c)
    (hl : l + m + n ≤ h) (hu : h ≤ a + b + c + u + v) :
    ∃ p q r x y : Nat, l ≤ p ∧ p ≤ a ∧ m ≤ q ∧ q ≤ b ∧ n ≤ r ∧ r ≤ c ∧
      x ≤ u ∧ y ≤ v ∧ h = p + q + r + x + y := by
  let p := min a (h - m - n)
  have pL : l ≤ p := by omega
  have pU : p ≤ a := by omega
  have pLo : p + m + n ≤ h := by omega
  have pHi : h ≤ p + b + c + u + v := by omega
  let q := min b (h - p - n)
  have qL : m ≤ q := by omega
  have qU : q ≤ b := by omega
  have qLo : p + q + n ≤ h := by omega
  have qHi : h ≤ p + q + c + u + v := by omega
  let r := min c (h - p - q)
  have rL : n ≤ r := by omega
  have rU : r ≤ c := by omega
  have rLo : p + q + r ≤ h := by omega
  have rHi : h ≤ p + q + r + u + v := by omega
  let x := min u (h - p - q - r)
  exact ⟨p,q,r,x,h-p-q-r-x,pL,pU,qL,qU,rL,rU,by omega,by omega,by omega⟩

private theorem minThree (x y z h d : Nat)
    (hx : h ≤ d + x) (hy : h ≤ d + y) (hz : h ≤ d + z) :
    h ≤ d + min x (min y z) := by omega

/-- With reciprocal exchanges maximal, the residual capacities contain
enough triangles. Storage is accounted for later. -/
private theorem triangleBudget (c : Caps) (h a b d : Nat)
    (ha : a = min c.a0 c.b0) (hb : b = min c.a1 c.b1)
    (hd : d = min c.a2 c.b2) (H : Cuts c h) :
    h ≤ a + b + d + min (c.a0-a) (min (c.a1-b) (c.a2-d)) +
                      min (c.b0-a) (min (c.b1-b) (c.b2-d)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := H
  apply minThree
  · rw [Nat.add_right_comm]
    apply minThree <;> omega
  · rw [Nat.add_right_comm]
    apply minThree <;> omega
  · rw [Nat.add_right_comm]
    apply minThree <;> omega


private theorem residualRooms (a b d x y z : Nat) (ax : a ≤ x) (byy : b ≤ y) (dz : d ≤ z) :
    let t := min (x-a) (min (y-b) (z-d))
    a+t ≤ x ∧ b+t ≤ y ∧ d+t ≤ z := by
  dsimp
  omega

set_option maxHeartbeats 600000 in
/-- Main integer packing theorem, valid also for zero job or storage counts. -/
theorem cuts_pack {c : Caps} {h : Nat} (H : Cuts c h) : Pack c h := by
  let a := min c.a0 c.b0
  let b := min c.a1 c.b1
  let d := min c.a2 c.b2
  let u := min (c.a0-a) (min (c.a1-b) (c.a2-d))
  let v := min (c.b0-a) (min (c.b1-b) (c.b2-d))
  have hold := H
  obtain ⟨hs01,hs02,hs12,ha0,ha1,ha2,hb0,hb1,hb2,_⟩ := H
  let l := h - c.s0
  let m := h - c.s1
  let n := h - c.s2
  have la : l ≤ a := by omega
  have mb : m ≤ b := by omega
  have nd : n ≤ d := by omega
  by_cases lo : l + m + n ≤ h
  · obtain ⟨au,bu,du⟩ := residualRooms a b d c.a0 c.a1 c.a2
      (Nat.min_le_left _ _) (Nat.min_le_left _ _) (Nat.min_le_left _ _)
    obtain ⟨av,bv,dv⟩ := residualRooms a b d c.b0 c.b1 c.b2
      (Nat.min_le_right _ _) (Nat.min_le_right _ _) (Nat.min_le_right _ _)
    have budget : h ≤ a + b + d + u + v := triangleBudget c h a b d rfl rfl rfl hold
    obtain ⟨p,q,r,x,y,pl,pa,qm,qb,rn,rd,xu,yv,eq⟩ := fill l m n a b d u v h la mb nd lo budget
    have step : ∀ i j k t w : Nat, i ≤ j → k ≤ t → j + t ≤ w → i + k + 0 ≤ w := by
      intro i j k t w ij kt s
      exact Nat.le_trans (Nat.add_le_add ij kt : i+k ≤ j+t) s
    refine ⟨p,q,r,x,y,0,step _ _ _ _ _ pa xu au,step _ _ _ _ _ qb xu bu,step _ _ _ _ _ rd xu du,
      step _ _ _ _ _ pa yv av,step _ _ _ _ _ qb yv bv,step _ _ _ _ _ rd yv dv,?_,?_,?_,?_⟩
    all_goals clear au av bu bv du dv budget xu yv pa qb rd la mb nd
    all_goals omega
  · -- All stores tight. Replace excess reciprocal pairs with joint blocks.
    clear la mb nd
    let z := l + m + n - h
    have lm : l + m ≤ h := by omega
    have ln : l + n ≤ h := by omega
    have mn : m + n ≤ h := by omega
    have zl : z ≤ l := by omega
    have zm : z ≤ m := by omega
    have zn : z ≤ n := by omega
    exact ⟨l-z,m-z,n-z,0,0,z,by omega,by omega,by omega,by omega,by omega,
           by omega,by omega,by omega,by omega,by omega⟩

theorem packing_characterization (c : Caps) (h : Nat) : Pack c h ↔ Cuts c h :=
  ⟨pack_cuts, cuts_pack⟩

theorem cuts_scale (c : Caps) (h n : Nat) (pos : 0 < n) :
    Cuts (c.scale n) (n*h) ↔ Cuts c h := by
  have cancel : ∀ x : Nat, n*h ≤ n*x ↔ h ≤ x := fun _ => Nat.mul_le_mul_left_iff pos
  unfold Cuts Caps.scale
  simp only [← Nat.mul_add, cancel]

theorem pack_scale (c : Caps) (h n : Nat) (pos : 0 < n) :
    Pack (c.scale n) (n*h) ↔ Pack c h := by
  rw [packing_characterization, packing_characterization, cuts_scale c h n pos]

/-- If one extra integral bit is unattainable, no scaled packing can exceed
the original budget, even by a single unit at an arbitrarily large scale. -/
theorem no_fractional_gain {c : Caps} {h n k : Nat}
    (no : ¬Pack c (h+1)) (_pos : 0 < n) (P : Pack (c.scale n) k) :
    k ≤ n*h := by
  have H := pack_cuts P
  apply Classical.byContradiction
  intro contra
  apply no
  apply cuts_pack
  obtain ⟨a,b,d,e,f,g,i,j,l,m,o,p,q,r,s⟩ := H
  have lift : ∀ x : Nat, k ≤ n*x → h+1 ≤ x := by
    intro x hx
    apply Classical.byContradiction
    intro hu
    have t := Nat.mul_le_mul_left n (show x ≤ h by omega)
    omega
  unfold Cuts
  simp only [Caps.scale] at a b d e f g i j l m o p q r s
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply lift <;> simp only [Nat.mul_add] <;> assumption

end Distinctions.Networks
