module

public import Distinctions.Observer.RallyTransferStrip

@[expose] public section

/-!
# What would establish parentage?

Count all five incident particles, fixing an exact successor state and
any set of admissible key triples on the remaining outputs. The global
permutation makes this a count on the outgoing cut. The extra three
keys, and no restrictions on their signs, specify the predecessor.
-/

namespace Distinctions.Observer.RallyTransfer

open Finset

abbrev Boundary := Pair × Triple × Visitors

/-- The pair occupies the A,B slots on entry and Y,Z on exit.
The three other slots are X,Y,Z on entry and A,B,X on exit. -/
def circuit (u : Boundary) : Boundary :=
  let (w,(x,y,z),(c,d,e)) := u
  let (a,b,t,f,g) := run w.1 w.2 (x,c) (y,d) (z,e)
  ((f,g),(a.1,b.1,t.1),(a.2,b.2,t.2))

def unvisit (a b x : Particle) : Particle × Particle × Particle :=
  let (q,y) := gate b x
  let (p,z) := gate a y
  (p,q,z)

theorem unvisit_visit (a b x : Particle) :
    let t := visit a b x
    unvisit t.1 t.2.1 t.2.2 = (a,b,x) := by
  simp only [visit,unvisit,self_inverse]

def undo (u : Boundary) : Boundary :=
  let (⟨y,z⟩,(i,j,k),(a,b,c)) := u
  let (a₂,b₂,z₀) := unvisit (i,a) (j,b) z
  let (a₁,b₁,y₀) := unvisit a₂ b₂ y
  let (a₀,b₀,x₀) := unvisit a₁ b₁ (k,c)
  ((a₀,b₀),(x₀.1,y₀.1,z₀.1),(x₀.2,y₀.2,z₀.2))

theorem undo_circuit (u : Boundary) : undo (circuit u) = u := by
  rcases u with ⟨⟨a,b⟩,⟨x,y,z⟩,⟨c,d,e⟩⟩
  have eta (p : Particle) : (p.1,p.2) = p := rfl
  simp only [circuit,run,undo,eta,unvisit_visit]

noncomputable def circuitPerm : Equiv.Perm Boundary :=
  Equiv.ofBijective circuit ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨Function.LeftInverse.injective undo_circuit,rfl⟩)

/-- Keys of an eligible source and the prescribed three visitors. -/
def relay (u : Boundary) : Bool :=
  let k := u.1.1.1
  !tau k && (u.1.2.1 == k) && (u.2.1 == (xor k 3,xor k 2,k))

def residue (h : Key) : Triple := (xor h 4,h,xor h 4)

private theorem successor_keys (k : Key) (hk : tau k = false) :
    tau (xor k 1) = false ∧ xor (xor k 1) 1 = k ∧ xor (xor k 1) 4 = xor k 5 :=
  (show ∀ i : Key, tau i = false →
    tau (xor i 1) = false ∧ xor (xor i 1) 1 = i ∧ xor (xor i 1) 4 = xor i 5 by decide) k hk

private theorem relay_output (k : Key) (hk : tau k = false) (a b c d e : Bool) :
    circuit (((k,a),(k,b)),(xor k 3,xor k 2,k),(c,d,e)) =
      (((xor k 1,b ^^ c),(xor k 1,a ^^ c)),residue (xor k 1),(d,d ^^ e,c)) := by
  simp only [circuit,transfer k hk,residue,(successor_keys k hk).2.2]

/-- Every sign pattern on an exit with these keys is possible under a transfer. -/
theorem relay_iff (u : Boundary) {r : Bool} (hw : carries (circuit u).1 r) :
    relay u = true ↔ (circuit u).2.1 = residue (circuit u).1.1.1 := by
  constructor
  · rcases u with ⟨⟨⟨k,a⟩,⟨l,b⟩⟩,t,⟨c,d,e⟩⟩
    simp only [relay,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq]
    rintro ⟨⟨hk,hl⟩,ht⟩
    subst l t
    rw [relay_output k hk]
  · intro he
    obtain ⟨h,a,b,hh,hw,_⟩ := hw
    obtain ⟨hk,h1,_⟩ := successor_keys h hh
    have recover : ∀ i j : Bool, ((i ^^ j) ^^ j) = i ∧ (j ^^ (j ^^ i)) = i := by decide
    obtain ⟨d,e,c,t⟩ : ∃ d e c, (circuit u).2.2 = (d,e,c) :=
      ⟨_,_,_,rfl⟩
    let k := xor h 1
    let v : Boundary := (((k,b ^^ c),(k,a ^^ c)),(xor k 3,xor k 2,k),(c,d,d ^^ e))
    have eq : circuit v = circuit u := by
      dsimp only [v]
      rw [relay_output _ hk,h1,(recover a c).1,(recover b c).1,(recover e d).2]
      exact Prod.ext hw.symm (Prod.ext (by rw [he,hw]) t.symm)
    have uv : v = u := circuitPerm.injective eq
    rw [← uv]
    simp [relay,v,k,hk]

/-- Allow arbitrary joint information about the other three keys.
The exact observed pair includes both signs. -/
def observation (w : Pair) (E : Finset Triple) : Finset Boundary :=
  {u | (circuit u).1 = w ∧ (circuit u).2.1 ∈ E}

theorem observation_count (w : Pair) (E : Finset Triple) :
    (observation w E).card = E.card * 8 := by
  let p := fun u : Boundary => u.1 = w ∧ u.2.1 ∈ E
  have eq : (observation w E).card = (#({w} ×ˢ (E ×ˢ (univ : Finset Visitors)))) := by
    have image : {w} ×ˢ (E ×ˢ (univ : Finset Visitors)) = univ.filter p := by
      ext u
      simp only [p,mem_product,mem_singleton,mem_filter,mem_univ,and_true,true_and]
    rw [image,observation,card_filter,card_filter]
    exact Equiv.sum_comp circuitPerm (fun u => if p u then (1 : ℕ) else 0)
  rw [eq]
  simp [Visitors,Fintype.card_prod]

theorem relay_count (w : Pair) {r : Bool} (hw : carries w r) (E : Finset Triple) :
    #{u ∈ observation w E | relay u} = if residue w.1.1 ∈ E then 8 else 0 := by
  have eq : {u ∈ observation w E | relay u} = observation w (E ∩ {residue w.1.1}) := by
    ext u
    simp only [observation,mem_filter,mem_univ,true_and,mem_inter,mem_singleton]
    by_cases h : (circuit u).1 = w
    · rw [relay_iff u (h.symm ▸ hw : carries (circuit u).1 r),h]
      simp
    · simp [h]
  rw [eq,observation_count]
  split
  · next h => rw [inter_eq_right.mpr (singleton_subset_iff.mpr h),card_singleton]
  · next h => simp [h]

/-- Under the uniform five-particle law the posterior is 8 / 4096 = 1 / 512. -/
theorem successor_posterior (w : Pair) {r : Bool} (hw : carries w r) :
    (observation w univ).card = 4096 ∧ #{u ∈ observation w univ | relay u} = 8 := by
  rw [observation_count,relay_count w hw]
  simp [Triple,Key,Fintype.card_prod]


/-- Change only the first left-moving key in the five-column example.
Observe X,Y,Z after two rows, before T arrives. -/
def trial (k q : Key) (a b u v c d e : Bool) : Departures :=
  (twoRows (xor k 3,a) (xor k 1,b)
    ((xor k q,u),(xor k 2,v),(xor k 3,c),(xor k 2,d),(k,e))).2.2.2.2

theorem intervention (k q : Key) (hk : tau k = false) (a b u v c d e : Bool) :
    working (readKeys (trial k q a b u v c d e)) = true ↔ q = 6 := by
  have table : ∀ i j : Key, tau i = false →
      (working (readKeys (trial i j false false false false false false false)) = true ↔
        j = 6) := by decide
  exact table k q hk

end Distinctions.Observer.RallyTransfer
