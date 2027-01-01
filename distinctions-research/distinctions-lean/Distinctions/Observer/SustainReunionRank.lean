module

public import Distinctions.Observer.SustainReunionOrder
public import Distinctions.Observer.SustainTripCount

@[expose] public section

/-!
# Counting the possible late tests

For any complete family of responses to every interior mask, the
nonresonant entries are jointly uniform. No rank or independence
hypothesis on those entries is needed.
-/

namespace Distinctions.Observer.Reunion.Decision

open WitnessTurn.Route

abbrev Mask (d : ℕ) := Fin (d-1) → Bool
abbrev Bits (d : ℕ) := Trip.Far d → Bool

variable {d : ℕ}

def pack (m : Mask d) (i : ℕ) : Bool :=
  if h : 0 < i ∧ i < d then m ⟨i-1,by omega⟩ else false

def inspect (e : Field) : Bits d := fun i => e (d-i.val.val) 0

def plus (x y : Mask d) : Mask d := fun i => x i ^^ y i

def overlay (a b : Field) : Field := fun j t => a j t ^^ b j t

theorem Response.add {x y : Mask d} {a b : Field}
    (p : Response a (pack x) d) (q : Response b (pack y) d) :
    Response (overlay a b) (pack (plus x y)) d := by
  have mix : ∀ i j k l m r s t u v : Bool,
      (i ^^ j) = (k ^^ l ^^ m) → (r ^^ s) = (t ^^ u ^^ v) →
      (i ^^ r ^^ (j ^^ s)) = (k ^^ t ^^ (l ^^ u) ^^ (m ^^ v)) := by
    intro i j k l m r s t u v h g
    rw [show (i ^^ r ^^ (j ^^ s)) = (i ^^ j ^^ (r ^^ s)) by
      exact (show ∀ a b c d : Bool, (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d)) by decide)
        _ _ _ _,h,g]
    exact (show ∀ a b c d e f : Bool, (a ^^ b ^^ c ^^ (d ^^ e ^^ f)) =
      (a ^^ d ^^ (b ^^ e) ^^ (c ^^ f)) by decide) _ _ _ _ _ _
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · exact fun j hj t ht => mix _ _ _ _ _ _ _ _ _ _ (p.law j hj t ht) (q.law j hj t ht)
  · intro t ht
    simp only [overlay,p.quiet t ht,q.quiet t ht,Bool.xor_self]
  · intro j hj
    simp only [overlay,p.far j hj,q.far j hj,Bool.xor_self]
  · intro j hj
    simp only [overlay,p.same j hj,q.same j hj,Bool.xor_self]
  · exact fun j hj t ht => mix _ _ _ _ _ _ _ _ _ _ (p.after j hj t ht) (q.after j hj t ht)
  · intro j pos le
    have h : pack (plus x y) (d-j) = (pack x (d-j) ^^ pack y (d-j)) := by
      simp only [pack,plus,dif_pos (show 0 < d-j ∧ d-j < d by omega)]
    rw [h,p.pulses j pos le,q.pulses j pos le]
    exact (show ∀ a b c d : Bool, (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d)) by decide)
      _ _ _ _

variable (E : Mask d → Field) (laws : ∀ m, Response (E m) (pack m) d)

include laws in
theorem onto : Function.Surjective (fun m => inspect (d := d) (E m)) := by
  intro y
  let r : ℕ → Bool := fun j => if h : d-j < d ∧ (d-j)%3 ≠ 0 then
    y ⟨⟨d-j,h.1⟩,h.2⟩ else false
  obtain ⟨f,e,h,ok⟩ := realize d r
  let m : Mask d := fun i => f (i.val+1)
  have p : Response e (pack m) d := by
    refine ⟨h.toPrefix,h.same,h.after,?_⟩
    intro j hj lt
    rw [← h.pulses j hj lt,pack,dif_pos (show 0 < d-j ∧ d-j < d by omega)]
    unfold m
    simp only [show d-j-1+1 = d-j by omega]
  refine ⟨m,?_⟩
  funext i
  obtain ⟨i,nz⟩ := i
  simp only [inspect]
  rw [determined (laws m) p _ (Nat.zero_le _) _ (by omega),ok _ (by omega) (by omega) (by omega)]
  simp only [r,show d-(d-i.val) = i.val by omega,dif_pos (And.intro i.isLt nz)]

include laws in
theorem linear (x y : Mask d) (i : Trip.Far d) :
    inspect (E (plus x y)) i = (inspect (E x) i ^^ inspect (E y) i) :=
  determined (laws _) ((laws x).add (laws y)) _ (Nat.zero_le _) _ (by
    obtain ⟨i,nz⟩ := i
    dsimp
    omega)

abbrev Fiber (E : Mask d → Field) (s : Bits d) := {x : Mask d // inspect (E x) = s}

include laws in
theorem equal_fibers (s t : Bits d) : Nonempty (Fiber E s ≃ Fiber E t) := by
  obtain ⟨m,eq⟩ := onto E laws (fun i => s i ^^ t i)
  dsimp only at eq
  have transform (x : Mask d) (i : Trip.Far d) :
      inspect (E (plus x m)) i = (inspect (E x) i ^^ (s i ^^ t i)) := by
    rw [linear E laws,eq]
  have f (x : Fiber E s) : inspect (E (plus x.val m)) = t := by
    funext i
    rw [transform,x.property]
    exact (show ∀ a b : Bool, (a ^^ (a ^^ b)) = b by decide) _ _
  have g (x : Fiber E t) : inspect (E (plus x.val m)) = s := by
    funext i
    rw [transform,x.property]
    exact (show ∀ a b : Bool, (b ^^ (a ^^ b)) = a by decide) _ _
  have twice (x : Mask d) : plus (plus x m) m = x :=
    funext fun _ => (show ∀ a b : Bool, (a ^^ b ^^ b) = a by decide) _ _
  exact ⟨{ toFun := fun x => ⟨plus x.val m,f x⟩
           invFun := fun x => ⟨plus x.val m,g x⟩
           left_inv := fun x => Subtype.ext (twice x.val)
           right_inv := fun x => Subtype.ext (twice x.val) }⟩

theorem independent_count (d : ℕ) : Fintype.card (Trip.Far d) = d-(d+2)/3 := by
  have h := Trip.slots d
  unfold Trip.Slot at h
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h
  omega

include laws in
theorem rank (s : Bits d) :
    Fintype.card (Mask d) = 2^(d-(d+2)/3) * Fintype.card (Fiber E s) := by
  let f : Mask d → Bits d := fun x => inspect (E x)
  let b := fun t => Classical.choice (equal_fibers E laws t s)
  let a : Mask d ≃ Bits d × Fiber E s :=
    { toFun := fun x => (f x,b (f x) ⟨x,rfl⟩)
      invFun := fun y => ((b y.1).symm y.2).val
      left_inv := fun x => congrArg Subtype.val ((b (f x)).symm_apply_apply ⟨x,rfl⟩)
      right_inv := by
        rintro ⟨t,y⟩
        obtain ⟨⟨x,hx⟩,rfl⟩ := (b t).surjective y
        subst t
        exact congrArg (fun v : Fiber E (f x) => (f v.val,b (f v.val) ⟨v.val,rfl⟩))
          ((b (f x)).symm_apply_apply ⟨x,rfl⟩) }
  rw [Fintype.card_congr a,Fintype.card_prod]
  unfold Bits
  rw [Fintype.card_fun,Fintype.card_bool,independent_count]

end Distinctions.Observer.Reunion.Decision
