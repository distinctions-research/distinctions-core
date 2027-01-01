module

public import Distinctions.Observer.SustainRouteSixteen

@[expose] public section

/-!
# The leading coefficient certificate

Each mask below is repeated at the indicated period. On the first 344
dates their XOR vanishes everywhere except the last date. A word that
cancels on every route must therefore have zero final bit whenever its
length is at most 344. Repeating the argument clears the whole word.
-/

namespace Distinctions.Observer.RoutePulse.Sixteen
open Columns

def test (d : Nat) : Nat :=
  match d with
  | 17 => 0xd9ce6ce736739b39cd9ce6ce736739b39cd9ce6ce736739b39cd9ce6ce736739b39cd9ce6ce736739b39cd
  | 18 => 0x1c30870c21c30870c21c30870c21c30870c21c30870c21c30870c21c30870c21c30870c21c30870c21c308
  | 19 => 0x1532a2a65454ca8a9951532a2a65454ca8a9951532a2a65454ca8a9951532a2a65454ca8a9951532a2a654
  | 20 => 0x637b8637b8637b8637b8637b8637b8637b8637b8637b8637b8637b8637b8637b8637b8637b8637b8637b86
  | 21 => 0x670813384099c204ce102670813384099c204ce102670813384099c204ce102670813384099c204ce10267
  | 22 => 0x2ca8c0b2a302ca8c0b2a302ca8c0b2a302ca8c0b2a302ca8c0b2a302ca8c0b2a302ca8c0b2a302ca8c0b2a
  | 23 => 0x526c94a4d92949b2529364a526c94a4d92949b2529364a526c94a4d92949b2529364a526c94a4d92949b25
  | 24 => 0xd3006dd3006dd3006dd3006dd3006dd3006dd3006dd3006dd3006dd3006dd3006dd3006dd3006dd3006dd3
  | 25 => 0xf14be0f8a5f07c52f83e297c1f14be0f8a5f07c52f83e297c1f14be0f8a5f07c52f83e297c1f14be0f8a5f
  | 26 => 0x101e3c04078f0101e3c04078f0101e3c04078f0101e3c04078f0101e3c04078f0101e3c04078f0101e3c04
  | 27 => 0x22fa20045f44008be880117d10022fa20045f44008be880117d10022fa20045f44008be880117d10022fa2
  | 28 => 0x90005f090005f090005f090005f090005f090005f090005f090005f090005f090005f090005f090005f09
  | 29 => 0x36739b39b39cd9cd9ce6ce6ce736736739b39b39cd9cd9ce6ce6ce736736739b39b39cd9cd9ce6ce6ce736
  | 30 => 0x73b40009ced000273b40009ced000273b40009ced000273b40009ced000273b40009ced000273b40009ced
  | 31 => 0x64bbbba4c977774992eeee9325dddd264bbbba4c977774992eeee9325dddd264bbbba4c977774992eeee93
  | 32 => 0x1e083c001e083c001e083c001e083c001e083c001e083c001e083c001e083c001e083c001e083c001e083c
  | 33 => 0xca0001b0650000d83280006c194000360ca0001b0650000d83280006c194000360ca0001b0650000d8328
  | _ => 0

def combine : Nat → Nat
  | 0 => 0
  | n+1 => combine n ^^^ test (17+n)

theorem cycle (d : Nat) (lo : 17 ≤ d) (hi : d ≤ 33) (i : Nat) (lt : i < 344) :
    (test d).testBit i = (test d).testBit (i%d) := by
  have h : ∀ a : Fin 17, let j := 17+a.val; test j >>> j = test j % (1 <<< (344-j)) := by decide
  have eq := h ⟨d-17,by omega⟩
  dsimp only at eq
  rw [show 17+(d-17)=d by omega,Nat.shiftLeft_eq,Nat.one_mul] at eq
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases short : i < d
    · rw [Nat.mod_eq_of_lt short]
    have hit := congrArg (fun x : Nat => x.testBit (i-d)) eq
    dsimp only at hit
    rw [Nat.testBit_shiftRight,Nat.testBit_mod_two_pow,decide_eq_true (show i-d < 344-d by omega),
      Bool.true_and,show d+(i-d)=i by omega] at hit
    rw [hit,ih (i-d) (by omega) (by omega),Nat.mod_eq_sub_mod (show d ≤ i by omega)]

def dual (i : Nat) := parity 17 (fun k => (test (17+k)).testBit (i%(17+k)))

theorem isolates (i : Nat) (hi : i < 344) : dual i = decide (i=343) := by
  have hit : combine 17 = 1 <<< 343 := by decide
  have h (n : Nat) (le : n ≤ 17) : parity n (fun k => (test (17+k)).testBit (i%(17+k))) =
      (combine n).testBit i := by
    induction n with
    | zero => simp [combine,parity]
    | succ n ih =>
      rw [parity,combine,Nat.testBit_xor,ih (by omega),cycle (17+n) (by omega) (by omega) i hi]
  rw [dual,h 17 (by omega),hit,Nat.testBit_shiftLeft]
  by_cases eq : i = 343
  · subst i
    decide
  rw [decide_eq_false (show ¬ i ≥ 343 by omega),Bool.false_and,decide_eq_false eq]

/-- A finite binary schedule is a functional on test bits. Locality
means the schedule reads only slots below M. -/
structure Word (M : Nat) (A : Bits → Bool) : Prop where
  linear : ∀ x y : Bits, A (fun i => x i ^^ y i) = (A x ^^ A y)
  localize : ∀ x y : Bits, (∀ i, i < M → x i = y i) → A x = A y
  cancel : ∀ d, 17 ≤ d → d ≤ 33 → ∀ x : Bits, (∀ i, x (i+d) = x i) → A x = false

def atTime (t i : Nat) := decide (t=i)

variable {M : Nat} {A : Bits → Bool}

theorem Word.zero (w : Word M A) : A (fun _ => false) = false := by
  have h := w.linear (fun _ => false) (fun _ => false)
  simpa using h

theorem Word.leading (w : Word (M+1) A) (lt : M < 344) : A (atTime M) = false := by
  let check := fun i k => (test (17+k)).testBit ((343-M+i)%(17+k))
  have stop (n : Nat) (h : n ≤ 17) : A (fun i => parity n (check i)) = false := by
    induction n with
    | zero => exact w.zero
    | succ n ih =>
      simp only [parity,w.linear,ih (by omega),Bool.false_xor]
      apply w.cancel (17+n) (by omega) (by omega)
      intro i
      unfold check
      rw [← Nat.add_assoc,Nat.add_mod_right]
  rw [← stop 17 (Nat.le_refl _)]
  apply w.localize
  intro i hi
  change decide (M=i) = dual (343-M+i)
  rw [isolates _ (by omega)]
  simp only [decide_eq_decide]
  omega


/-- Removing a zero top coefficient shortens the available window. -/
theorem Word.drop (w : Word (M+1) A) (h : A (atTime M) = false) : Word M A := by
  refine ⟨w.linear,?_,w.cancel⟩
  intro x y agree
  by_cases eq : x M = y M
  · exact w.localize x y (by
      intro i hi
      by_cases z : i = M
      · subst i
        exact eq
      exact agree i (by omega))
  have k := w.localize x (fun i => y i ^^ atTime M i) (by
    intro i hi
    by_cases z : i = M
    · subst i
      simp only [atTime,decide_true]
      exact (show ∀ a b : Bool, a ≠ b → a = (b ^^ true) by decide) _ _ eq
    simp only [atTime,decide_eq_false (Ne.symm z),Bool.xor_false,agree i (by omega)])
  rwa [w.linear,h,Bool.xor_false] at k

theorem Word.vanish (w : Word M A) (le : M ≤ 344) (x : Bits) : A x = false := by
  induction M with
  | zero => exact (w.localize _ _ (by intro i h; omega)).trans w.zero
  | succ m ih => exact ih (w.drop (w.leading (by omega))) (by omega)

theorem Word.combine {B : Bits → Bool} (w : Word M A) (v : Word M B) :
    Word M (fun f => A f ^^ B f) := by
  constructor
  · intro x y
    rw [w.linear,v.linear]
    exact (show ∀ x y z u : Bool, (x ^^ y ^^ (z ^^ u)) = (x ^^ z ^^ (y ^^ u)) by decide)
      _ _ _ _
  · intro x y h
    rw [w.localize _ _ h,v.localize _ _ h]
  · intro d lo hi x h
    rw [w.cancel d lo hi x h,v.cancel d lo hi x h]
    rfl

/-- A monic cancelling translate at each date above 343 supplies a basis.
The elimination uses the periodic certificate only at the bottom. -/
theorem decompose (G : Nat → Bits → Bool)
    (safe : ∀ k, Word (344+k+1) (G k))
    (monic : ∀ k, G k (atTime (344+k)) = true) (w : Word M A) :
    ∃ ks, fits 344 M ks ∧ ∀ x, A x = Columns.sum ks (fun k => G k x) := by
  induction M generalizing A with
  | zero => exact ⟨[],by simp [fits],fun x => w.vanish (by omega) x⟩
  | succ m ih =>
    by_cases z : A (atTime m) = false
    · obtain ⟨ks,fit,eq⟩ := ih (w.drop z)
      exact ⟨ks,fun i hi => Nat.lt.step (fit i hi),eq⟩
    have big : 344 ≤ m := by
      apply Nat.le_of_not_gt
      intro h
      exact z (w.leading (by omega))
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le big
    have cut := (w.combine (safe k)).drop (by
      rw [monic k]
      exact (show ∀ a : Bool, a ≠ false → (a ^^ true) = false by decide) _ z)
    obtain ⟨ks,fit,eq⟩ := ih cut
    refine ⟨k::ks,?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · omega
      exact Nat.lt.step (fit i h)
    intro x
    rw [Columns.sum,← eq x]
    exact (show ∀ a b : Bool, a = (b ^^ (a ^^ b)) by decide) _ _

end Distinctions.Observer.RoutePulse.Sixteen
