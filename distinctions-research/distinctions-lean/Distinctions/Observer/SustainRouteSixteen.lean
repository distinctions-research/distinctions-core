module

public import Distinctions.Observer.SustainRouteColumns

@[expose] public section

/-!
# A separating test for the sixteen-resident generator

Encode the coefficient of degree i by bit i. The check includes
translations on both schedules, so both signs of the lag are tested.
-/

namespace Distinctions.Observer.RoutePulse.Sixteen

open Columns

def packed : Nat := 0x1ea4975721e11a597a7a963db8f65bc82e25a80acdc28766a02b48e827b4de3b78d2bcbd34b10f09d5d24af

def g (i : Nat) := packed.testBit i

def even (v : Bits) := (v 17 ^^ v 22 ^^ v 23 ^^ v 33) = false

theorem columns : ∀ t : Fin 17, even (column g 20 (336+t.val)) := by
  unfold even
  decide

theorem two : ∀ t : Fin 17,
    (column g 20 341 (17+t.val) ^^ column g 20 335 (17+t.val)) =
      decide (17+t.val = 33) := by decide

def quotient (d : Nat) :=
  match d with
  | 17 => 0xf524c02b6f1d654561760156c719bdcdafcb97b3a5cde9d3f5b3bd98e36a806e86a2a6b8f6d40324af
  | 18 => 0x7a9243f8177a6cbb72c48447c2c89f929f7207f7b6f7f0277ca4fc89a1f11091a76e9b2f740fe124af
  | 19 => 0x3d49290766e2d86eaff8f9846edc3a4bdb022b75deebb51036f4970edd8867c7fd5d86d1d9b82524af
  | 20 => 0x1ea496bd688accd1d6b78b56c04337cc1d5969df5b5f72d357067d98406d5a3dad71666a22d7ad24af
  | 21 => 0xf524bd102ae0539cd14857678509e2693e3e09a79e5907c7c964790a1e6ea128b39ca075408bd24af
  | 22 => 0x7a925cb6cef6b25e3323203a6f59869dde8cd7510457598bddcb0cd7b2e0262663d26b7b9b69d24af
  | 23 => 0x3d492ed4d19f9d11cbcf0feceff36e4fba97cf60b41bcfa577c9db3fdcdfc3cf4e22e7e62cadd24af
  | 24 => 0x1ea49749857653dc0c294a3191bc6a59924ff19882331fe49334ac7b1318a528607794dd4325d24af
  | 25 => 0xf524bac39d55b305790d3351412b76e1e49630a4250c6927876ed4828accb09ea0cdaab9c35d24af
  | 26 => 0x7a925d42231339ed2d2423bdaad1804a0cf6b2a80aa6b7982900c5aadee2125a5bce6462215d24af
  | 27 => 0x3d492ea9eae7e18fa8091d8e70cf065e45ab9bdd2ef675689e983cc39c6e24057c61f9d5e55d24af
  | 28 => 0x1ea49756cba86f35c0fc6561b7300dd35d25753f1f95d4975976019db0d4c7e0759ec2ba6d5d24af
  | 29 => 0xf524babea62d073ee2bc881ad2569e97e399b4e972d99c7e9796a4b58113d477ce0b4657d5d24af
  | 30 => 0x7a925d5d6dcd1c105ede28b798a1cdfeda1197d05f4c42dbfd9c28cf68a3dbd041c59db5d5d24af
  | 31 => 0x3d492eae395069ee8655ffa67d4748dca6c5c1acd60e8d94ec4b8af997fea985de582a71d5d24af
  | 32 => 0x1ea497573f458d0e453f1b33fdc940fbd3ece8f11e2e6f97be05277f99b1f944e16345f9d5d24af
  | 33 => 0xf524bab9759a8f976919f626733e255248b252ff4a4d124aa47cce646f9896e9f159ae9d5d24af
  | _ => 0

/-- Direct factor witnesses for all candidate periods. -/
theorem factors : ∀ t : Fin 17,
    let d := 17+t.val
    packed = (quotient d ^^^ (quotient d <<< d)) ∧ quotient d < (1 <<< (345-d)) := by decide

theorem reciprocal (i : Nat) (hi : i ≤ 344) : g (344-i) = g i := by
  have blocks : ∀ a : Fin 4, ∀ b : Fin 44,
      g (344-(44*a.val+b.val)) = g (44*a.val+b.val) := by decide
  have half (t : Fin 173) : g (344-t.val) = g t.val := by
    have e := blocks ⟨t.val / 44,by omega⟩ ⟨t.val%44,by omega⟩
    dsimp only at e
    rwa [show 44*(t.val/44)+t.val%44 = t.val by omega] at e
  by_cases h : i < 173
  · exact half ⟨i,h⟩
  have eq := half ⟨344-i,by omega⟩
  dsimp only at eq
  rw [show 344-(344-i) = i by omega] at eq
  exact eq.symm

theorem even_sum (ks : List Nat) (v : Nat → Bits) (h : ∀ k ∈ ks, even (v k)) :
    even (fun d => Columns.sum ks (fun k => v k d)) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have flat : ∀ x y z w a b c d : Bool, (x ^^ y ^^ z ^^ w) = false →
        (a ^^ b ^^ c ^^ d) = false →
        (x ^^ a ^^ (y ^^ b) ^^ (z ^^ c) ^^ (w ^^ d)) = false := by decide
    exact flat _ _ _ _ _ _ _ _ (h k (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem obstruction (x z : List Nat) (pol : Bool)
    (hx : fits 344 353 x) (hz : fits 344 353 z) :
    even (decision g 344 20 x z pol) := by
  have h := even_sum x (fun a d => Columns.sum z (fun b => column g 20 (344+a-b) d)) (by
    intro a ha
    apply even_sum z (fun b => column g 20 (344+a-b))
    intro b hb
    have := hx a ha
    have := hz b hb
    have eq := columns ⟨344+a-b-336,by omega⟩
    dsimp only at eq
    rwa [show 336+(344+a-b-336) = 344+a-b by omega] at eq)
  unfold even at *
  simp only [expansion g 344 353 20 x z pol _ (by decide) hx hz]
  exact (show ∀ u x y z w : Bool, (x ^^ y ^^ z ^^ w) = false →
    (u ^^ x ^^ (u ^^ y) ^^ (u ^^ z) ^^ (u ^^ w)) = false by decide) _ _ _ _ _ h

theorem impossible (x z : List Nat) (pol : Bool) (hx : fits 344 353 x) (hz : fits 344 353 z)
    (target : ∀ d, 17 ≤ d → d ≤ 33 → decision g 344 20 x z pol d = decide (d=33)) : False := by
  have h := obstruction x z pol hx hz
  unfold even at h
  rw [target 17 (by decide) (by decide), target 22 (by decide) (by decide),
    target 23 (by decide) (by decide), target 33 (by decide) (by decide)] at h
  contradiction

theorem witness : fits 344 354 [0] ∧ fits 344 354 [3,9] ∧
    ∀ d, 17 ≤ d → d ≤ 33 → decision g 344 20 [0] [3,9] false d = decide (d=33) := by
  have fit : fits 344 354 [3,9] := by intro i h; simp at h; omega
  refine ⟨by intro i h; simp at h; omega,fit,?_⟩
  intro d lo hi
  have eq := two ⟨d-17,by omega⟩
  dsimp only at eq
  rw [show 17+(d-17) = d by omega] at eq
  rw [synthesize g 344 354 20 [3,9] false d (by decide) (by decide) fit]
  simpa only [Columns.sum,Bool.false_xor,Bool.xor_false] using eq

end Distinctions.Observer.RoutePulse.Sixteen
