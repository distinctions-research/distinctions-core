module

public import Std

@[expose] public section

/- Six triples, two rails per body. Positions in the stored patterns are
   in body order. w indexes an outgoing wire. src gives its incoming origin.
   This lemma assumes preservation of a reading along each actual bit move.
   The physical conditions for that equality are separate written arguments. -/
namespace MutualContext
set_option maxHeartbeats 4000000

def letters (r : Fin 6) (outgoing : Bool) : List Int :=
  match r.val, outgoing with
  | 0, false => [3,-1,-5]
  | 0, true  => [-2,4,6]
  | 1, false => [-2,1,2]
  | 1, true  => [5,-6,-1]
  | 2, false => [6,-1,-6]
  | 2, true  => [-4,1,3]
  | 3, false => [-4,4,5]
  | 3, true  => [2,-5,-1]
  | 4, false => [4,-6,5]
  | 4, true  => [0,2,-3]
  | _, false => [2,-3,-1]
  | _, true  => [0,5,2]

def swap0 (other w : Nat) := if w = 0 then other else if w = other then 0 else w
def src (r : Fin 6) (w : Nat) : Nat :=
  match r.val with
  | 1 | 3 => swap0 2 w
  | 4 | 5 => swap0 5 w
  | _ => w

def mate (w : Nat) := 2 * (w / 2) + (1 - w % 2)
def contextId (word : List Int) (neg : Bool) (mask : Fin 64) (w companion : Nat) : Nat :=
  let a := (word[w / 2]?).getD 0
  4 * ((if neg then -a else a) + 6).toNat + 2 * (w % 2) + ((mask.val / 2 ^ companion) % 2)

theorem every_context {α : Type} (f : Nat → α)
    (stable : ∀ (r : Fin 6) (neg : Bool) (mask : Fin 64) (w : Fin 6),
      f (contextId (letters r false) neg mask (src r w.val) (mate (src r w.val))) =
      f (contextId (letters r true) neg mask w.val (src r (mate w.val)))) :
    ∀ i : Fin 52, f i.val = f 0 := by
  have c0 : f 0 = f 0 := rfl
  have e16 : f 16 = f 0 := (stable 1 false 53 2)
  have c16 : f 16 = f 0 := e16.trans c0
  have e17 : f 17 = f 0 := (stable 1 false 55 2)
  have c17 : f 17 = f 0 := e17.trans c0
  have e32 : f 32 = f 0 := (stable 4 false 55 2).symm
  have c32 : f 32 = f 0 := e32.trans c0
  have e36 : f 36 = f 0 := (stable 2 false 31 4).symm
  have c36 : f 36 = f 0 := e36.trans c0
  have e40 : f 40 = f 0 := (stable 2 true 61 0).symm
  have c40 : f 40 = f 0 := e40.trans c0
  have e44 : f 44 = f 0 := (stable 0 true 31 4)
  have c44 : f 44 = f 0 := e44.trans c0
  have e1 : f 1 = f 16 := (stable 1 false 61 2).symm
  have c1 : f 1 = f 0 := e1.trans c16
  have e8 : f 8 = f 16 := (stable 3 true 53 0)
  have c8 : f 8 = f 0 := e8.trans c16
  have e9 : f 9 = f 16 := (stable 3 true 61 0)
  have c9 : f 9 = f 0 := e9.trans c16
  have e18 : f 18 = f 16 := (stable 5 true 45 5).symm
  have c18 : f 18 = f 0 := e18.trans c16
  have e19 : f 19 = f 16 := (stable 5 true 61 5).symm
  have c19 : f 19 = f 0 := e19.trans c16
  have e28 : f 28 = f 16 := (stable 5 true 30 4)
  have c28 : f 28 = f 0 := e28.trans c16
  have e29 : f 29 = f 16 := (stable 5 true 62 4)
  have c29 : f 29 = f 0 := e29.trans c16
  have e48 : f 48 = f 16 := (stable 4 true 55 2)
  have c48 : f 48 = f 0 := e48.trans c16
  have e37 : f 37 = f 17 := (stable 0 false 63 0)
  have c37 : f 37 = f 0 := e37.trans c17
  have e49 : f 49 = f 17 := (stable 4 true 63 2)
  have c49 : f 49 = f 0 := e49.trans c17
  have e12 : f 12 = f 32 := (stable 0 true 61 0)
  have c12 : f 12 = f 0 := e12.trans c32
  have e20 : f 20 = f 32 := (stable 5 false 30 4)
  have c20 : f 20 = f 0 := e20.trans c32
  have e21 : f 21 = f 32 := (stable 5 false 62 4)
  have c21 : f 21 = f 0 := e21.trans c32
  have e34 : f 34 = f 32 := (stable 5 false 45 5).symm
  have c34 : f 34 = f 0 := e34.trans c32
  have e35 : f 35 = f 32 := (stable 5 false 61 5).symm
  have c35 : f 35 = f 0 := e35.trans c32
  have e41 : f 41 = f 32 := (stable 3 false 61 0)
  have c41 : f 41 = f 0 := e41.trans c32
  have e4 : f 4 = f 36 := (stable 5 true 55 2).symm
  have c4 : f 4 = f 0 := e4.trans c36
  have e5 : f 5 = f 36 := (stable 4 true 62 4)
  have c5 : f 5 = f 0 := e5.trans c36
  have e14 : f 14 = f 40 := (stable 4 false 45 5).symm
  have c14 : f 14 = f 0 := e14.trans c40
  have e15 : f 15 = f 40 := (stable 4 false 61 5).symm
  have c15 : f 15 = f 0 := e15.trans c40
  have e33 : f 33 = f 40 := (stable 3 false 55 0).symm
  have c33 : f 33 = f 0 := e33.trans c40
  have e45 : f 45 = f 40 := (stable 3 true 61 2).symm
  have c45 : f 45 = f 0 := e45.trans c40
  have e13 : f 13 = f 44 := (stable 4 false 31 4).symm
  have c13 : f 13 = f 0 := e13.trans c44
  have e38 : f 38 = f 8 := (stable 4 true 45 5).symm
  have c38 : f 38 = f 0 := e38.trans c8
  have e39 : f 39 = f 8 := (stable 4 true 61 5).symm
  have c39 : f 39 = f 0 := e39.trans c8
  have e26 : f 26 = f 18 := (stable 5 true 30 1).symm
  have c26 : f 26 = f 0 := e26.trans c18
  have e27 : f 27 = f 18 := (stable 5 true 62 1).symm
  have c27 : f 27 = f 0 := e27.trans c18
  have e30 : f 30 = f 18 := (stable 1 true 47 5).symm
  have c30 : f 30 = f 0 := e30.trans c18
  have e42 : f 42 = f 18 := (stable 3 true 58 1)
  have c42 : f 42 = f 0 := e42.trans c18
  have e43 : f 43 = f 18 := (stable 3 true 59 1)
  have c43 : f 43 = f 0 := e43.trans c18
  have e46 : f 46 = f 18 := (stable 1 false 58 1).symm
  have c46 : f 46 = f 0 := e46.trans c18
  have e47 : f 47 = f 18 := (stable 1 false 62 1).symm
  have c47 : f 47 = f 0 := e47.trans c18
  have e50 : f 50 = f 18 := (stable 4 true 59 3)
  have c50 : f 50 = f 0 := e50.trans c18
  have e31 : f 31 = f 19 := (stable 1 true 63 5).symm
  have c31 : f 31 = f 0 := e31.trans c19
  have e51 : f 51 = f 19 := (stable 4 true 63 3)
  have c51 : f 51 = f 0 := e51.trans c19
  have e2 : f 2 = f 34 := (stable 4 false 59 3)
  have c2 : f 2 = f 0 := e2.trans c34
  have e6 : f 6 = f 34 := (stable 1 true 58 1).symm
  have c6 : f 6 = f 0 := e6.trans c34
  have e7 : f 7 = f 34 := (stable 1 true 62 1).symm
  have c7 : f 7 = f 0 := e7.trans c34
  have e10 : f 10 = f 34 := (stable 3 false 58 1)
  have c10 : f 10 = f 0 := e10.trans c34
  have e11 : f 11 = f 34 := (stable 3 false 59 1)
  have c11 : f 11 = f 0 := e11.trans c34
  have e22 : f 22 = f 34 := (stable 1 false 47 5).symm
  have c22 : f 22 = f 0 := e22.trans c34
  have e3 : f 3 = f 35 := (stable 4 false 63 3)
  have c3 : f 3 = f 0 := e3.trans c35
  have e23 : f 23 = f 35 := (stable 1 false 63 5).symm
  have c23 : f 23 = f 0 := e23.trans c35
  have e24 : f 24 = f 30 := (stable 5 true 45 0).symm
  have c24 : f 24 = f 0 := e24.trans c30
  have e25 : f 25 = f 30 := (stable 5 true 47 0).symm
  have c25 : f 25 = f 0 := e25.trans c30
  intro i
  match i with
  | ⟨0, _⟩ => exact c0
  | ⟨1, _⟩ => exact c1
  | ⟨2, _⟩ => exact c2
  | ⟨3, _⟩ => exact c3
  | ⟨4, _⟩ => exact c4
  | ⟨5, _⟩ => exact c5
  | ⟨6, _⟩ => exact c6
  | ⟨7, _⟩ => exact c7
  | ⟨8, _⟩ => exact c8
  | ⟨9, _⟩ => exact c9
  | ⟨10, _⟩ => exact c10
  | ⟨11, _⟩ => exact c11
  | ⟨12, _⟩ => exact c12
  | ⟨13, _⟩ => exact c13
  | ⟨14, _⟩ => exact c14
  | ⟨15, _⟩ => exact c15
  | ⟨16, _⟩ => exact c16
  | ⟨17, _⟩ => exact c17
  | ⟨18, _⟩ => exact c18
  | ⟨19, _⟩ => exact c19
  | ⟨20, _⟩ => exact c20
  | ⟨21, _⟩ => exact c21
  | ⟨22, _⟩ => exact c22
  | ⟨23, _⟩ => exact c23
  | ⟨24, _⟩ => exact c24
  | ⟨25, _⟩ => exact c25
  | ⟨26, _⟩ => exact c26
  | ⟨27, _⟩ => exact c27
  | ⟨28, _⟩ => exact c28
  | ⟨29, _⟩ => exact c29
  | ⟨30, _⟩ => exact c30
  | ⟨31, _⟩ => exact c31
  | ⟨32, _⟩ => exact c32
  | ⟨33, _⟩ => exact c33
  | ⟨34, _⟩ => exact c34
  | ⟨35, _⟩ => exact c35
  | ⟨36, _⟩ => exact c36
  | ⟨37, _⟩ => exact c37
  | ⟨38, _⟩ => exact c38
  | ⟨39, _⟩ => exact c39
  | ⟨40, _⟩ => exact c40
  | ⟨41, _⟩ => exact c41
  | ⟨42, _⟩ => exact c42
  | ⟨43, _⟩ => exact c43
  | ⟨44, _⟩ => exact c44
  | ⟨45, _⟩ => exact c45
  | ⟨46, _⟩ => exact c46
  | ⟨47, _⟩ => exact c47
  | ⟨48, _⟩ => exact c48
  | ⟨49, _⟩ => exact c49
  | ⟨50, _⟩ => exact c50
  | ⟨51, _⟩ => exact c51
  | ⟨n+52, h⟩ => omega

#print axioms every_context
end MutualContext
