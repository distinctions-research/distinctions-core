module

public import Std

@[expose] public section

/-!
# A blocked eight-record file with exact invisible weight 54/1483

Words are in increasing binary order, with terminal 00001111 first.
The rows are the valid unlike-neighbor swaps with internal run cap two.
The graph is reconstructed here and independently in file_check.py. This certificate uses only integer arithmetic.
-/
namespace BlockedFile
set_option maxHeartbeats 6000000
set_option maxRecDepth 2048

def words : List Nat := [15,23,27,39,43,45,51,53,54,75,77,83,85,86,89,90,101,102,105,106,108,147,149,150,153,154,165,166,169,170,172,178,180,201,202,204,210,212,216,228,232,240]
def rows : List (List Nat) := [
  [1],
  [3,0,2],
  [4,1],
  [1,4],
  [9,2,6,3,5],
  [10,7,4],
  [11,4,7],
  [12,5,6,8],
  [13,7],
  [4,11,10],
  [5,12,9],
  [21,6,9,12],
  [22,7,16,10,14,11,13],
  [23,8,17,15,12],
  [24,18,12,15],
  [25,19,13,14],
  [26,12,18,17],
  [27,13,19,16],
  [28,14,16,19],
  [29,15,17,20,18],
  [30,19],
  [11,22],
  [12,26,24,21,23],
  [13,27,25,22],
  [14,28,22,25],
  [15,29,23,24],
  [16,22,28,27],
  [17,23,29,26],
  [18,33,24,26,29],
  [19,34,25,31,27,30,28],
  [20,35,32,29],
  [36,29,32],
  [37,30,31],
  [28,34],
  [29,36,35,33],
  [30,37,34],
  [31,34,37],
  [32,39,35,38,36],
  [40,37],
  [37,40],
  [38,41,39],
  [40]]

/-- In a balanced eight-letter word a forbidden internal run has length
three or four. Its two flanking bits are both the opposite letter. -/
def containsBits (w size pattern : Nat) : Bool :=
  (List.range (9-size)).any fun i => (w / 2^i)%2^size == pattern
def allowed (w : Nat) :=
  ((List.range 8).map (fun i => (w / 2^i)%2)).sum == 4 &&
  !containsBits w 5 0b10001 && !containsBits w 5 0b01110 &&
  !containsBits w 6 0b100001 && !containsBits w 6 0b011110

def switches (w : Nat) := (List.range 7).filterMap (fun j =>
  let i := 6-j
  let pair := w / 2^i % 4
  let y := if pair == 1 then w + 2^i else w - 2^i
  if (pair == 1 || pair == 2) && words.contains y then some (words.idxOf y)
  else none)

theorem matrix :
    (List.range 256).filter allowed = words ∧ words.length = 42 ∧
    words.map switches = rows ∧ words.head? = some 0b00001111 ∧
    words.getLast? = some 0b11110000 := by
  decide +kernel


def dark : List Int := [0,0,0,0,0,36,-72,0,108,36,0,0,-72,0,0,6,0,6,60,0,-108,108,0,-48,6,0,6,0,0,36,0,0,-18,-108,0,90,-18,0,-27,-27,0,54]
def scale : Int := 6409448544896
def coeff : List Int := [8665574432699392,0,-862071837806978940,0,5902157662711727268,0,-14200924654107424585,0,17174170368972340961,0,-12044858087168539895,0,5256596122103298993,0,-1476309382118170934,0,268989951221786734,0,-31298728644738355,0,2219263182889621,0,-86351488441211,0,1396212978343]
def blank : List Int := List.replicate 42 0
def applyRow (v : List Int) (r : List Nat) := (r.map (fun i => v[i]?.getD 0)).sum
def step (v : List Int) := rows.map (applyRow v)
def inject (a : Int) (v : List Int) : List Int :=
  match v with
  | [] => []
  | x::xs => (x+a)::xs

def horner : List Int → List Int
  | [] => blank
  | c::cs => inject c (step (horner cs))

theorem invisible :
    dark.length = 42 ∧ dark.head? = some 0 ∧ step dark = blank ∧
    dark.getLast? = some 54 ∧ (dark.map fun x => x*x).sum = 54*1483 := by
  decide +kernel

def complement : List Int :=
  (List.range 42).map fun i =>
    scale * ((if i=41 then 1483 else 0) - dark[i]?.getD 0)

theorem reachable : horner coeff = complement := by
  decide +kernel

end BlockedFile
