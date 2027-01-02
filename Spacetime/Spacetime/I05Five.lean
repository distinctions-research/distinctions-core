module

public import Std

@[expose] public section

/- Conditional ring certificates for the real recurrence in Decision.md.
   Each theorem certifies one exact disjunction-free obstruction or necessary
   polynomial. Nat factors are positive. Use characteristic zero and the
   absence of negative squares for the real interpretation. -/
set_option maxHeartbeats 1600000
namespace Five
variable {R : Type} [Lean.Grind.CommRing R]
def probe : List Bool → R → R → R → R → R
  | [], _, _, _, _ => 0
  | true :: t, a, b, x, y => y + probe t a b y (b*y-x)
  | false :: t, a, b, x, y => probe t a b y (a*y-x)

theorem tap1 (a b : R) :
    (1) * probe [true] a b 0 1 =
    1 * (1) := by
  simp only [probe]
  grind

theorem tap01 (a b : R) :
    (-1) * probe [false,true] a b 1 0 =
    1 * (1) := by
  simp only [probe]
  grind

theorem tap10 (a b : R) :
    (1) * probe [true,false] a b 0 1 =
    1 * (1) := by
  simp only [probe]
  grind

theorem tap11 (a b : R) :
    (-1) * probe [true,true] a b 1 0 =
    1 * (1) := by
  simp only [probe]
  grind

theorem tap001 (a b : R) :
    (1) * probe [false,false,true] a b 1 0 +
    (-1) * probe [false,false,true] (a+2) (b+2) 1 0 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap010 (a b : R) :
    (-1) * probe [false,true,false] a b 1 0 =
    1 * (1) := by
  simp only [probe]
  grind

theorem tap011 (a b : R) :
    (1) * probe [false,true,true] a b 1 0 +
    (-1) * probe [false,true,true] (a+2) (b+2) 1 0 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap100 (a b : R) :
    (1) * probe [true,false,false] a b 0 1 =
    1 * (1) := by
  simp only [probe]
  grind

theorem tap101 (a b : R) :
    (1) * probe [true,false,true] a b 1 0 +
    (-1) * probe [true,false,true] (a+2) (b+2) 1 0 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap110 (a b : R) :
    (-1) * probe [true,true,false] a b 1 0 =
    1 * (1) := by
  simp only [probe]
  grind

theorem tap111 (a b : R) :
    (1) * probe [true,true,true] a b 1 0 +
    (-1) * probe [true,true,true] (a+2) (b+2) 1 0 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap0001 (a b : R) :
    (-3) * probe [false,false,false,true] a b 1 0 +
    (1) * probe [false,false,false,true] a b 0 1 +
    (-3) * probe [false,false,false,true] (a+2) (b+2) 1 0 +
    (-1) * probe [false,false,false,true] (a+2) (b+2) 0 1 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap0010 (a b : R) :
    (1) * probe [false,false,true,false] a b 1 0 +
    (-1) * probe [false,false,true,false] (a+2) (b+2) 1 0 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap0011 (a b : R) :
    (a) * probe [false,false,true,true] a b 1 0 +
    (1) * probe [false,false,true,true] a b 0 1 +
    (-a - 2) * probe [false,false,true,true] (a+2) (b+2) 1 0 +
    (-1) * probe [false,false,true,true] (a+2) (b+2) 0 1 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap0100 (a b : R) :
    (-1) * probe [false,true,false,false] a b 1 0 =
    1 * (1) := by
  simp only [probe]
  grind

theorem tap0101 (a b : R) :
    (a) * probe [false,true,false,true] a b 1 0 +
    (1) * probe [false,true,false,true] a b 0 1 +
    (-a - 2) * probe [false,true,false,true] (a+2) (b+2) 1 0 +
    (-1) * probe [false,true,false,true] (a+2) (b+2) 0 1 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap0110 (a b : R) :
    (1) * probe [false,true,true,false] a b 1 0 +
    (-1) * probe [false,true,true,false] (a+2) (b+2) 1 0 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap0111 (a b : R) :
    (4*a + 1) * probe [false,true,true,true] a b 1 0 +
    (4) * probe [false,true,true,true] a b 0 1 +
    (-1) * probe [false,true,true,true] (a+2) (b+2) 1 0 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap1000 (a b : R) :
    (1) * probe [true,false,false,false] a b 0 1 =
    1 * (1) := by
  simp only [probe]
  grind

theorem tap1001 (a b : R) :
    (4*b + 1) * probe [true,false,false,true] a b 1 0 +
    (4) * probe [true,false,false,true] a b 0 1 +
    (-1) * probe [true,false,false,true] (a+2) (b+2) 1 0 =
    8 * (1) := by
  simp only [probe]
  grind

theorem tap1010 (a b : R) :
    (1) * probe [true,false,true,false] a b 1 0 +
    (-1) * probe [true,false,true,false] (a+2) (b+2) 1 0 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap1011 (a b : R) :
    (b) * probe [true,false,true,true] a b 1 0 +
    (1) * probe [true,false,true,true] a b 0 1 +
    (-b - 2) * probe [true,false,true,true] (a+2) (b+2) 1 0 +
    (-1) * probe [true,false,true,true] (a+2) (b+2) 0 1 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap1100 (a b : R) :
    (-1) * probe [true,true,false,false] a b 1 0 =
    1 * (1) := by
  simp only [probe]
  grind

theorem tap1101 (a b : R) :
    (b) * probe [true,true,false,true] a b 1 0 +
    (1) * probe [true,true,false,true] a b 0 1 +
    (-b - 2) * probe [true,true,false,true] (a+2) (b+2) 1 0 +
    (-1) * probe [true,true,false,true] (a+2) (b+2) 0 1 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap1110 (a b : R) :
    (1) * probe [true,true,true,false] a b 1 0 +
    (-1) * probe [true,true,true,false] (a+2) (b+2) 1 0 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap1111 (a b : R) :
    (-7) * probe [true,true,true,true] a b 1 0 +
    (2) * probe [true,true,true,true] a b 0 1 +
    (-5) * probe [true,true,true,true] (a+2) (b+2) 1 0 +
    (-2) * probe [true,true,true,true] (a+2) (b+2) 0 1 =
    10 * (1) := by
  simp only [probe]
  grind

theorem tap00001 (a b : R) :
    (-15*a - 14) * probe [false,false,false,false,true] a b 1 0 +
    (-12) * probe [false,false,false,false,true] a b 0 1 +
    (3*a - 4) * probe [false,false,false,false,true] (a+2) (b+2) 1 0 =
    4 * (1) := by
  simp only [probe]
  grind

theorem tap00010 (a b : R) :
    (-3) * probe [false,false,false,true,false] a b 1 0 +
    (1) * probe [false,false,false,true,false] a b 0 1 +
    (-3) * probe [false,false,false,true,false] (a+2) (b+2) 1 0 +
    (-1) * probe [false,false,false,true,false] (a+2) (b+2) 0 1 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap00011 (a b : R) :
    (-a*b - 2*a - 3*b - 8) * probe [false,false,false,true,true] a b 1 0 +
    (1) * probe [false,false,false,true,true] a b 0 1 +
    (a*b + 2*a - b) * probe [false,false,false,true,true] (a+2) (b+2) 1 0 +
    (1) * probe [false,false,false,true,true] (a+2) (b+2) 0 1 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap00100 (a b : R) :
    (1) * probe [false,false,true,false,false] a b 1 0 +
    (-1) * probe [false,false,true,false,false] (a+2) (b+2) 1 0 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap00101 (a b : R) :
    (4*a^2 + 5*a*b + 10*a + 4*b + 3) * probe [false,false,true,false,true] a b 1 0 +
    (4*a + 4*b + 8) * probe [false,false,true,false,true] a b 0 1 +
    (-a*b - 2*a - 3) * probe [false,false,true,false,true] (a+2) (b+2) 1 0 +
    (-2) * probe [false,false,true,false,true] (a+2) (b+2) 0 1 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap00110 (a b : R) :
    (a) * probe [false,false,true,true,false] a b 1 0 +
    (1) * probe [false,false,true,true,false] a b 0 1 +
    (-a - 2) * probe [false,false,true,true,false] (a+2) (b+2) 1 0 +
    (-1) * probe [false,false,true,true,false] (a+2) (b+2) 0 1 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap00111 (a b : R) :
    (4*a^2 + a - 4) * probe [false,false,true,true,true] a b 1 0 +
    (4*a + 1) * probe [false,false,true,true,true] a b 0 1 +
    (-a - 2) * probe [false,false,true,true,true] (a+2) (b+2) 1 0 +
    (-1) * probe [false,false,true,true,true] (a+2) (b+2) 0 1 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap01000 (a b : R) :
    (-1) * probe [false,true,false,false,false] a b 1 0 =
    1 * (1) := by
  simp only [probe]
  grind

theorem tap01001 (a b : R) :
    (-2*a^2 + 2*a*b - 6*a - 5) * probe [false,true,false,false,true] a b 1 0 +
    (-2*a + 2*b - 5) * probe [false,true,false,false,true] a b 0 1 +
    (-3) * probe [false,true,false,false,true] (a+2) (b+2) 1 0 +
    (-1) * probe [false,true,false,false,true] (a+2) (b+2) 0 1 =
    8 * (1) := by
  simp only [probe]
  grind

theorem tap01010 (a b : R) :
    (a) * probe [false,true,false,true,false] a b 1 0 +
    (1) * probe [false,true,false,true,false] a b 0 1 +
    (-a - 2) * probe [false,true,false,true,false] (a+2) (b+2) 1 0 +
    (-1) * probe [false,true,false,true,false] (a+2) (b+2) 0 1 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap01011 (a b : R) :
    (6*a^2 + 7*a*b + 16*a + 2*b + 2) * probe [false,true,false,true,true] a b 1 0 +
    (6*a + 6*b + 11) * probe [false,true,false,true,true] a b 0 1 +
    (-a*b - 4*a - 4) * probe [false,true,false,true,true] (a+2) (b+2) 1 0 +
    (-3) * probe [false,true,false,true,true] (a+2) (b+2) 0 1 =
    10 * (1) := by
  simp only [probe]
  grind

theorem tap01100 (a b : R) :
    (1) * probe [false,true,true,false,false] a b 1 0 +
    (-1) * probe [false,true,true,false,false] (a+2) (b+2) 1 0 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap01101 (a b : R) :
    (a*b - 4*a - 2*b - 8) * probe [false,true,true,false,true] a b 1 0 +
    (2*b - 1) * probe [false,true,true,false,true] a b 0 1 +
    (a*b + 2) * probe [false,true,true,false,true] (a+2) (b+2) 1 0 +
    (1) * probe [false,true,true,false,true] (a+2) (b+2) 0 1 =
    4 * (1) := by
  simp only [probe]
  grind

theorem tap01110 (a b : R) :
    (4*a + 1) * probe [false,true,true,true,false] a b 1 0 +
    (4) * probe [false,true,true,true,false] a b 0 1 +
    (-1) * probe [false,true,true,true,false] (a+2) (b+2) 1 0 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap01111 (a b : R) :
    (-32*a - 5*b - 27) * probe [false,true,true,true,true] a b 1 0 +
    (-32) * probe [false,true,true,true,true] a b 0 1 +
    (5*b - 3) * probe [false,true,true,true,true] (a+2) (b+2) 1 0 =
    30 * (1) := by
  simp only [probe]
  grind

theorem tap10000 (a b : R) :
    (1) * probe [true,false,false,false,false] a b 0 1 =
    1 * (1) := by
  simp only [probe]
  grind

theorem tap10001 (a b : R) :
    (3*a + 12*b + 14) * probe [true,false,false,false,true] a b 1 0 +
    (12) * probe [true,false,false,false,true] a b 0 1 +
    (4 - 3*a) * probe [true,false,false,false,true] (a+2) (b+2) 1 0 =
    8 * (1) := by
  simp only [probe]
  grind

theorem tap10010 (a b : R) :
    (4*b + 1) * probe [true,false,false,true,false] a b 1 0 +
    (4) * probe [true,false,false,true,false] a b 0 1 +
    (-1) * probe [true,false,false,true,false] (a+2) (b+2) 1 0 =
    8 * (1) := by
  simp only [probe]
  grind

theorem tap10011 (a b : R) :
    (-3*a - 2*b - 9) * probe [true,false,false,true,true] a b 1 0 +
    (a + 1) * probe [true,false,false,true,true] a b 0 1 +
    (-a - 2*b - 3) * probe [true,false,false,true,true] (a+2) (b+2) 1 0 +
    (-a - 1) * probe [true,false,false,true,true] (a+2) (b+2) 0 1 =
    4 * (1) := by
  simp only [probe]
  grind

theorem tap10100 (a b : R) :
    (1) * probe [true,false,true,false,false] a b 1 0 +
    (-1) * probe [true,false,true,false,false] (a+2) (b+2) 1 0 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap10101 (a b : R) :
    (b) * probe [true,false,true,false,true] a b 1 0 +
    (1) * probe [true,false,true,false,true] a b 0 1 +
    (-b - 2) * probe [true,false,true,false,true] (a+2) (b+2) 1 0 +
    (-1) * probe [true,false,true,false,true] (a+2) (b+2) 0 1 =
    2 * (a + b + 2) := by
  simp only [probe]
  grind

theorem tap10101_sq (a b : R) :
    (-2*a - 2*b - 6) * probe [true,false,true,false,true] a b 1 0 +
    (a + 1) * probe [true,false,true,false,true] a b 0 1 +
    (-2*a - 2*b - 2) * probe [true,false,true,false,true] (a+2) (b+2) 1 0 +
    (-a - 1) * probe [true,false,true,false,true] (a+2) (b+2) 0 1 =
    4 * ((b + 1)^2) := by
  simp only [probe]
  grind

theorem tap10110 (a b : R) :
    (b) * probe [true,false,true,true,false] a b 1 0 +
    (1) * probe [true,false,true,true,false] a b 0 1 +
    (-b - 2) * probe [true,false,true,true,false] (a+2) (b+2) 1 0 +
    (-1) * probe [true,false,true,true,false] (a+2) (b+2) 0 1 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap10111 (a b : R) :
    (12*a*b + 8*b^2 + 31*b + 2) * probe [true,false,true,true,true] a b 1 0 +
    (12*a + 8*b + 27) * probe [true,false,true,true,true] a b 0 1 +
    (4 - 3*b) * probe [true,false,true,true,true] (a+2) (b+2) 1 0 +
    (1) * probe [true,false,true,true,true] (a+2) (b+2) 0 1 =
    6 * (1) := by
  simp only [probe]
  grind

theorem tap11000 (a b : R) :
    (-1) * probe [true,true,false,false,false] a b 1 0 =
    1 * (1) := by
  simp only [probe]
  grind

theorem tap11001 (a b : R) :
    (6*a*b + 6*a + 8*b^2 + 20*b + 9) * probe [true,true,false,false,true] a b 1 0 +
    (4*a + 8*b + 14) * probe [true,true,false,false,true] a b 0 1 +
    (-2*a*b - 2*a + 2*b + 3) * probe [true,true,false,false,true] (a+2) (b+2) 1 0 =
    4 * (1) := by
  simp only [probe]
  grind

theorem tap11010 (a b : R) :
    (b) * probe [true,true,false,true,false] a b 1 0 +
    (1) * probe [true,true,false,true,false] a b 0 1 +
    (-b - 2) * probe [true,true,false,true,false] (a+2) (b+2) 1 0 +
    (-1) * probe [true,true,false,true,false] (a+2) (b+2) 0 1 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap11011 (a b : R) :
    (3*b + 1) * probe [true,true,false,true,true] a b 1 0 +
    (3) * probe [true,true,false,true,true] a b 0 1 +
    (b + 1) * probe [true,true,false,true,true] (a+2) (b+2) 1 0 +
    (1) * probe [true,true,false,true,true] (a+2) (b+2) 0 1 =
    2 * ((b + 2)^2 + 1) := by
  simp only [probe]
  grind

theorem tap11100 (a b : R) :
    (1) * probe [true,true,true,false,false] a b 1 0 +
    (-1) * probe [true,true,true,false,false] (a+2) (b+2) 1 0 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap11101 (a b : R) :
    (-2*a*b - 6*a + 2*b^2 - 7*b - 14) * probe [true,true,true,false,true] a b 1 0 +
    (2*b - 3) * probe [true,true,true,false,true] a b 0 1 +
    (2*a*b - 2*a + 3*b + 6) * probe [true,true,true,false,true] (a+2) (b+2) 1 0 +
    (3) * probe [true,true,true,false,true] (a+2) (b+2) 0 1 =
    2 * (1) := by
  simp only [probe]
  grind

theorem tap11110 (a b : R) :
    (-7) * probe [true,true,true,true,false] a b 1 0 +
    (2) * probe [true,true,true,true,false] a b 0 1 +
    (-5) * probe [true,true,true,true,false] (a+2) (b+2) 1 0 +
    (-2) * probe [true,true,true,true,false] (a+2) (b+2) 0 1 =
    10 * (1) := by
  simp only [probe]
  grind

theorem tap11111 (a b : R) :
    (37*b + 27) * probe [true,true,true,true,true] a b 1 0 +
    (32) * probe [true,true,true,true,true] a b 0 1 +
    (3 - 5*b) * probe [true,true,true,true,true] (a+2) (b+2) 1 0 =
    2 * (1) := by
  simp only [probe]
  grind

theorem working (x y : R) :
  probe [true,false,true,false,true] (-1:R) (-1:R) x y = 0 ∧
  probe [true,false,true,false,true] (1:R) (1:R) x y = 0 := by
  simp only [probe]
  grind

#print axioms tap1
#print axioms tap01
#print axioms tap10
#print axioms tap11
#print axioms tap001
#print axioms tap010
#print axioms tap011
#print axioms tap100
#print axioms tap101
#print axioms tap110
#print axioms tap111
#print axioms tap0001
#print axioms tap0010
#print axioms tap0011
#print axioms tap0100
#print axioms tap0101
#print axioms tap0110
#print axioms tap0111
#print axioms tap1000
#print axioms tap1001
#print axioms tap1010
#print axioms tap1011
#print axioms tap1100
#print axioms tap1101
#print axioms tap1110
#print axioms tap1111
#print axioms tap00001
#print axioms tap00010
#print axioms tap00011
#print axioms tap00100
#print axioms tap00101
#print axioms tap00110
#print axioms tap00111
#print axioms tap01000
#print axioms tap01001
#print axioms tap01010
#print axioms tap01011
#print axioms tap01100
#print axioms tap01101
#print axioms tap01110
#print axioms tap01111
#print axioms tap10000
#print axioms tap10001
#print axioms tap10010
#print axioms tap10011
#print axioms tap10100
#print axioms tap10101
#print axioms tap10101_sq
#print axioms tap10110
#print axioms tap10111
#print axioms tap11000
#print axioms tap11001
#print axioms tap11010
#print axioms tap11011
#print axioms tap11100
#print axioms tap11101
#print axioms tap11110
#print axioms tap11111
#print axioms working
end Five
