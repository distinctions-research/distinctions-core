module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The five-worker boundary energy

The six bond words and ten choices of two minus signs are indexed separately.
Bits run from left to right starting at the low bit. Each of the three pivots
has two letters. A disabled letter acts as the identity and costs zero.
-/

@[expose] public section
namespace Workers
abbrev Site := Fin 60
abbrev Letter := Fin 6

def words := [12,10,6,9,5,3]
def spins := [3,5,9,17,6,10,18,12,20,24]

def word (x : Site) := words[x.val / 10]?.getD 0
def spin (x : Site) := spins[x.val % 10]?.getD 0

def exchange (w i j : ℕ) : ℕ :=
  if w.testBit i == w.testBit j then w else w ^^^ (1 <<< i) ^^^ (1 <<< j)

/-- Even letters reverse. Odd ones take ABC to CAB at 10 and use BCA at 01. -/
def step (k : Letter) (x : Site) : Site :=
  let i := k.val / 2
  let w := word x
  let z := spin x
  let u := exchange w i (i+1)
  if u == w then x else
  let v := if k.val % 2 == 0 then exchange z i (i+2)
    else if w.testBit i then exchange (exchange z (i+1) (i+2)) i (i+1)
    else exchange (exchange z i (i+1)) (i+1) (i+2)
  ⟨(10 * words.idxOf u + spins.idxOf v) % 60, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 3000000 in
theorem step_step : ∀ k x, step k (step k x) = x := by decide +kernel

def changes (x : Site) := (word x).testBit 1 != (word x).testBit 2 &&
  (spin x).testBit 1 != (spin x).testBit 3

theorem yes_count : ((List.finRange 60).filter changes).length = 24 := by decide +kernel

def sign (x : Site) (i : ℕ) : ℤ := if (spin x).testBit i then -1 else 1

def bias (a b : ℤ) (x : Site) := a * sign x 0 + b * sign x 4

/-- Integer action of twenty times the specified Hamiltonian. -/
def action (a b : ℤ) (v : Site → ℤ) (x : Site) :=
  let d : Letter → ℤ := fun k => v x - v (step k x)
  bias a b x * v x + 10 * (d 0 + d 1 + d 2 + d 3 + d 4 + d 5)

def scale : ℤ := 1000000000000000000

noncomputable section
open Finset
abbrev State := Site → ℝ

/-- Real action of 20H with every inverse channel included. -/
def op (a b : ℤ) (u : State) (i : Site) :=
  (bias a b i : ℝ) * u i + 10 * ∑ k : Letter, (u i - u (step k i))

theorem action_cast (a b : ℤ) (v : Site → ℤ) (i : Site) :
    op a b (fun j => (v j : ℝ)) i = (action a b v i : ℝ) := by
  unfold op action
  simp only [Letter, Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty]
  push_cast
  ring

def size (v : State) : ℝ := ∑ i, v i ^ 2
def form (a b : ℤ) (v : State) : ℝ := ∑ i, v i * op a b v i

def term (v u : State) (k : Letter) (i : Site) :=
  u i * (u i - u (step k i)) - u i ^ 2 / v i * (v i - v (step k i))

theorem edge (v u : State) (hv : ∀ i, 0 < v i) (k : Letter) (i : Site) :
    0 ≤ term v u k i + term v u k (step k i) := by
  have h := hv i
  have t := hv (step k i)
  unfold term
  rw [step_step]
  field_simp
  nlinarith only [sq_nonneg (u i * v (step k i) - u (step k i) * v i)]

theorem letter (v u : State) (hv : ∀ i, 0 < v i) (k : Letter) :
    0 ≤ ∑ i, term v u k i := by
  have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ => edge v u hv k i)
  have e : ∑ i, term v u k i = ∑ i, term v u k (step k i) := by
    exact Fintype.sum_equiv (Function.Involutive.toPerm _ (step_step k)) _ _
      (fun i => by change _ = term v u k (step k (step k i)); rw [step_step])
  rw [sum_add_distrib, ← e] at h
  linarith

theorem comparison (a b : ℤ) (v u : State) (hv : ∀ i, 0 < v i) :
    ∑ i, u i ^ 2 / v i * op a b v i ≤ form a b u := by
  have eq : form a b u - (∑ i, u i ^ 2 / v i * op a b v i) =
      10 * ∑ k, ∑ i, term v u k i := by
    unfold form
    rw [← sum_sub_distrib, sum_comm (s := univ) (t := univ) (f := fun k i => term v u k i),
      mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold term op
    conv_rhs => rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
    have h := hv i
    field_simp
    ring
  apply sub_nonneg.mp
  rw [eq]
  exact mul_nonneg (by norm_num) (sum_nonneg fun k _ => letter v u hv k)

def spectrum (a b : ℤ) : Set ℝ :=
  {r | ∃ u w : State, 0 < size u + size w ∧
    r = (form a b u + form a b w) / (20 * (size u + size w))}

/-- The infimum over real and imaginary parts of arbitrary amplitudes. -/
def bottom (a b : ℤ) := sInf (spectrum a b)

theorem bracket (a b : ℤ) (v : State) (hv : ∀ i, 0 < v i) (l h : ℝ)
    (lower : ∀ i, l * 20 * v i ≤ op a b v i) (upper : ∀ i, op a b v i ≤ h * 20 * v i) :
    l ≤ bottom a b ∧ bottom a b ≤ h := by
  have lo (u : State) : l * 20 * size u ≤ form a b u := by
    refine le_trans ?_ (comparison a b v u hv)
    unfold size
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have t := hv i
    apply le_trans _ (mul_le_mul_of_nonneg_left (lower i)
      (show 0 ≤ u i ^ 2 / v i by positivity))
    exact le_of_eq (by field_simp)
  have up : form a b v ≤ h * 20 * size v := by
    unfold form size
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    exact (mul_le_mul_of_nonneg_left (upper i) (hv i).le).trans_eq (by ring)
  have hp : 0 < size v := sum_pos (fun i _ => pow_pos (hv i) _) univ_nonempty
  have trial : (form a b v + form a b v) / (20 * (size v + size v)) ∈ spectrum a b :=
    ⟨v,v,add_pos hp hp,rfl⟩
  have below : ∀ r ∈ spectrum a b, l ≤ r := by
    rintro _ ⟨u,w,t,rfl⟩
    rw [le_div_iff₀ (by positivity)]
    linarith [lo u, lo w]
  refine ⟨le_csInf ⟨_,trial⟩ below, (csInf_le ⟨l,below⟩ trial).trans ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem certificate (a b l h : ℤ) (v : Site → ℤ)
    (checked : ∀ i, 0 < v i ∧ l * 20 * v i ≤ scale * action a b v i ∧
       scale * action a b v i ≤ h * 20 * v i) :
    (l : ℝ) / 1000000000000000000 ≤ bottom a b ∧
    bottom a b ≤ (h : ℝ) / 1000000000000000000 := by
  refine bracket a b (fun i => (v i : ℝ)) (fun i => by exact_mod_cast (checked i).1) _ _ ?_ ?_
  · intro i
    rw [action_cast, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by norm_num), mul_comm _ (1000000000000000000 : ℝ)]
    have hyp := (checked i).2.1
    unfold scale at hyp
    exact_mod_cast hyp
  · intro i
    rw [action_cast, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by norm_num), mul_comm _ (1000000000000000000 : ℝ)]
    have hyp := (checked i).2.2
    unfold scale at hyp
    exact_mod_cast hyp

end

/-! Positive integer test vectors, independently reproducible by worker_check.py.
The checks use kernel reduction. The construction of the vectors is immaterial. -/

def v11 (x : Site) : ℤ :=
  [74287659910031456344744076, 81062170774354845815837294, 81062170774354845815837294,
   100000000000000000000000000, 50468539175983359476020869, 50468539175983359476020869,
   58439095724795467222011030, 55178055138904732324886300, 64939556673644797457173416,
   64939556673644797457173416, 77101614670160723026698337, 83103417485138538252149817,
   73408205275904446761714687, 88816149768087859551739068, 60042635119068673146666671,
   52255418209302126160532644, 61419164906022298171318264, 57580424141706167756044049,
   66922374256699977092369986, 57747264354530118315457233, 70091395508822724436368584,
   72108617377626447144080370, 70997659297656160051770776, 88025751597212145876116210,
   54873416658362126493652377, 54437639637342188156710826, 70997659297656160051770776,
   54873416658362126493652377, 72108617377626447144080370, 70091395508822724436368584,
   59245639557448739597922636, 84962245794808546984871310, 59898902023692798793186748,
   67971695917090190735870283, 73514774371639245428031540, 52599304446994385601244972,
   59898902023692798793186748, 73514774371639245428031540, 84962245794808546984871310,
   59245639557448739597922636, 57747264354530118315457233, 66922374256699977092369986,
   61419164906022298171318264, 88816149768087859551739068, 57580424141706167756044049,
   52255418209302126160532644, 73408205275904446761714687, 60042635119068673146666671,
   83103417485138538252149817, 77101614670160723026698337, 64939556673644797457173416,
   64939556673644797457173416, 58439095724795467222011030, 100000000000000000000000000,
   55178055138904732324886300, 50468539175983359476020869, 81062170774354845815837294,
   50468539175983359476020869, 81062170774354845815837294, 74287659910031456344744076][x.val]?.getD 0

set_option maxHeartbeats 5000000 in
theorem check11 : ∀ x : Site, 0 < v11 x ∧
    (11838502319121404 : ℤ) * 20 * v11 x ≤ scale * action 1 1 v11 x ∧
    scale * action 1 1 v11 x ≤ (11838502319121405 : ℤ) * 20 * v11 x := by decide +kernel

def v13 (x : Site) : ℤ :=
  [40714280955869777273775375, 40879360413119600194525938, 40879360413119600194525938,
   100000000000000000000000000, 23542952377697701612975411, 23542952377697701612975411,
   42189651346249518882092401, 24790270677396205228488219, 49372908353933142322321911,
   49372908353933142322321911, 39417411584038310354132061, 51032383939670478629331385,
   45042270110607931920870328, 80630150043492757586976423, 29904540714331030781986652,
   23728914444683181778776251, 39593599008198455056592725, 33070883111086384629128608,
   49899882835813099183720012, 38236544317932401125201248, 33465351829767647501636899,
   44583797355337617344637394, 47021628112253252269475200, 69544957885578057032802814,
   24503830211301811966280639, 26906526527696764698500278, 46259543473638915703320991,
   29886757285005046529176394, 52334575286013040291144504, 58982117757194873749669002,
   24833159611141843949550184, 52258574118693344389138832, 28342903496030707138437306,
   42100137926133768802911946, 43936730889050757752559460, 25324942984934736960333115,
   37885561037293430402002110, 53397877537911498105964268, 80469798313551631747439723,
   39050517491398976407780873, 22401580635157077743125368, 33009506651230869377007339,
   29588096113743229809882757, 64847415314939269778119591, 29131911723937199761939417,
   25817210132474241059516590, 51712777522863921757670220, 36205515768681851609411165,
   74586777836733014093254892, 70952316605920431203489433, 28291384735700300701647894,
   28291384735700300701647894, 20249073716658792567017485, 80425765399121651921695779,
   30013653929492822367991701, 22775865667330985140252386, 80292868528194138469171756,
   22775865667330985140252386, 80292868528194138469171756, 57059132637480277302100064][x.val]?.getD 0

set_option maxHeartbeats 5000000 in
theorem check13 : ∀ x : Site, 0 < v13 x ∧
    (-6301500434927576 : ℤ) * 20 * v13 x ≤ scale * action 1 3 v13 x ∧
    scale * action 1 3 v13 x ≤ (-6301500434927575 : ℤ) * 20 * v13 x := by decide +kernel

def v31 (x : Site) : ℤ :=
  [57059132637480277302100064, 80292868528194138469171756, 80292868528194138469171756,
   80425765399121651921695779, 22775865667330985140252386, 22775865667330985140252386,
   20249073716658792567017485, 30013653929492822367991701, 28291384735700300701647894,
   28291384735700300701647894, 70952316605920431203489433, 74586777836733014093254892,
   51712777522863921757670220, 64847415314939269778119591, 36205515768681851609411165,
   25817210132474241059516590, 29588096113743229809882757, 29131911723937199761939417,
   33009506651230869377007339, 22401580635157077743125368, 58982117757194873749669002,
   52334575286013040291144504, 46259543473638915703320991, 69544957885578057032802814,
   29886757285005046529176394, 26906526527696764698500278, 47021628112253252269475200,
   24503830211301811966280639, 44583797355337617344637394, 33465351829767647501636899,
   39050517491398976407780873, 80469798313551631747439723, 37885561037293430402002110,
   42100137926133768802911946, 53397877537911498105964268, 25324942984934736960333115,
   28342903496030707138437306, 43936730889050757752559460, 52258574118693344389138832,
   24833159611141843949550184, 38236544317932401125201248, 49899882835813099183720012,
   39593599008198455056592725, 80630150043492757586976423, 33070883111086384629128608,
   23728914444683181778776251, 45042270110607931920870328, 29904540714331030781986652,
   51032383939670478629331385, 39417411584038310354132061, 49372908353933142322321911,
   49372908353933142322321911, 42189651346249518882092401, 100000000000000000000000000,
   24790270677396205228488219, 23542952377697701612975411, 40879360413119600194525938,
   23542952377697701612975411, 40879360413119600194525938, 40714280955869777273775375][x.val]?.getD 0

set_option maxHeartbeats 5000000 in
theorem check31 : ∀ x : Site, 0 < v31 x ∧
    (-6301500434927576 : ℤ) * 20 * v31 x ≤ scale * action 3 1 v31 x ∧
    scale * action 3 1 v31 x ≤ (-6301500434927575 : ℤ) * 20 * v31 x := by decide +kernel

def v33 (x : Site) : ℤ :=
  [34710002303565722299450905, 43060079256768213579881766, 43060079256768213579881766,
   100000000000000000000000000, 12221303161245250145759500, 12221303161245250145759500,
   16090914328255469755503387, 16779809569225216195255352, 23171752778509260962868798,
   23171752778509260962868798, 39729657296970458311000920, 47904939245292217909681344,
   35320383756328994353908450, 71758517465441274850810123, 22108828321935392824440145,
   13053397255149225512156292, 20226877379988661471261425, 19151818465278473609242177,
   26931586816347778924333985, 16373875867067034776235446, 31112123902543811052149497,
   37956837814698782234186818, 37494466098948282028799087, 55781733508419395728796757,
   14245005338178723253396302, 14359892788018236639745619, 37494466098948282028799087,
   14245005338178723253396302, 37956837814698782234186818, 31112123902543811052149497,
   19073645401658959103402203, 57284231262439422413667404, 19667987481707717988679268,
   27456259457889751314066534, 34146612125813657009238152, 13896022494720172406824879,
   19667987481707717988679268, 34146612125813657009238152, 57284231262439422413667404,
   19073645401658959103402203, 16373875867067034776235446, 26931586816347778924333985,
   20226877379988661471261425, 71758517465441274850810123, 19151818465278473609242177,
   13053397255149225512156292, 35320383756328994353908450, 22108828321935392824440145,
   47904939245292217909681344, 39729657296970458311000920, 23171752778509260962868798,
   23171752778509260962868798, 16090914328255469755503387, 100000000000000000000000000,
   16779809569225216195255352, 12221303161245250145759500, 43060079256768213579881766,
   12221303161245250145759500, 43060079256768213579881766, 34710002303565722299450905][x.val]?.getD 0

set_option maxHeartbeats 5000000 in
theorem check33 : ∀ x : Site, 0 < v33 x ∧
    (-17585174654412749 : ℤ) * 20 * v33 x ≤ scale * action 3 3 v33 x ∧
    scale * action 3 3 v33 x ≤ (-17585174654412748 : ℤ) * 20 * v33 x := by decide +kernel

noncomputable section

def mixed := bottom 1 1 - bottom 1 3 + (bottom 3 3 - bottom 3 1)

theorem mixed_bounds :
    6856328534563805 / 1000000000000000000 ≤ mixed ∧
    mixed ≤ 6856328534563809 / 1000000000000000000 := by
  have w := certificate _ _ _ _ _ check11
  have x := certificate _ _ _ _ _ check13
  have y := certificate _ _ _ _ _ check31
  have z := certificate _ _ _ _ _ check33
  norm_num at w x y z
  unfold mixed
  constructor <;> linarith

def adjusted (c : ℝ) (f g : ℤ → ℝ) (a b : ℤ) := bottom a b + c + f a + g b

theorem uphill (c : ℝ) (f g : ℤ → ℝ) :
    let E := adjusted c f g
    E 1 3 + 3428164267281902 / 1000000000000000000 < E 1 1 ∨
    E 3 1 + 3428164267281902 / 1000000000000000000 < E 3 3 := by
  have bound := mixed_bounds.1
  unfold mixed at bound
  dsimp only [adjusted]
  by_contra! bad
  linarith

end
end Workers
