module

public import Film

@[expose] public section

/-!
# Recognizing a seed and orienting a film

CMXVI, finite form with explicit approximation errors. The equilibrium
law is uniform on a list of *complete* films. Use multiplicities for
rational probabilities and swap each film with its reversed copy.
At the start of a film each seed sign gives the density (d ± m)/d,
using the plus sign on agreement with the current sign. A fair mixture
forgets the seed. No Markov assumption within this list is needed.

With n films divide each absolute distance by 2dn for total variation.
In this normalization, the two seeds have distance m/d, the mixture
has orientation distance zero, and with a specified seed the orientation
distance is (m/d)(1-C)/2, with C the sign autocorrelation. The error
estimates apply when the density depends on more than the sign.
-/

namespace FilmSeed
open Seed
variable {A : Type}

structure Ensemble (A : Type) where
  films : List A
  rev : A → A
  first : A → Bool
  backward : ∀ f : A → Int, S films (fun x => f (rev x)) = S films f
  fair : ∀ b, S films (fun x => if first x = b then (1:Int) else -1) = 0

variable (w : Ensemble A)

def tilt (s : Bool) (d m : Int) (x : A) :=
  d + m * (if w.first x = s then 1 else -1)

def deviation (xs : List A) (f g : A → Int) :=
  S xs fun x => ((f x - g x).natAbs : Int)

def arrow (f : A → Int) :=
  deviation w.films f (fun x => f (w.rev x))

def persistence :=
  S w.films (fun x => if w.first x = w.first (w.rev x) then (1:Int) else -1)

def flips :=
  S w.films (fun x => if w.first x = w.first (w.rev x) then (0:Int) else 1)

theorem tilt_mass (s : Bool) (d m : Int) :
    S w.films (tilt w s d m) = (w.films.length : Int) * d := by
  unfold tilt
  rw [sum_add, sum_mul, w.fair, sum_const, Int.mul_zero, Int.add_zero]

theorem tilt_positive (s : Bool) {d m : Int} (hm : 0 ≤ m) (hd : m ≤ d) (x : A) :
    0 ≤ tilt w s d m x := by
  unfold tilt
  split <;> simp only [Int.mul_neg,Int.mul_one] <;> omega

theorem fair_mixture (d m : Int) (x : A) :
    tilt w true d m x + tilt w false d m x = 2*d := by
  cases h : w.first x <;> simp [tilt,h] <;> omega

theorem no_arrow (d m : Int) :
    arrow w (fun x => tilt w true d m x + tilt w false d m x) = 0 := by
  simp [arrow,deviation,fair_mixture,sum_const]

theorem seed_separation (d m : Int) (hm : 0 ≤ m) :
    deviation w.films (tilt w true d m) (tilt w false d m) =
      (w.films.length : Int) * (2*m) := by
  have h (x : A) : ((tilt w true d m x - tilt w false d m x).natAbs : Int) = 2*m := by
    cases a : w.first x <;> simp [tilt,a] <;> omega
  simp only [deviation,h,sum_const]

theorem same_sign_count :
    2 * flips w = (w.films.length : Int) - persistence w := by
  have h (x : A) :
      2 * (if w.first x = w.first (w.rev x) then (0:Int) else 1) =
      1 - (if w.first x = w.first (w.rev x) then (1:Int) else -1) := by
    split <;> decide
  unfold flips persistence
  rw [← sum_mul]
  simp only [h,sum_sub,sum_const,Int.mul_one]

theorem specified_seed (s : Bool) (d m : Int) (hm : 0 ≤ m) :
    arrow w (tilt w s d m) = m * ((w.films.length : Int) - persistence w) := by
  have h (x : A) : ((tilt w s d m x - tilt w s d m (w.rev x)).natAbs : Int) =
      m * (2 * (if w.first x = w.first (w.rev x) then (0:Int) else 1)) := by
    cases s <;> cases a : w.first x <;> cases b : w.first (w.rev x) <;>
      simp [tilt,a,b] <;> omega
  simp only [arrow,deviation,h,sum_mul]
  rw [← same_sign_count w]
  rfl

theorem abs_triangle (a b c : Int) :
    ((a-c).natAbs : Int) ≤ ((a-b).natAbs : Int) + ((b-c).natAbs : Int) := by
  omega

theorem distance_triangle (xs : List A) (f g h : A → Int) :
    deviation xs f h ≤ deviation xs f g + deviation xs g h := by
  unfold deviation
  rw [← sum_add]
  exact sum_le xs (fun x _ => abs_triangle (f x) (g x) (h x))

theorem distance_comm (xs : List A) (f g : A → Int) :
    deviation xs f g = deviation xs g f := by
  have h (x : A) : ((f x - g x).natAbs : Int) = ((g x - f x).natAbs : Int) := by omega
  simp only [deviation,h]

theorem two_density_errors (xs : List A) (f g u v : A → Int) :
    ((deviation xs f g - deviation xs u v).natAbs : Int) ≤
      deviation xs f u + deviation xs g v := by
  have a := distance_triangle xs f u g
  have b := distance_triangle xs u v g
  have c := distance_triangle xs u f v
  have d := distance_triangle xs f g v
  rw [distance_comm xs v g] at b
  rw [distance_comm xs u f] at c
  omega

theorem arrow_stability (f g : A → Int) :
    ((arrow w f - arrow w g).natAbs : Int) ≤ 2 * deviation w.films f g := by
  have h := two_density_errors w.films f (fun x => f (w.rev x)) g (fun x => g (w.rev x))
  have e := w.backward (fun x => ((f x - g x).natAbs : Int))
  unfold deviation at h
  rw [e] at h
  rw [twice]
  exact h

theorem approximate_seed (d m : Int) (hm : 0 ≤ m) (f g : A → Int) :
    ((deviation w.films f g - (w.films.length : Int) * (2*m)).natAbs : Int) ≤
      deviation w.films f (tilt w true d m) + deviation w.films g (tilt w false d m) := by
  rw [← seed_separation w d m hm]
  exact two_density_errors _ _ _ _ _

theorem approximate_film (s : Bool) (d m : Int) (hm : 0 ≤ m) (f : A → Int) :
    ((arrow w f - m * ((w.films.length : Int) - persistence w)).natAbs : Int) ≤
      2 * deviation w.films f (tilt w s d m) := by
  rw [← specified_seed w s d m hm]
  exact arrow_stability _ _ _

theorem approximate_mixture (d m : Int) (f g : A → Int) :
    arrow w (fun x => f x + g x) ≤
      2 * (deviation w.films f (tilt w true d m) + deviation w.films g (tilt w false d m)) := by
  have b := arrow_stability w (fun x => f x + g x)
    (fun x => tilt w true d m x + tilt w false d m x)
  rw [no_arrow] at b
  have e : deviation w.films (fun x => f x + g x)
      (fun x => tilt w true d m x + tilt w false d m x) ≤
      deviation w.films f (tilt w true d m) + deviation w.films g (tilt w false d m) := by
    unfold deviation
    rw [← sum_add]
    apply sum_le
    intro x _
    dsimp only
    omega
  omega

/-- A stationary sign that switches with probability 1/4 per tick.
List all eight equiprobable copies of a one-tick film. -/
def coinFilm : Ensemble (Bool × Bool) where
  films := [(true,true),(true,true),(true,true),(true,false),
            (false,true),(false,false),(false,false),(false,false)]
  rev := Prod.swap
  first := Prod.fst
  backward := by
    intro f
    simp only [S,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Prod.swap]
    omega
  fair := by intro s; cases s <;> decide

/-- One tick after observing the sign s, the odds that it remains
s are 3:1, giving density 3/2 or 1/2 relative to equilibrium.
Both experiments use exactly the same subsequent tick. The two seed
laws have TV distance 1/2. The film has orientation distance 1/8
when the reader knows s, and zero when the reader does not. -/
theorem coin_example (s : Bool) :
    let f := tilt coinFilm true 2 1
    let g := tilt coinFilm false 2 1
    S coinFilm.films f = 16 ∧ S coinFilm.films g = 16 ∧
      deviation coinFilm.films f g = 16 ∧
      arrow coinFilm (tilt coinFilm s 2 1) = 4 ∧
      arrow coinFilm (fun x => f x + g x) = 0 := by
  cases s <;> decide

end FilmSeed
