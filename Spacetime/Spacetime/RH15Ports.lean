module

public import Std

@[expose] public section

/-!
Port algebra for ReturnHome XV. Arrays are amplitude functions. The
essential hypotheses are split embeddings preserving subtraction.
No norm, spectrum, choice of adjoints or time evolution is implicit.
-/
namespace ReturnHome.Ports
open Lean.Grind

variable {J E O K : Type} [CommRing K]

def diff {A : Type} (v w : A → K) : A → K := fun i => v i - w i

structure Split (J O K : Type) [CommRing K] where
  f : (J → K) → O → K
  g : (O → K) → J → K
  gf : ∀ v, g (f v) = v
  fs : ∀ v w, f (diff v w) = diff (f v) (f w)
  gs : ∀ v w, g (diff v w) = diff (g v) (g w)

variable (U : Split J O K) (V : Split E O K)

def proj (v : O → K) := U.f (U.g v)
def H (v : O → K) := diff (proj U v) (proj V v)
def H2 (v : O → K) := H U V (H U V v)
def D (x : J → K) := diff (U.f x) (proj V (U.f x))
def L (x : J → K) := diff x (U.g (proj V (U.f x)))

theorem fixed (x : J → K) : proj U (U.f x) = U.f x := by
  rw [proj,U.gf]

theorem idem (v : O → K) : proj U (proj U v) = proj U v :=
  fixed U (U.g v)

theorem psub (v w : O → K) :
    proj U (diff v w) = diff (proj U v) (proj U w) := by
  rw [proj,U.gs,U.fs]
  rfl

theorem hsub (v w : O → K) :
    H U V (diff v w) = diff (H U V v) (H U V w) := by
  rw [H,psub,psub]
  funext i
  simp only [H,diff]
  grind

theorem expand (v : O → K) (i : O) :
    H2 U V v i = (proj U v i - proj U (proj V v) i) -
      (proj V (proj U v) i - proj V v i) := by
  unfold H2 H
  rw [psub,psub,idem,idem]
  rfl

theorem exchange (v : O → K) :
    H2 U V v = H2 V U v := by
  funext i
  rw [expand,expand]
  grind

theorem HD (x : J → K) : H U V (D U V x) = U.f (L U V x) := by
  unfold D L H
  rw [psub,psub,fixed,idem,U.fs]
  funext i
  simp only [diff,proj]
  grind

theorem HU (x : J → K) : H U V (U.f x) = D U V x := by
  rw [H,fixed]
  rfl

theorem square_U (x : J → K) : H2 U V (U.f x) = U.f (L U V x) := by
  rw [H2,HU,HD]

theorem square_V (x : E → K) : H2 U V (V.f x) = V.f (L V U x) := by
  rw [exchange,square_U]

theorem square_D (x : J → K) : H2 U V (D U V x) = D U V (L U V x) := by
  rw [H2,HD,HU]

theorem compress (x : J → K) : U.g (H2 U V (U.f x)) = L U V x := by
  rw [square_U,U.gf]

theorem compress_D (x : J → K) : U.g (D U V x) = L U V x := by
  rw [D,U.gs,U.gf]
  rfl

theorem vanishes (x : J → K) : V.g (D U V x) = fun _ => 0 := by
  rw [D,V.gs,proj,V.gf]
  funext i
  simp only [diff]
  grind

theorem gram_D (x : J → K) :
    U.g (diff (D U V x) (proj V (D U V x))) = L U V x := by
  rw [D, psub, idem]
  have hh : ∀ v w : O → K, diff v (diff w w) = v := by
    intro v w
    funext i
    simp only [diff]
    grind
  rw [hh]
  exact compress_D U V x

theorem commute_P (v : O → K) : H2 U V (proj U v) = proj U (H2 U V v) := by
  have pp : H2 U V (proj U v) = diff (proj U v) (proj U (proj V (proj U v))) := by
    rw [proj,square_U,L,U.fs]
    rfl
  rw [pp]
  unfold H2 H
  rw [psub, idem, psub, psub, psub, idem, idem]
  funext i
  simp only [diff]
  grind

theorem commute_Q (v : O → K) : H2 U V (proj V v) = proj V (H2 U V v) := by
  rw [exchange,commute_P,exchange V U v]

/-! Local incidence calculation. Corner i at junction j and end k of
carrier e denote ports in the common index type O. The hypotheses for
the polynomial identity are deliberately weaker than a complete graph
realization. Reading the backward maps as actual transposes also needs
a bijective enumeration of each fiber and real normalization weights. -/

structure Layout (J E O : Type) where
  j : O → J
  e : O → E
  js : J → Fin 3 → O
  es : E → Fin 2 → O
  endsJ : ∀ i k, j (js i k) = i
  endsE : ∀ i k, e (es i k) = i

variable (M : Layout J E O) (a b : K) (ha : 3*a*a=1) (hb : 2*b*b=1)

def sum3 (f : O → K) (j : J) : K :=
  f (M.js j 0) + f (M.js j 1) + f (M.js j 2)

def sum2 (f : O → K) (e : E) : K :=
  f (M.es e 0) + f (M.es e 1)

def junction : Split J O K where
  f x o := a*x (M.j o)
  g v j := a*sum3 M v j
  gf x := by
    funext j
    simp only [sum3,M.endsJ]
    grind
  fs x y := by funext o; simp only [diff]; grind
  gs v w := by funext i; simp only [sum3,diff]; grind

def carrier : Split E O K where
  f y o := b*y (M.e o)
  g v e := b*sum2 M v e
  gf y := by
    funext e
    simp only [sum2,M.endsE]
    grind
  fs x y := by funext o; simp only [diff]; grind
  gs v w := by funext i; simp only [sum2,diff]; grind

theorem mean3 (v : O → K) (o : O) :
    3*proj (junction M a ha) v o = sum3 M v (M.j o) := by
  simp only [proj,junction]
  grind

theorem mean2 (v : O → K) (o : O) :
    2*proj (carrier M b hb) v o = sum2 M v (M.e o) := by
  simp only [proj,carrier]
  grind

/-- One two-step incidence sum with the starting junction removed
for each of the three incident carriers. -/
def adjacencyJ (x : J → K) (j : J) :=
  sum3 M (fun o => sum2 M (fun t => x (M.j t)) (M.e o) - x (M.j o)) j

/-- The dual incidence sum removes the starting carrier at both junctions. -/
def adjacencyE (y : E → K) (e : E) :=
  sum2 M (fun o => sum3 M (fun t => y (M.e t)) (M.j o) - y (M.e o)) e

theorem laplacianJ (x : J → K) (j : J) :
    6 * L (junction M a ha) (carrier M b hb) x j =
      3*x j - adjacencyJ M x j := by
  simp only [L,diff,proj,junction,carrier,adjacencyJ,sum3,sum2,M.endsJ]
  grind

theorem laplacianE (y : E → K) (e : E) :
    6 * L (carrier M b hb) (junction M a ha) y e =
      4*y e - adjacencyE M y e := by
  simp only [L,diff,proj,junction,carrier,adjacencyE,sum2,sum3,M.endsE]
  grind

def bracket (v : O → K) := diff (proj U (proj V v)) (proj V (proj U v))

theorem bracket_square (v : O → K) :
    bracket U V (bracket U V v) = diff (H2 U V (H2 U V v)) (H2 U V v) := by
  unfold bracket H2 H
  simp only [psub,idem]
  funext i
  simp only [diff]
  grind

theorem bracket_U (x : J → K) :
    bracket U V (U.f x) = diff (D U V x) (U.f (L U V x)) := by
  rw [bracket,fixed,D,L,U.fs]
  funext i
  simp only [diff,proj]
  grind

theorem bracket_compress (x : J → K) :
    U.g (bracket U V (bracket U V (U.f x))) =
      diff (L U V (L U V x)) (L U V x) := by
  rw [bracket_square,U.gs,square_U,square_U,U.gf,U.gf]

theorem anticommute (v : O → K) (i : O) :
    H U V (bracket U V v) i + bracket U V (H U V v) i = 0 := by
  unfold H bracket
  simp only [psub,idem,diff]
  grind

def scale {A : Type} (c : K) (x : A → K) : A → K := fun i => c * x i

def LinearP (W : Split J O K) : Prop :=
  ∀ (c : K) (v : O → K), proj W (scale c v) = scale c (proj W v)

theorem linear_junction : LinearP (junction M a ha) := by
  intro c v
  funext i
  simp only [proj,junction,scale,sum3]
  grind

theorem linear_carrier : LinearP (carrier M b hb) := by
  intro c v
  funext i
  simp only [proj,carrier,scale,sum2]
  grind

def detune (r s : K) (v : O → K) :=
  diff (scale r (proj U v)) (scale s (proj V v))

theorem detuning (p : LinearP U) (q : LinearP V) (r s : K) (v : O → K) (i : O) :
    detune U V r s (detune U V r s v) i - (r-s)*detune U V r s v i =
    r*s*H2 U V v i := by
  unfold detune
  rw [expand]
  unfold LinearP at p q
  simp only [psub,p,q,idem]
  simp only [scale,diff]
  grind

#print axioms fixed
#print axioms idem
#print axioms psub
#print axioms hsub
#print axioms expand
#print axioms exchange
#print axioms HD
#print axioms HU
#print axioms square_U
#print axioms square_V
#print axioms square_D
#print axioms compress
#print axioms compress_D
#print axioms vanishes
#print axioms gram_D
#print axioms commute_P
#print axioms commute_Q
#print axioms mean3
#print axioms mean2
#print axioms laplacianJ
#print axioms laplacianE
#print axioms bracket_square
#print axioms bracket_U
#print axioms bracket_compress
#print axioms anticommute
#print axioms linear_junction
#print axioms linear_carrier
#print axioms detuning
end ReturnHome.Ports
