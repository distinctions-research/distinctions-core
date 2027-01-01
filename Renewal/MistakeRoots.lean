module

public import Std

@[expose] public section

/-!
# The residual changes of two ambiguous reports

The four slots are the two reports of each of two holders.
We work on the integer cover. All reductions stay on the list of
allowed steps, even at intermediate triangle substitutions.
-/
namespace Mistake

structure V where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def zero : V := ⟨0,0,0,0⟩
def plus (u v : V) : V := ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d⟩
def neg (u : V) : V := ⟨-u.a,-u.b,-u.c,-u.d⟩
def dot (u v : V) := u.a*v.a+u.b*v.b+u.c*v.c+u.d*v.d

theorem dot_comm (u v : V) : dot u v = dot v u := by
  simp only [dot, Int.mul_comm]
theorem dot_add (u v w : V) : dot (plus u v) w = dot u w + dot v w := by
  simp only [plus,dot,Int.add_mul]; omega
theorem dot_addR (u v w : V) : dot u (plus v w) = dot u v + dot u w := by
  simp only [plus,dot,Int.mul_add]; omega
theorem dot_neg (u v : V) : dot (neg u) v = -dot u v := by
  simp only [dot,neg,Int.neg_mul]; omega
theorem dot_negR (u v : V) : dot u (neg v) = -dot u v := by
  simp only [dot,neg,Int.mul_neg]; omega

-- A central root and its three mutually orthogonal neighbors in the basis.
def c : V := ⟨0,1,-1,0⟩
def x : V := ⟨1,-1,0,0⟩
def y : V := ⟨0,0,1,-1⟩
def z : V := ⟨0,0,1,1⟩
def cx := plus c x
def cy := plus c y
def cz := plus c z
def cxy := plus cx y
def cxz := plus cx z
def cyz := plus cy z
def cxyz := plus cxy z
def top := plus c cxyz

def half := [c,x,y,z,cx,cy,cz,cxy,cxz,cyz,cxyz,top]
def roots := half ++ half.map neg
abbrev Root (u : V) := u ∈ roots
abbrev Base (u : V) := u=c ∨ u=x ∨ u=y ∨ u=z

theorem size : roots.length = 24 ∧ roots.Nodup := by decide +kernel
theorem base_root {u : V} (r : Base u) : Root u := by
  rcases r with rfl|rfl|rfl|rfl <;> decide +kernel

theorem negate {u : V} (r : Root u) : Root (neg u) := by
  rcases List.mem_append.mp r with a|a
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨u,a,rfl⟩))
  · obtain ⟨t,h,rfl⟩ := List.mem_map.mp a
    have e : neg (neg t) = t := by simp [neg]
    rw [e]
    exact List.mem_append.mpr (.inl h)

/-- Each listed step changes exactly two coordinates by signed units,
and every choice of such a pair occurs. -/
def offsets : List Int := [-1,0,1]
def combinations : List V := offsets.flatMap fun a => offsets.flatMap fun b =>
  offsets.flatMap fun c => offsets.map fun d => ⟨a,b,c,d⟩
def two (u : V) := u.a.natAbs + u.b.natAbs + u.c.natAbs + u.d.natAbs == 2

theorem census : (combinations.filter two).length = 24 ∧
    (combinations.filter two).all (fun v => decide (Root v)) = true ∧
    roots.all (fun v => combinations.contains v && two v) = true := by
  decide +kernel

/-- Integral basis coordinates on the even-sum lattice, with the
divisibility supplied as a half sum rather than a field operation. -/
def assemble (i j k l : Int) : V := ⟨j,i-j,k+l-i,l-k⟩
def coords (u : V) (s : Int) : V := ⟨u.a+u.b,u.a,s-u.d,s⟩

theorem integral (v : V) (s : Int) (even : v.a+v.b+v.c+v.d=2*s) :
    let p := coords v s
    assemble p.a p.b p.c p.d = v := by
  rcases v with ⟨a,b,c,d⟩
  simp [coords,assemble] at *
  omega

theorem faithful (i j k l i' j' k' l' : Int)
    (h : assemble i j k l = assemble i' j' k' l') :
    i=i' ∧ j=j' ∧ k=k' ∧ l=l' := by
  simp only [assemble,V.mk.injEq] at h
  omega

theorem generate {P : V → Prop}
    (b : ∀ v, Base v → P v)
    (opp : ∀ v, Root v → P v → P (neg v))
    (sum : ∀ u v, Root u → Root v → Root (plus u v) → P u → P v → P (plus u v))
    (v : V) (r : Root v) : P v := by
  have a := b c (by simp [Base])
  have i := b x (by simp [Base])
  have j := b y (by simp [Base])
  have k := b z (by simp [Base])
  have ai : P cx := sum c x (by decide) (by decide) (by decide) a i
  have aj : P cy := sum c y (by decide) (by decide) (by decide) a j
  have ak : P cz := sum c z (by decide) (by decide) (by decide) a k
  have ij : P cxy := sum cx y (by decide) (by decide) (by decide) ai j
  have ik : P cxz := sum cx z (by decide) (by decide) (by decide) ai k
  have jk : P cyz := sum cy z (by decide) (by decide) (by decide) aj k
  have all : P cxyz := sum cxy z (by decide) (by decide) (by decide) ij k
  have last : P top := sum c cxyz (by decide) (by decide) (by decide) a all
  have h (w : V) (l : w ∈ half) : P w := by
    simp only [half,List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  rcases List.mem_append.mp r with l|l
  · exact h v l
  · obtain ⟨w,lw,rfl⟩ := List.mem_map.mp l
    exact opp w (List.mem_append.mpr (.inl lw)) (h w lw)

end Mistake
