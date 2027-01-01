module

public import ArrowCurrent
public import RenewalLaw

@[expose] public section

/-!
# Corrected acceleration from the actual half-line adjacency

Use the unnormalized radial coordinates xⱼ in the depth-l sector. The
squared norm is the sum of pⱼ xⱼ², where pⱼ is the number of descendants
per starting site. Hopping to a child multiplies by 1, summing children
multiplies by their count. This avoids any irrational matrix entries.
The acceleration is twice commutation with the adjacency, with the sign
corresponding to physical Hamiltonian -A. The diagonal position is scaled
by 3·2^(N+l) on the relevant levels. Never delete the exterior hop.
-/

namespace ArrowSector
open Seed

abbrev Wave := Nat → Int

def degree (b : Int) (l : Nat) : Wave
  | 0 => if l = 0 then b+1 else b
  | _+1 => b

def mass (b : Int) (l : Nat) : Wave
  | 0 => 1
  | i+1 => mass b l i * degree b l i

def delta (N : Nat) (i : Nat) : Int := 2^(N-i)
def slope (N l : Nat) (i : Nat) : Int := 3*2^(N+l) - 2*delta N i
def position (N l : Nat) (x : Wave) : Wave := fun i => total (slope N l) i * x i

def adj (b : Int) (l : Nat) (x : Wave) : Wave
  | 0 => degree b l 0 * x 1
  | i+1 => x i + degree b l (i+1) * x (i+2)

/-- J = i D, with D = [position, A]. -/
def D (N : Nat) (b : Int) (l : Nat) (x : Wave) : Wave :=
  fun i => position N l (adj b l x) i - adj b l (position N l x) i

/-- K = i[-A, J] = A D - D A. -/
def K (N : Nat) (b : Int) (l : Nat) (x : Wave) : Wave :=
  fun i => adj b l (D N b l x) i - D N b l (adj b l x) i

theorem d_first (N : Nat) (b : Int) (l : Nat) (x : Wave) :
    D N b l x 0 = -(degree b l 0 * slope N l 0 * x 1) := by
  unfold D position
  rw [adj,adj]
  simp only [total]
  renewal_poly

theorem d_next (N : Nat) (b : Int) (l : Nat) (x : Wave) (i : Nat) :
    D N b l x (i+1) = slope N l i * x i - b * slope N l (i+1) * x (i+2) := by
  simp only [D,position,adj,degree,total]
  renewal_poly

theorem doubles (N i : Nat) (h : i < N) : delta N i = 2*delta N (i+1) := by
  unfold delta
  rw [show N-i=N-(i+1)+1 by omega, Int.pow_succ, Int.mul_comm]

theorem step (N l i : Nat) (h : i < N) :
    slope N l (i+1) = slope N l i + delta N i := by
  unfold slope
  have := doubles N i h
  omega

theorem k_first (N : Nat) (b : Int) (l : Nat) (x : Wave) (h : 0 < N) :
    K N b l x 0 = 2*degree b l 0*slope N l 0*x 0 - degree b l 0*b*delta N 0*x 2 := by
  unfold K
  rw [adj,d_first,d_next,adj,step N l 0 h]
  simp only [degree,Nat.reduceAdd,twice]
  renewal_poly

theorem k_second (N : Nat) (b : Int) (l : Nat) (x : Wave) (h : 1 < N) :
    K N b l x 1 = 2*(b*slope N l 1-degree b l 0*slope N l 0)*x 1 -
      b*b*delta N 1*x 3 := by
  unfold K
  rw [adj,d_first,d_next,d_next,adj,adj,step N l 1 h]
  simp only [degree,Nat.reduceAdd,twice]
  renewal_poly

theorem k_later (N : Nat) (b : Int) (l : Nat) (x : Wave) (j : Nat) (h : j+2 < N) :
    K N b l x (j+2) = 4*b*delta N (j+2)*x (j+2) -
      delta N j*x j - b*b*delta N (j+2)*x (j+4) := by
  unfold K
  rw [adj,d_next,d_next,d_next,adj,adj]
  simp only [degree]
  rw [step N l (j+2) h,step N l (j+1) (by omega),step N l j (by omega),
    doubles N j (by omega),doubles N (j+1) (by omega)]
  simp only [Nat.add_assoc,Nat.reduceAdd,show (4:Int)=1+(1+(1+1)) by rfl,show (2:Int)=1+1 by rfl]
  renewal_poly

end ArrowSector
