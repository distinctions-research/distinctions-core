module

public import RenewalAudit
public import ConeDelivery
public import ConeSymbol
public import Staggered
public import LocalWitness
public import BackAction

@[expose] public section

/-!
# From a two-field receiver test to a turnover certificate

The receiver test calibrates the couplings. Formation uses a different
preparation with the same couplings. A change in the work signs during
formation is neither required nor asserted by this theorem.
-/
namespace Joint
open Cone Cone.Delivery Window Vacancy Receiver Mistake Mistake.Readings

/-- All layers refer to the same orbit size and the very same matching
at each read. The quotient is read by a single native root contact. -/
structure Check (J h m j k l : Int) : Prop where
  selected : Cone.common J h ∧ J=0 ∧ h≠0
  silent : ∀ s : Bool, Cone.edge J h s (!s) = 0
  exactOrbit : ∀ x y, state (cells m) x = state (cells m) y ↔
    x % (cells m*(cells m-1)) = y % (cells m*(cells m-1))
  move : ∀ x, step (cells m) 1 (state (cells m) x) = state (cells m) (x+1)
  chart : Surface m k ∧ Surface m l
  two_endpoints : completed (cells m) k l
  changed : ∀ i, 0 < i → i < cells m →
    state (cells m) k i ≠ state (cells m) l i ∧
    (dot (turn (reports i (state (cells m) k i))) (neg x)%4)/2 = j%2 ∧
    (dot (turn (reports i (state (cells m) l i))) (neg x)%4)/2 = (j+1)%2 ∧
    label (cells m) k i ≠ label (cells m) l i
  minimal : ∀ p : Int → Fin 3, ∀ d : Int → Fin 3 → Int, ¬ Public (cells m) p d

theorem chain {J h m j k l : Int}
    (coincide : Cone.common J h) (create : Cone.creates J h)
    (size : 4 ≤ m) (lo : Window.sq m ≤ j) (hi : j < 2*Window.sq m)
    (p : Inside m j k) (q : Inside m (j+1) l) : Check J h m j k l := by
  obtain ⟨a,b,_⟩ := enough size
  obtain ⟨c,d,e⟩ := renewal size lo hi p q
  refine ⟨⟨coincide,(selection J h).mp ⟨coincide,create⟩⟩,
    fun s => (Staggered.dark J h s coincide create).1,
    fun u v => orbit _ u v (by omega),fun i => forward _ i (by omega),
    ⟨c,d⟩,visited (by omega) b (unwrap size p) (unwrap size q),?_,no_three a⟩
  intro i u v
  exact ⟨(e i u v).2,service (by omega) b (unwrap size p) u v,
    service (by omega) b (unwrap size q) u v,(e i u v).1⟩

theorem from_delivery {J h m j k l M a b : Int} {xs : List Port} {t w v : Nat}
    (calibration : Flight xs J h t w v M a b)
    (smallP : 2*a ≤ M) (smallQ : 2*b ≤ M)
    (success : bound M a b < overlap xs) (precision : w+v < 6*t)
    (create : Cone.creates J h)
    (size : 4 ≤ m) (lo : Window.sq m ≤ j) (hi : j < 2*Window.sq m)
    (p : Inside m j k) (q : Inside m (j+1) l) : Check J h m j k l :=
  chain (Cone.Delivery.select calibration smallP smallQ success precision create).1
    create size lo hi p q

/-- From the actual contacts, not two independent draws of the recipient.
The list is an arbitrary intervening path. The last implication prices
the sequence as a whole, conditional on its squared dispersion estimate. -/
theorem verified_epoch {J h m j k l : Int}
    (coincide : Cone.common J h) (create : Cone.creates J h)
    (size : 4 ≤ m) (lo : Window.sq m ≤ j) (hi : j < 2*Window.sq m)
    (p : Inside m j k) (q : Inside m (j+1) l) :
    Check J h m j k l ∧
    (∀ ls memory i, 0 < i → i < cells m →
      follow (cells m) k memory (ls ++ [l]) i = !memory i) ∧
    (∀ num den : Int, 0 < den →
      num * Packet.normSq (packetWidth m) ≤
       den * (4*Packet.total (Packet.energy (packetWidth m)) (4*packetWidth m)*
       Seed.sq (endTime m)) →
      num * Seed.sq (cube m) ≤ den * 160) := by
  obtain ⟨t,d,_⟩ := enough size
  exact ⟨chain coincide create size lo hi p q,
    fun ls mem i u v => witness (by omega) d (unwrap size p) (unwrap size q) ls mem i u v,
    fun _ _ hd e => Window.failure size hd e⟩

end Joint
