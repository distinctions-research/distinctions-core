module

public import ReceiverPhase

@[expose] public section

/-!
# Four static receiver marks are minimal for the whole-band guarantee

The decoder can depend arbitrarily on the claimant. It gets a single
current receiver mark, without a date. Only the first two bands and
three claimants are needed for the lower bound.
-/
namespace Receiver
open Vacancy

def Public {D : Type} (n : Int) (paint : Int → D) (decode : Int → D → Int) :=
  ∀ j k i, band n j k → 0 < i → i < n → decode i (paint (state n k i)) = j%2

theorem works {n : Int} (hn : 4 ≤ n) (p : 4 ∣ n) :
    Public n (fun i => (⟨(i%4).toNat,by omega⟩ : Fin 4))
      (fun i w => ((w.val:Int)-mark i)%4/2) := by
  intro j k i a u v
  have h := readout hn p a u v
  simp only [label,seen,contrast,mark] at h
  simp only [mark]; omega

theorem obligation {D : Type} {n : Int} {p : Int → D} {d : Int → D → Int}
    (hn : 8 ≤ n) (ans : Public n p d) (i : Int) (u : 2 ≤ i) (v : i ≤ 4)
    (j : Int) (hj : j=0 ∨ j=1) :
    d i (p (i+2*j)) = j ∧ d i (p (i+2*j+1)) = j := by
  have get (r : Int) (hr : Part n r) :
      d i (p ((2*j + height n r i)%n)) = j%2 := by
    have t := ans j ((n-1)*(2*j)+r) i ⟨2*j,r,.inl rfl,hr,rfl⟩ (by omega) (by omega)
    rwa [at_coord (by omega) hr rfl,simple ⟨by omega,by omega⟩] at t
  have a := get 0 ⟨by omega,by omega⟩
  have b := get (n-i) ⟨by omega,by omega⟩
  rw [show height n 0 i=i by unfold height;split <;> try omega,
    Int.emod_eq_of_lt (by omega) (by omega),Int.add_comm] at a
  rw [show height n (n-i) i=i+1 by unfold height;split <;> try omega,
    Int.emod_eq_of_lt (by omega) (by omega),show 2*j+(i+1)=i+2*j+1 by omega] at b
  rw [show j%2=j by omega] at a b
  exact ⟨a,b⟩

theorem no_three {n : Int} (hn : 8 ≤ n) (p : Int → Fin 3) (d : Int → Fin 3 → Int) :
    ¬ Public n p d := by
  intro ok
  have sep {i a b : Int} (h : d i (p a) = 0) (g : d i (p b) = 1) : p a ≠ p b := by
    intro e; rw [e] at h; omega
  have h2 : d 2 (p 2)=0 ∧ d 2 (p 3)=0 := obligation hn ok 2 (by decide) (by decide) 0 (by decide)
  have j2 : d 2 (p 4)=1 ∧ d 2 (p 5)=1 := obligation hn ok 2 (by decide) (by decide) 1 (by decide)
  have h3 : d 3 (p 3)=0 ∧ d 3 (p 4)=0 := obligation hn ok 3 (by decide) (by decide) 0 (by decide)
  have j3 : d 3 (p 5)=1 ∧ d 3 (p 6)=1 := obligation hn ok 3 (by decide) (by decide) 1 (by decide)
  have h4 : d 4 (p 4)=0 ∧ d 4 (p 5)=0 := obligation hn ok 4 (by decide) (by decide) 0 (by decide)
  have j4 : d 4 (p 6)=1 ∧ d 4 (p 7)=1 := obligation hn ok 4 (by decide) (by decide) 1 (by decide)
  have bound : ∀ a b c e : Fin 3, a≠b → a≠c → a≠e → b≠c → b≠e → c≠e → False := by
    intro a b c e ab ac ae bc be ce
    omega
  exact bound _ _ _ _ (sep h2.2 j2.1) (sep h3.1 j3.1) (sep h3.1 j3.2)
    (sep h3.2 j3.1) (sep h3.2 j3.2) (sep h4.2 j4.1)

end Receiver
