module

public import MistakeRoots
public import EffectPower

@[expose] public section

/-!
# Fifteen neutral contacts determine the basis table

No exchange of the two reports is assumed. In particular the six
off-diagonal leaf tests are ordered.
-/
namespace Mistake
open EffectPower
def tests : List (V × V) :=
  [(x,y),(x,z),(y,x),(y,z),(z,x),(z,y),
   (c,cxy),(c,cxz),(c,cyz),(cx,cy),(cy,cz),(cz,cx),
   (x,top),(y,top),(z,top)]

theorem neutral : tests.length = 15 ∧ tests.Nodup ∧
    tests.all (fun (u,v) => decide (Root u ∧ Root v ∧ dot u v = 0)) = true := by
  decide +kernel

structure Rule (S : Type) where
  op : V → V → S → S
  revL : ∀ u v, Root u → Root v → Inverse (op u v) (op (neg u) v)
  revR : ∀ u v, Root u → Root v → Inverse (op u v) (op u (neg v))
  splitL : ∀ u v w, Root u → Root v → Root w → Root (plus u v) →
    op (plus u v) w = op u w ⋄ op v w
  splitR : ∀ u v w, Root u → Root v → Root w → Root (plus v w) →
    op u (plus v w) = op u v ⋄ op u w
  quiet : ∀ u v, (u,v) ∈ tests → op u v = id

namespace Rule
variable {S : Type} (d : Rule S)
def unit := d.op c (neg x)
def minus := d.op c x
theorem invertible : Inverse d.unit d.minus :=
  (d.revR c x (by decide) (by decide)).swap

theorem center {u v : V} (ru : Root u) (rv : Root v)
    (a : Root (plus c u)) (b : Root (plus (plus c u) v))
    (t : (c,plus (plus c u) v) ∈ tests) :
    d.op c c ⋄ d.op c u ⋄ d.op c v = id := by
  have h := d.quiet _ _ t
  rw [d.splitR c (plus c u) v (by decide) a rv b,
      d.splitR c c u (by decide) (by decide) ru a,assoc] at h
  exact h


theorem central : d.op c y = d.minus ∧ d.op c z = d.minus ∧
    d.op c c = d.unit ⋄ d.unit := by
  have a := d.center (u:=x) (v:=y) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b := d.center (u:=x) (v:=z) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e := d.center (u:=y) (v:=z) (by decide) (by decide) (by decide) (by decide) (by decide)
  have m := d.revR c c (by decide) (by decide)
  have t := d.invertible.swap.before (m.before (a.trans b.symm))
  have i := (d.revR c z (by decide) (by decide)).after (m.before (e.trans b.symm))
  have j := t.symm.trans i
  rw [i,← assoc] at a
  have k : d.op c c ⋄ d.minus = d.unit := by
    exact d.invertible.swap.after (a.trans d.invertible.forward.symm)
  have l : d.op c c = d.unit ⋄ d.unit := by
    apply d.invertible.swap.after
    rw [k,assoc,d.invertible.forward,right]
  exact ⟨i,j,l⟩


theorem column {u v : V} (ru : Root u) (rv : Root v)
    (a : Root (plus c u)) (b : Root (plus c v))
    (pair : (u,v) ∈ tests) (test : (plus c u,plus c v) ∈ tests)
    (rightUnit : d.op c v = d.minus) : d.op u c = d.minus := by
  have h := d.quiet _ _ test
  have rc : Root c := by decide
  rw [d.splitL _ _ _ rc ru b a,d.splitR _ _ _ rc rc rv b,
      d.splitR _ _ _ ru rc rv b,d.quiet _ _ pair,right,
      d.central.2.2,rightUnit,assoc _ _ d.minus,d.invertible.forward,right] at h
  exact d.invertible.unique h

theorem columns : d.op x c = d.minus ∧ d.op y c = d.minus ∧ d.op z c = d.minus :=
  ⟨d.column (u:=x) (v:=y) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) d.central.1,
   d.column (u:=y) (v:=z) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) d.central.2.1,
   d.column (u:=z) (v:=x) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl⟩

theorem row_expansion {u : V} (r : Root u) :
    d.op u top = d.op u c ⋄ (d.op u c ⋄ (d.op u x ⋄ (d.op u y ⋄ d.op u z))) := by
  unfold top cxyz cxy cx
  rw [d.splitR u c (plus (plus (plus c x) y) z) r (by decide) (by decide) (by decide),
    d.splitR u (plus (plus c x) y) z r (by decide) (by decide) (by decide),
    d.splitR u (plus c x) y r (by decide) (by decide) (by decide),
    d.splitR u c x r (by decide) (by decide) (by decide)]
  simp only [assoc]


theorem diagonals :
    d.op x x = d.unit ⋄ d.unit ∧ d.op y y = d.unit ⋄ d.unit ∧
    d.op z z = d.unit ⋄ d.unit := by
  have a := d.quiet x top (by decide)
  have b := d.quiet y top (by decide)
  have e := d.quiet z top (by decide)
  rw [d.row_expansion (u:=x) (by decide),d.columns.1,
    d.quiet x y (by decide),d.quiet x z (by decide),left,right,← assoc] at a
  rw [d.row_expansion (u:=y) (by decide),d.columns.2.1,
    d.quiet y x (by decide),d.quiet y z (by decide),left,right,← assoc] at b
  rw [d.row_expansion (u:=z) (by decide),d.columns.2.2,
    d.quiet z x (by decide),d.quiet z y (by decide),left,left,← assoc] at e
  have sq := d.invertible.swap.product d.invertible.swap
  exact ⟨sq.unique a,sq.unique b,sq.unique e⟩

theorem base_table {u v : V} (a : Base u) (b : Base v) :
    d.op u v = power d.unit d.minus (dot u v) := by
  rcases a with rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl
  · exact d.central.2.2
  · rfl
  · exact d.central.1
  · exact d.central.2.1
  · exact d.columns.1
  · exact d.diagonals.1
  · exact d.quiet x y (by decide)
  · exact d.quiet x z (by decide)
  · exact d.columns.2.1
  · exact d.quiet y x (by decide)
  · exact d.diagonals.2.1
  · exact d.quiet y z (by decide)
  · exact d.columns.2.2
  · exact d.quiet z x (by decide)
  · exact d.quiet z y (by decide)
  · exact d.diagonals.2.2

end Rule
end Mistake
