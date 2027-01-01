module

public import Distinctions.Observer.RenewalSpacing

@[expose] public section

/-!
# Simultaneous local gates on a line

A line has a mark and a resident port at every position. Only the
port on the five-gap boundary participates. All unused ports are
unchanged. The family of gates may vary by site.
-/

noncomputable section
namespace Distinctions.Observer.Renewal
open Classical

abbrev Line := Tape × Tape
abbrev Law := ℤ → Cell → Cell

def Reads (x : Line) (k : ℤ) (c : Cell) := x.2 k = c.1 ∧ Fits x.1 k c.2

def Inside (x : Line) (i : ℤ) (w : ℤ × Cell) :=
  Reads x w.1 w.2 ∧ w.1 ≤ i ∧ i < w.1+25

def put (f : Law) (x : Line) (i : ℤ) : Bool × Bool :=
  if h : ∃ w, Inside x i w then
    let w := h.choose
    let c := f w.1 w.2
    (glyph c.2 (i-w.1).toNat, if i = w.1 then c.1 else x.2 i)
  else (x.1 i,x.2 i)

def step (f : Law) (x : Line) : Line :=
  (fun i => (put f x i).1, fun i => (put f x i).2)

variable {x y : Line} {c d : Cell} {k i : ℤ} {u v : ℤ × Cell}

theorem Reads.active (h : Reads x k c) : Active x.1 k := ⟨_,h.2⟩

theorem Reads.unique (h : Reads x k c) (g : Reads x k d) : c = d :=
  Prod.ext (h.1.symm.trans g.1) (h.2.unique g.2)

theorem Inside.unique (h : Inside x i u) (g : Inside x i v) : u = v := by
  have hu : Covers x.1 i u.1 := ⟨h.1.active,h.2⟩
  have hv : Covers x.1 i v.1 := ⟨g.1.active,g.2⟩
  have he := hu.unique hv
  exact Prod.ext he (h.1.unique (he.symm ▸ g.1 : Reads x u.1 v.2))

theorem Inside.put_eq (h : Inside x i u) (f : Law) :
    put f x i = (glyph (f u.1 u.2).2 (i-u.1).toNat,
      if i = u.1 then (f u.1 u.2).1 else x.2 i) := by
  have hh : ∃ w, Inside x i w := ⟨u,h⟩
  rw [put,dif_pos hh]
  simp only [hh.choose_spec.unique h]

theorem zero_fixed (f : Law) (x : Line) (i : ℤ) (h : x.1 i = true)
    (hg : ∀ w, Inside x i w → w.1 = i) : (step f x).1 i = true := by
  change (put f x i).1 = true
  by_cases hu : ∃ w, Inside x i w
  · obtain ⟨w,hw⟩ := hu
    rw [hw.put_eq,hg w hw,sub_self]
    rfl
  · rw [put,dif_neg hu]; exact h

theorem Reads.after (h : Reads x k c) (f : Law) :
    Reads (step f x) k (f k c) := by
  constructor
  · have hu : Inside x k (k,c) := ⟨h,le_rfl,by simp⟩
    change (put f x k).2 = _
    rw [hu.put_eq]; simp
  intro j hj
  by_cases hl : j < 25
  · have hu : Inside x (k+j) (k,c) := ⟨h,by simp,by simp; omega⟩
    change (put f x (k+j)).1 = _
    rw [hu.put_eq]; simp
  have he : j = 25 := by omega
  rw [he,(endpoints _).2]
  apply zero_fixed _ _ _ ((h.2 _ (by decide)).trans (endpoints _).2)
  rintro ⟨l,d⟩ ⟨g,gu,gv⟩
  change Reads x l d at g
  simp only at gu gv ⊢
  have ha : k < l := by omega
  have := h.2.separated g.2 ha
  omega

theorem Active.after {t r : Tape} (h : Active t k) (f : Law) :
    Active (step f (t,r)).1 k := by
  obtain ⟨p,hp⟩ := h
  exact (Reads.after (x := (t,r)) (c := (r k,p)) ⟨rfl,hp⟩ f).active

theorem outside (f : Law) (h : ¬ ∃ w, Inside x i w) :
    (step f x).1 i = x.1 i ∧ (step f x).2 i = x.2 i := by
  simp only [step,put,dif_neg h,and_self]

end Distinctions.Observer.Renewal
