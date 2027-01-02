module

public import Std

@[expose] public section

namespace ReturnHome.Balance
open Lean.Grind

/-! Positive normalized averages, with faithfulness explicit.
For finite experiments this is full support of each frequency table. -/
structure Avg (I K : Type) [CommRing K] [LE K] where
  E : (I → K) → K
  affine : ∀ (u v : I → K) (a b c : K),
    E (fun i => a*u i + b*v i + c) = a*E u + b*E v + c
  pos : ∀ f, (∀ i, 0 ≤ f i) → 0 ≤ E f
  faithful : ∀ f, (∀ i, 0 ≤ f i) → E f = 0 → ∀ i, f i=0

variable {I M P K : Type} [CommRing K] [LE K]
variable (d : Avg I K)

def variance (s : I → K) := d.E (fun i => (s i-d.E s)^2)

theorem moments (s : I → K) :
    variance d s = d.E (fun i => (s i)^2) - (d.E s)^2 := by
  have r : (fun i => (s i-d.E s)^2) =
      fun i => 1*(s i)^2 + (-2*d.E s)*s i+(d.E s)^2 := by funext i; grind
  unfold variance
  rw [r,d.affine]
  grind

theorem local_gap (s : I → K) (w : K) (normal : w*d.E s=1) :
    d.E (fun i => (w*s i)*s i) - d.E s = w*variance d s := by
  have r : (fun i => (w*s i)*s i) =
      fun i => w*(s i)^2 + 0*s i+0 := by funext i; grind
  rw [r,d.affine,moments]
  grind

theorem global_gap (mu : Avg M K) (s : M → I → K) (w : M → K)
    (normal : ∀ m, w m * d.E (s m)=1) :
    mu.E (fun m => d.E (fun i => (w m*s m i)*s m i)) -
      mu.E (fun m => d.E (s m)) = mu.E (fun m => w m*variance d (s m)) := by
  have r : (fun m => w m*variance d (s m)) =
      fun m => 1*d.E (fun i => (w m*s m i)*s m i) + (-1)*d.E (s m) + 0 := by
    funext m
    rw [← local_gap d (s m) (w m) (normal m)]
    grind
  rw [r,mu.affine]
  grind

variable [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
open OrderedRing

theorem flat (s : I → K) (h : variance d s=0) : ∀ i, s i=d.E s := by
  have z := d.faithful _ (fun i => sq_nonneg (a:=s i-d.E s)) h
  intro i
  have e : (s i-d.E s)^2 = 0 := z i
  by_cases lt : s i < d.E s
  · have p : 0 < d.E s-s i := by grind
    have u := mul_pos p p
    rw [show (d.E s-s i)*(d.E s-s i) = (s i-d.E s)^2 by grind, e] at u
    grind
  by_cases gt : d.E s < s i
  · have p : 0 < s i-d.E s := by grind
    have u := mul_pos p p
    rw [show (s i-d.E s)*(s i-d.E s) = (s i-d.E s)^2 by grind, e] at u
    grind
  grind

theorem use_matches_opportunity (mu : Avg M K) (port : M → I → P)
    (s : P → K) (w : M → K)
    (normal : ∀ m, w m * d.E (fun i => s (port m i))=1)
    (hw : ∀ m, 0 < w m)
    (access : ∀ f : P → K,
      mu.E (fun m => d.E (fun i => (w m*s (port m i))*f (port m i))) =
      mu.E (fun m => d.E (fun i => f (port m i)))) :
    ∀ m i j, s (port m i) = s (port m j) := by
  let v := fun m i => s (port m i)
  have gap := global_gap d mu v w normal
  have z : mu.E (fun m => w m*variance d (v m)) = 0 := by
    rw [← gap]
    unfold v
    rw [access s]
    grind
  have p : ∀ m, 0 ≤ variance d (v m) := fun m =>
    d.pos _ (fun i => sq_nonneg (a:=v m i - d.E (v m)))
  have h := mu.faithful _ (fun m => mul_nonneg
    (show 0 ≤ w m by have := hw m; grind) (p m)) z
  intro m i j
  have eq : variance d (v m)=0 := by
    have e := h m
    have := p m
    by_cases lt : 0 < variance d (v m)
    · have := mul_pos (hw m) lt
      grind
    grind
  exact (flat d _ eq i).trans (flat d _ eq j).symm

#print axioms moments
#print axioms local_gap
#print axioms global_gap
#print axioms flat
#print axioms use_matches_opportunity
end ReturnHome.Balance
