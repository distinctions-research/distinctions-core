module

public import Distinctions.TwoDeletions.Residual
public import Distinctions.TwoDeletions.Geometry

@[expose] public section

/-!
# Exact convex hull certificates for two erasures

The dimensions one through three are unconditional. At larger ranks only
the upper bound on the restricted class of critical families is required.
-/

namespace Distinctions.TwoDeletions

theorem small_hull_exact {d : ℕ} (hd : 1 ≤ d) (hs : d ≤ 3) :
    IsGreatest (hullSizes d 2) ((d+1)*3) := by
  rw [hullSizes_eq]
  exact small_exact hd hs

theorem small_certificate_exact {d : ℕ} (hd : 1 ≤ d) (hs : d ≤ 3) :
    IsLeast (certificates d 2) ((d+1)*3) :=
  least_certificate (small_hull_exact hd hs)

theorem certificate_plane : IsLeast (certificates 2 2) 9 :=
  small_certificate_exact (by decide) (by decide)

theorem certificate_space : IsLeast (certificates 3 2) 12 :=
  small_certificate_exact (by decide) (by decide)

theorem hull_exact_restricted {d : ℕ} (hd : 1 ≤ d) (h : 4 ≤ d → ResidualUpper d) :
    IsGreatest (hullSizes d 2) (bound d) := by
  rw [hullSizes_eq]
  exact ⟨lower hd,fun _ => restricted_upper hd h⟩

theorem certificate_exact_restricted {d : ℕ} (hd : 1 ≤ d) (h : 4 ≤ d → ResidualUpper d) :
    IsLeast (certificates d 2) (bound d) :=
  least_certificate (hull_exact_restricted hd h)

end Distinctions.TwoDeletions
