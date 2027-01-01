module

public import Distinctions.Fifty.Flats
public import Distinctions.Fifty.Rank

@[expose] public section

/-!
# What rank misses about the cost of a test, §2 (Distinctions 50D)

Here a parity audit is the ordered elimination problem of equation (1).
A signed test column contains exactly the sites that pass it. Each step
must accept its own site and reject every later site with at least one
of its tests. Complementing a parity to give the expected answer the
value true has no cost. The reduction from general adaptive permutation
audits to elimination orders is outside this certificate.
-/

namespace Distinctions.Fifty
open List

def weight (x : ℕ) := ((range 8).filter (fun i => x.testBit i)).length

def Table (s : List ℕ) : Prop :=
  s.length = 37 ∧ s.Nodup ∧ ∀ x ∈ s, x < 256

theorem easy_table : Table easy := by
  unfold Table
  decide +kernel

theorem hard_table : Table hard := by
  unfold Table
  decide +kernel

theorem easy_support : ∀ x : ℕ, x ∈ easy ↔ x < 256 ∧ weight x ≤ 2 := by
  have h : (range 256).all (fun x => easy.contains x == decide (weight x ≤ 2)) = true := by
    decide +kernel
  intro x
  by_cases hx : x < 256
  · have he := beq_iff_eq.mp (all_eq_true.mp h x (mem_range.mpr hx))
    rw [← contains_iff_mem,he,decide_eq_true_eq, and_iff_right hx]
  · exact iff_of_false (fun he => hx (easy_table.2.2 x he)) (fun h' => hx h'.1)

theorem hard_min : IsLeast (bills hard) 65 := hard_min_of_check hard_no_singleton

/-- Two 37-site tables on eight bits have identical ranks at degrees
zero, one and two, but different minimum parity elimination costs. -/
theorem rank_vs_parity :
    Table easy ∧ Table hard ∧ Profile easy ∧ Profile hard ∧
      IsLeast (bills easy) 64 ∧ IsLeast (bills hard) 65 :=
  ⟨easy_table,hard_table,easy_profile,hard_profile,easy_min,hard_min⟩

end Distinctions.Fifty
