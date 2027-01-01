module

public import R67Use
public import R67Witness
public import R67Cone

@[expose] public section
namespace R67
abbrev Body := Bool × Nat
def deck (n k : Nat) : List (Body × Body) :=
  let cells := List.range n
  cells.map (fun i => ((false,i),(true,i))) ++
  cells.map (fun i => ((false,i),(true,(i+1)%n))) ++
  (List.range (n-1)).map (fun i => ((false,i+1),(true,matchAt n k (i+1))))

theorem deck_opposite (n k : Nat) : oppositeOn Prod.fst (deck n k) := by
  intro e he
  simp only [deck, List.mem_append, List.mem_map] at he
  rcases he with ((⟨_,_,rfl⟩ | ⟨_,_,rfl⟩) | ⟨_,_,rfl⟩) <;> simp

theorem reflection_test (xs ys : List Bool) :
    D4.run swap2 first2 xs = D4.run swap2 first2 ys ↔ D4.reduce xs = D4.reduce ys := by
  apply D4.same_history_iff
  · exact fun a => (corner_reflections a).1
  · exact fun a => (corner_reflections a).2.1
  · intro m
    rw [(corner_reflections _).2.2.1,(corner_reflections _).2.2.1,pair_back]
  · exact ⟨(true,true), by decide⟩

/-- Equal speed and the five-slot condition are explicit physical inputs. -/
theorem renewal_chain {n r s rad : Nat} (hn : 3 ≤ n) (hs : s < n) (hr : r < n-1)
    {a b o u v u' v' : Int}
    (hl : 2 * rad + 4 ≤ a.natAbs) (hn' : (2*rad+4)*(a.natAbs+2)<n)
    (hb : b = a ∨ b = a+1) (hu : u.natAbs ≤ rad+1) (hu' : u'.natAbs ≤ rad+1)
    (hv : v.natAbs ≤ rad+1) (hv' : v'.natAbs ≤ rad+1)
    {R : Type} [Zero R] [Add R] [Sub R] [Mul R] [Pow R Nat]
    (L : ConeLaws R) (J h : R)
    (same : (J+h)^(2:Nat)=(J-h)^(2:Nat))
    (create : pairedEdge J h false false ≠ 0)
    {K I : Type} [OfNat K 0] [OfNat K 1] [Mul K] [Add K] [ScalarRules K] [DecidableEq I]
    (ks : List I) (nd : ks.Nodup) (all : ∀ i, i ∈ ks) (i₀ : I)
    (U : Mat I K) (test : FiveSlot ks (mm ks U U)) (xs ys : List Bool) :
    (∀ k, (∀ i, 1 ≤ i → i < n → matchAt n k i = i) ↔ n*(n-1) ∣ k) ∧
    (chart n o b u v = chart n o b u' v' → u=u' ∧ v=v') ∧
    (atDoor n s r ↔ s = r ∧ 0 < s) ∧
    J*h = 0 ∧
    (∀ bit k w, edgeColumn J h (staggered Prod.fst bit) w (deck n k) = 0) ∧
    (∃ z, mm ks U U = diagonal z ∧ SixthRoot z) ∧
    (D4.run swap2 first2 xs = D4.run swap2 first2 ys ↔ D4.reduce xs = D4.reduce ys) ∧
    (∀ side p q x job flag,
      parity (push (evenOdd side p q x).1 job) = (x ^^ parity job) ∧
      parity (push (evenOdd side p q x).2 flag) = (x ^^ parity flag)) ∧
    (∀ t y, push t (push t y) = y) :=
  ⟨fun _ => first_exact_return hn, chart_patch hl hn' hb hu hu' hv hv',
    recurring_pulse hn hs hr, (single_cone_iff L J h).mp same,
    fun bit => common_dark_from_cone L J h same create Prod.fst (deck n) (deck_opposite n) bit,
    (projective_square_iff ks nd all i₀ U).mp test, reflection_test xs ys,
    acts_and_checks, pair_back⟩
end R67
