module

public import Distinctions.Observer.WitnessGasBridge

@[expose] public section

/-!
# Count the exceptional traffic before selecting preparations

The squares may overlap arbitrarily. A name for the traffic outside one
square, together with the wave on that square, must identify the sample.
If the overlap vanishes, only two free field entries remain on a cross.
-/
namespace Distinctions.Observer.WitnessGas.Echo.Line.Count

open Cross

variable {Ω : Type} [Fintype Ω]

open scoped Classical in
noncomputable def ways (P : Ω → Prop) : Nat := Fintype.card {ω // P ω}

theorem same_count (P : Ω → Prop) [ft : Fintype {ω // P ω}] :
    ways P = Fintype.card {ω // P ω} := by
  unfold ways
  congr 1
  exact Subsingleton.elim _ _

theorem mono {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) : ways P ≤ ways Q := by
  classical
  rw [same_count P, same_count Q]
  exact Fintype.card_le_of_injective (fun t : {ω // P ω} => (⟨t.val,h _ t.property⟩ : {ω // Q ω}))
    (fun _ _ e => Subtype.ext (congrArg (fun v : {ω // Q ω} => v.val) e))

theorem union (P Q : Ω → Prop) : ways (fun ω => P ω ∨ Q ω) ≤ ways P + ways Q := by
  classical
  let f : {ω // P ω ∨ Q ω} → {ω // P ω} ⊕ {ω // Q ω} :=
    fun v => if e : P v.val then .inl ⟨v.val,e⟩ else .inr ⟨v.val,v.property.resolve_left e⟩
  let g : {ω // P ω} ⊕ {ω // Q ω} → Ω := Sum.elim Subtype.val Subtype.val
  have inv (v) : g (f v) = v.val := by unfold f; split <;> rfl
  have inj : Function.Injective f := by
    intro i j e
    apply Subtype.ext
    rw [← inv i, ← inv j, e]
  rw [same_count _, same_count P, same_count Q]
  simpa only [Fintype.card_sum] using Fintype.card_le_of_injective f inj

theorem interval (P : Int → Ω → Prop) (a : Int) (m c : Nat) (h : ∀ i, ways (P i) ≤ c) :
    ways (fun ω => ∃ y, a ≤ y ∧ y < a+m ∧ P y ω) ≤ m*c := by
  classical
  induction m with
  | zero =>
    have u : (fun ω => ∃ y, a ≤ y ∧ y < a+↑(0:Nat) ∧ P y ω) = (fun _ => False) := by
      funext ω
      apply propext
      exact ⟨fun ⟨_,_,_,_⟩ => by omega, False.elim⟩
    rw [u]
    simp [ways]
  | succ m ih =>
    have h₁ := union (fun ω => ∃ y, a ≤ y ∧ y < a+m ∧ P y ω) (P (a+m))
    rw [Nat.succ_mul]
    refine le_trans (mono ?_) (le_trans h₁ (Nat.add_le_add ih (h _)))
    rintro ω ⟨y,l,r,e⟩
    by_cases q : y < a+m
    · exact .inl ⟨y,l,q,e⟩
    · rw [show a+↑m = y by omega]
      exact .inr e

variable {d : Ω → World} {n k : Nat}

/-- The sample outside the square is labeled within each fiber.
For uniform waves this number is the common fiber size. -/
def Names (d : Ω → World) (x : Int) (n k : Nat) : Prop :=
  ∃ word : Ω → Fin k, ∀ i j, word i = word j →
    (∀ p < n, ∀ q < n, observed (d i) x p q = observed (d j) x p q) → i = j

theorem blank {f g : Grid} (hn : 2 ≤ n)
    (hf : IsWave (n-1) (n-1) f) (hg : IsWave (n-1) (n-1) g)
    (u : ∀ i, i+1 < n → ∀ j, j+1 < n → f (i+1) j = z)
    (v : ∀ i, i+1 < n → ∀ j, j+1 < n → g (i+1) j = z)
    (a : f 0 0 = g 0 0) (b : f 1 (n-1) = g 1 (n-1)) :
    ∀ p < n, ∀ q < n, f p q = g p q := by
  have row : ∀ i ≤ n-1, f i 0 = g i 0 := by
    intro i hi
    cases i with
    | zero => exact a
    | succ i => rw [u i (by omega) _ (by omega), v i (by omega) _ (by omega)]
  have col : ∀ j ≤ n-1, f 1 j = g 1 j := by
    intro j hj
    by_cases eq : j = n-1
    · exact eq.symm ▸ b
    rw [u 0 (by omega) j (by omega), v 0 (by omega) j (by omega)]
  have h := unique hf hg (a := 1) (b := 0) (by omega) (by omega) row col
  exact fun p _ q _ => h p (by omega) q (by omega)

theorem overlap_bound {x : Int} (hn : 2 ≤ n) (marks : ∀ ω t y, WaveAt (d ω) t y)
    (names : Names d x n k) :
    ways (fun ω => ¬ Overlap (d ω) x n) ≤ 16*k := by
  classical
  obtain ⟨word,hw⟩ := names
  let E := {ω // ¬ Overlap (d ω) x n}
  let f (t : E) := ((observed (d t.val) x 0 0, observed (d t.val) x 1 (n-1)), word t.val)
  have ok (ω) : IsWave (n-1) (n-1) (observed (d ω) x) :=
    subtract (diamond (fun _ _ _ _ => marks ω _ _)) (diamond (fun _ _ _ _ => marks ω _ _))
  have empty (t : E) (i : Nat) (hi : i+1 < n) (j : Nat) (hj : j+1 < n) :
      observed (d t.val) x (i+1) j = z :=
    Classical.byContradiction fun e => t.property ⟨i,hi,j,hj,e⟩
  have inj : Function.Injective f := by
    intro i j e
    exact Subtype.ext (hw _ _ (congrArg Prod.snd e)
      (blank hn (ok _) (ok _) (empty i) (empty j)
        (congrArg (fun t => t.1.1) e) (congrArg (fun t => t.1.2) e)))
  have num : Fintype.card (K × K) = 16 := by decide
  have h := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod, num, Fintype.card_fin] at h
  rw [same_count _]
  exact h

/-- The bad event permits an arbitrary initial assignment for each
traffic sample. There is no distribution on those assignments. -/
def Exception (d : World) (a b x : Int) (n : Nat) : Prop :=
  ∃ v, Runs d v ∧ Tested d v a b n ∧ Linked d v x n ∧
       ¬ ∃ p, Started d v a b (answer d p)

theorem distributed {a b x : Int} {M mixed missed : Nat} (hn : 2 ≤ n)
    (len : b+1 = a+M) (lo : a ≤ x) (hi : x+1 ≤ b)
    (marks : ∀ ω t y, WaveAt (d ω) t y) (names : ∀ y, Names d y n k)
    (lift_bound : ∀ y, ways (fun ω => ¬ UniformSide n (observed (d ω) y)) ≤ mixed)
    (link_bound : ways (fun ω => ¬ Distinguishes (d ω) a x n) ≤ missed) :
    ways (fun ω => Exception (d ω) a b x n) ≤ M*(mixed + 16*k) + missed := by
  let bad (y : Int) (ω : Ω) :=
    ¬ UniformSide n (observed (d ω) y) ∨ ¬ Overlap (d ω) y n
  have h : ∀ y, ways (bad y) ≤ mixed + 16*k := fun y =>
    (union _ _).trans (Nat.add_le_add (lift_bound y) (overlap_bound hn marks (names y)))
  have total := interval bad a M _ h
  refine le_trans (mono ?_) ((union _ _).trans (Nat.add_le_add total link_bound))
  rintro ω ⟨v,run,tests,link,fail⟩
  apply or_iff_not_imp_left.mpr
  intro clean info
  have all : Regular (d ω) a b n := by
    refine ⟨marks ω, ?_, ?_⟩
    · intro y l r
      exact Classical.byContradiction fun e => clean ⟨y,l,by omega,.inl e⟩
    · intro y l r
      exact Classical.byContradiction fun e => clean ⟨y,l,by omega,.inr e⟩
  exact fail (one_choice hn all run tests lo hi link info)

end Distinctions.Observer.WitnessGas.Echo.Line.Count
