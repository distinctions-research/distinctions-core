module

public import Distinctions.Observer.QuantumSchedule

@[expose] public section

/-!
# Removing hidden outcomes from the scheduling theorem

Represent a mixed input by a list of subnormalized vectors, retaining
multiplicity. Its weight is the sum of their squared norms. A reset
branches twice, a clean step once. The reader gets the public output
but never the branch number. We compare the mass of every complete
public transcript with the support recursion.
-/

noncomputable section
namespace Distinctions.Observer.QuantumHistory

open QuantumDate PerfectVisit QuantumSchedule
open scoped InnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def weight {E : Type*} [NormedAddCommGroup E] (l : List E) :=
  (l.map fun v => ‖v‖^2).sum

theorem positive {E : Type*} [NormedAddCommGroup E] (l : List E) :
    0 < weight l ↔ ∃ v ∈ l, v ≠ 0 := by
  induction l with
  | nil => simp [weight]
  | cons v l ih =>
    have hn : 0 ≤ weight l := List.sum_nonneg (by
      intro x hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      exact sq_nonneg _)
    rw [show weight (v::l) = ‖v‖^2 + weight l by simp [weight]]
    by_cases h : v = 0
    · simp [h,ih]
    have hpos : 0 < ‖v‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)
    exact iff_of_true (by linarith) ⟨v,List.mem_cons_self,h⟩

def space (l : List H) : Support H := Submodule.span ℂ {v | v ∈ l}

theorem occupied (l : List H) : 0 < weight l ↔ space l ≠ ⊥ := by
  rw [positive, ne_eq, space, eq_bot_iff, Submodule.span_le]
  simp [Set.subset_def, Submodule.mem_bot]

def labels : Exposure → List Bool
  | .clean => [false]
  | _ => [false,true]

def branch (d : Day H K) (b x : Bool) (e : Exposure) (y i : Bool) : H →ₗ[ℂ] H :=
  (d.read y).comp ({
    toFun := fun h => hit b (component e i) (d.write x h)
    map_add' := by
      intro u v
      funext p
      cases e <;> simp [component, hit, map_add] <;> split <;> simp
    map_smul' := by
      intro c u
      funext p
      cases e <;> simp [component, hit] } : H →ₗ[ℂ] (Word → K))

def post (d : Day H K) (b : Bool) (l : List H) (x : Bool) (e : Exposure) (y : Bool) :=
  l.flatMap fun v => (labels e).map fun i => branch d b x e y i v

theorem mem_post (d : Day H K) (b : Bool) (l : List H) (x : Bool) (e : Exposure)
    (y : Bool) (v : H) :
    v ∈ post d b l x e y ↔ ∃ h ∈ l, ∃ i, v = branch d b x e y i h := by
  simp only [post, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨h,hh,i,_,rfl⟩
    exact ⟨h,hh,i,rfl⟩
  · rintro ⟨h,hh,i,rfl⟩
    cases e
    · exact ⟨h,hh,false,by simp [labels],rfl⟩
    · exact ⟨h,hh,i,by cases i <;> simp [labels],rfl⟩
    · exact ⟨h,hh,i,by cases i <;> simp [labels],rfl⟩

theorem support_post (d : Day H K) (b : Bool) (l : List H) (x : Bool) (e : Exposure) (y : Bool) :
    space (post d b l x e y) = nextState d b (space l) x e y := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨h,hh,i,rfl⟩ := (mem_post d b l x e y v).mp hv
    exact Submodule.subset_span ⟨h,Submodule.subset_span hh,i,rfl⟩
  · apply Submodule.span_le.mpr
    rintro v ⟨h,hh,i,rfl⟩
    change branch d b x e y i h ∈ space (post d b l x e y)
    have hy : space l ≤ (space (post d b l x e y)).comap (branch d b x e y i) :=
      Submodule.span_le.mpr fun u hu =>
        Submodule.subset_span ((mem_post d b l x e y _).mpr ⟨u,hu,i,rfl⟩)
    exact hy hh

theorem positive_post (d : Day H K) (b : Bool) (l : List H) (x : Bool) (e : Exposure) (y : Bool) :
    0 < weight (post d b l x e y) ↔ Possible d b (space l) x e y := by
  rw [occupied,support_post,Possible]
/-- Diagonal entries of the unnormalized exposed density matrix. -/
def exposed (d : Day H K) (l : List H) (x : Bool) (p : Word) :=
  weight (l.map fun h => d.write x h p)

theorem exposed_pos (d : Day H K) (l : List H) (x : Bool) (p : Word) :
    0 < exposed d l x p ↔ Shows d (space l) x p := by
  rw [exposed, positive]
  constructor
  · rintro ⟨v,hv,hn⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact ⟨u,Submodule.subset_span hu,hn⟩
  · rintro ⟨v,hv,hn⟩
    by_contra! he
    apply hn
    clear hn
    induction hv using Submodule.span_induction with
    | mem u hu => exact he _ (List.mem_map.mpr ⟨u,hu,rfl⟩)
    | zero => simp
    | add u v _ _ ha hb => rw [map_add,Pi.add_apply,ha,hb,add_zero]
    | smul c u _ ha => rw [map_smul,Pi.smul_apply,ha,smul_zero]

/-- A transcript can stop after any public answer. The same choice of
exposure is made on every component of its conditional mixture. -/
inductive Run (b : Bool) : List (Day H K) → List H → ℕ → List H → Prop
  | stop (ds l) : Run b ds l 0 l
  | step (d : Day H K) (l : List H) (x : Bool) (e : Exposure) (y : Bool)
      {ds k out} : Run b ds (post d b l x e y) k out →
      Run b (d :: ds) l (cost x y + k) out

def Sound (b : Bool) : List (Day H K) → List H → Prop
  | [], _ => True
  | d :: ds, l => Valid d (space l) ∧ ∀ x e y, 0 < weight (post d b l x e y) →
      Sound b ds (post d b l x e y)

/-- Test the total weight of public transcripts. There is no hard
guarantee on any history with zero weight. -/
theorem from_mass {ds : List (Day H K)} {b : Bool} {l : List H} {m : ℕ}
    (hv : Sound b ds l)
    (hh : ∀ k out, Run b ds l k out → 0 < weight out → k ≤ m) :
    Safe b ds (space l) m := by
  induction ds generalizing l m with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hv,he⟩ := hv
    refine ⟨hv, ?_⟩
    intro x e y hp
    have h := (positive_post d b l x e y).mpr hp
    have hc := hh _ _ (.step d l x e y (.stop ds _)) h
    refine ⟨by simpa using hc, ?_⟩
    rw [← support_post]
    apply ih (he x e y h)
    intro k out hr ho
    have := hh _ _ (.step d l x e y hr) ho
    omega

theorem limits {ds : List (Day H K)} {l : List H} {m : Bool → ℕ} (hl : 0 < weight l)
    (hv : ∀ b, Sound b ds l)
    (hh : ∀ b k out, Run b ds l k out → 0 < weight out → k ≤ m b) :
    count Fixed (start (space l)) ds ≤ m false + m true + min (m false) (m true) ∧
    count Rigid (start (space l)) ds ≤ m false + m true := by
  have h := (occupied l).mp hl
  have hs (b) := from_mass (hv b) (hh b)
  exact ⟨asymmetric h (hs false) (hs true), response h (hs false) (hs true)⟩

end Distinctions.Observer.QuantumHistory
