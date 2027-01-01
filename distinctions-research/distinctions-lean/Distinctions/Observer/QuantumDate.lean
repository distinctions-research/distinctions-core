module

public import Distinctions.Observer.PerfectVisit

@[expose] public section

/-!
# What a public history can establish about the next quantum write

The state after a public prefix is a support subspace. Choosing the
overwritten site is public. The bit removed by the reset is not. Each
successor therefore takes the span over *both* Kraus indices before
the next job. Nothing selects an individual hidden branch for the reader.
-/

noncomputable section
namespace Distinctions.Observer.QuantumDate

open PerfectVisit
open scoped InnerProductSpace

inductive Exposure
  | clean
  | left
  | right
  deriving DecidableEq

def component : Exposure → Bool → Hit
  | .clean, _ => .clean
  | .left, i => .left i
  | .right, i => .right i

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

abbrev Support (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  Submodule ℂ H

/-- Wires at a service boundary. The two output components together
are an isometry. Only the occupied input supports need valid writes. -/
structure Day (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  write : Bool → H →ₗ[ℂ] (Word → K)
  read : Bool → (Word → K) →ₗ[ℂ] H
  split : ∀ u v, ∑ p, ⟪u p, v p⟫_ℂ =
    ⟪read false u, read false v⟫_ℂ + ⟪read true u, read true v⟫_ℂ

variable (d : Day H K) (b : Bool) (s : Support H)

/-- The erasure test applies to all superpositions inside this support. -/
structure Valid : Prop where
  privateOn : ∀ h ∈ s, Private (d.write false h) (d.write true h)
  live : ∀ h ∈ s, h ≠ 0 → ∀ x, d.write x h ≠ 0

def nextState (x : Bool) (e : Exposure) (y : Bool) : Support H :=
  Submodule.span ℂ {v | ∃ h ∈ s, ∃ i, v = d.read y
    (hit b (component e i) (d.write x h))}

def Possible (x : Bool) (e : Exposure) (y : Bool) : Prop :=
  nextState d b s x e y ≠ ⊥

def Fails : Prop := ∃ x e, Possible d b s x e (!x)

/-- Only the zero pattern of computational-basis probabilities is needed. -/
def Shows (x : Bool) (p : Word) : Prop := ∃ h ∈ s, d.write x h p ≠ 0

def Oriented (a : Bool) : Prop :=
  ∀ h ∈ s, On a (d.write false h) ∧ On (!a) (d.write true h)

theorem impossible (x : Bool) (e : Exposure) (y : Bool) :
    ¬ Possible d b s x e y ↔
    ∀ h ∈ s, ∀ i, d.read y (hit b (component e i) (d.write x h)) = 0 := by
  rw [Possible, not_ne_iff, nextState, eq_bot_iff, Submodule.span_le]
  constructor
  · intro hz h hh i
    exact (Submodule.mem_bot ℂ).mp (hz ⟨h,hh,i,rfl⟩)
  · rintro hz _ ⟨h,hh,i,rfl⟩
    exact (Submodule.mem_bot ℂ).mpr (hz h hh i)

theorem reader_live (u : Word → K) (hu : u ≠ 0) : ∃ y, d.read y u ≠ 0 := by
  by_contra! h
  have hi := d.split u u
  rw [h, h, inner_zero_right, add_zero] at hi
  have hr := congrArg Complex.re hi
  rw [Complex.re_sum, Complex.zero_re] at hr
  have rn (i : Word) : (⟪u i,u i⟫_ℂ).re = ‖u i‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) (u i)
  simp only [rn] at hr
  apply hu
  funext p
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => sq_nonneg ‖u q‖).mp hr p (Finset.mem_univ p)))

variable {d b s}

theorem some_clean (hv : Valid d s) (hs : s ≠ ⊥) (b x : Bool) :
    ∃ y, Possible d b s x .clean y := by
  obtain ⟨h,hm,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
  obtain ⟨y,hy⟩ := reader_live d _ (hv.live h hm hn x)
  exact ⟨y, Classical.byContradiction fun hz => hy ((impossible _ _ _ _ _ _).mp hz h hm false)⟩

private theorem no_error (hf : ¬ Fails d b s) (h : H) (hh : h ∈ s) (x : Bool) (k : Hit) :
    d.read (!x) (hit b k (d.write x h)) = 0 := by
  have hi (e i) := (impossible d b s x e (!x)).mp (fun he => hf ⟨x,e,he⟩) h hh i
  cases k with
  | clean => exact hi .clean false
  | left i => exact hi .left i
  | right i => exact hi .right i

theorem perfect (hf : ¬ Fails d b s) (h : H) (hh : h ∈ s) :
    Perfect b (d.write false h) (d.write true h) := by
  intro i j
  have h₀ := no_error hf h hh false i
  have h₁ := no_error hf h hh true j
  simp only [Bool.not_false, Bool.not_true] at h₀ h₁
  rw [d.split, h₀, h₁, inner_zero_right, inner_zero_left, add_zero]

omit [InnerProductSpace ℂ K] in
private theorem nonzero {a : Bool} {u : Word → K} (hu : On a u) (hn : u ≠ 0) :
    u (a,a) ≠ 0 := by
  intro h
  apply hn
  funext p
  by_cases he : p = (a,a)
  · subst p; exact h
  exact hu p he
/-- The two private vectors on matched words differ by a scalar.
No one-dimensional private space is assumed. -/
private theorem multiple {u v : Word → K} {a c : Bool} (ha : On a u) (hc : On c v)
    (he : ∀ x, mix u u x = mix v v x) : ∃ z : ℂ, v (c,c) = z • u (a,a) := by
  by_cases hz : v (c,c) = 0
  · exact ⟨0, by rw [hz,zero_smul]⟩
  have hh := he (v (c,c))
  unfold mix at hh
  rw [Finset.sum_eq_single (a,a) (fun p _ hp => by rw [ha _ hp, smul_zero])
        (by simp),
      Finset.sum_eq_single (c,c) (fun p _ hp => by rw [hc _ hp, smul_zero])
        (by simp)] at hh
  have hn : ⟪v (c,c),v (c,c)⟫_ℂ ≠ 0 := fun h => hz (inner_self_eq_zero.mp h)
  exact ⟨_, (inv_smul_smul₀ hn (v (c,c))).symm.trans
    ((congrArg (fun t => (⟪v (c,c),v (c,c)⟫_ℂ)⁻¹ • t) hh.symm).trans (smul_smul ..))⟩

omit [InnerProductSpace ℂ K] in
private theorem clash {u v : Word → K} {a c : Bool} (ha : On a u) (hc : On c v)
    (ne : a ≠ c) (hu : u ≠ 0) (hv : v ≠ 0) {j} (h : On j (u+v)) : False := by
  by_cases hj : a = j
  · have hz := h (c,c) (by simp [← hj, ne.symm])
    rw [Pi.add_apply, ha _ (by simp [ne.symm]), zero_add] at hz
    exact nonzero hc hv hz
  have hz := h (a,a) (by simp [hj])
  rw [Pi.add_apply, hc _ (by simp [ne]), add_zero] at hz
  exact nonzero ha hu hz

/-- A perfect conditional visit forces a common orientation throughout
its support. Apply the single-vector argument to a sum of two histories. -/
theorem common (hs : s ≠ ⊥) (hv : Valid d s) (hf : ¬ Fails d b s) :
    ∃ a, Oriented d s a := by
  have one (h) (hh : h ∈ s) := matched (hv.privateOn h hh) (perfect hf h hh)
  obtain ⟨u,hu,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
  obtain ⟨a,ha,_⟩ := one u hu
  refine ⟨a, ?_⟩
  intro v hm
  by_cases hz : v = 0
  · subst v
    simp [On]
  obtain ⟨c,hc,hr⟩ := one v hm
  by_cases he : a = c
  · subst c; exact ⟨hc,hr⟩
  obtain ⟨j,hj,_⟩ := one (u+v) (s.add_mem hu hm)
  rw [map_add] at hj
  exact (clash ha hc he (hv.live u hu hn false) (hv.live v hm hz false) hj).elim
/-- Fix the logical input that writes 11, for either convention. -/
theorem align {a : Bool} (h : Oriented d s a) (v : H) (hv : v ∈ s) :
    On true (d.write (!a) v) ∧ On false (d.write a v) := by
  cases a
  · exact (h v hv).symm
  exact h v hv

private theorem swap_private (hv : Valid d s) {v} (hm : v ∈ s) (a : Bool) :
    ∀ x, mix (d.write a v) (d.write a v) x = mix (d.write (!a) v) (d.write (!a) v) x := by
  cases a
  · exact (hv.privateOn _ hm).equal
  exact fun x => ((hv.privateOn _ hm).equal x).symm

omit [InnerProductSpace ℂ K] in
private theorem left_hit {u : Word → K} (hu : On true u) (i : Bool) :
    hit false (.left i) u =
      fun p => if i = true ∧ p = (false,true) then u (true,true) else 0 := by
  funext ⟨j,k⟩
  cases i <;> cases j <;> cases k <;> simp [hit,hu _ (by decide : (false,false) ≠ (true,true)),
    hu _ (by decide : (false,true) ≠ (true,true)), hu _ (by decide : (true,false) ≠ (true,true))]

omit [InnerProductSpace ℂ K] in
private theorem right_hit {u : Word → K} (hu : On false u) (i : Bool) :
    hit true (.right i) u =
      fun p => if i = false ∧ p = (false,true) then u (false,false) else 0 := by
  funext ⟨j,k⟩
  cases i <;> cases j <;> cases k <;> simp [hit,hu _ (by decide : (true,true) ≠ (false,false)),
    hu _ (by decide : (false,true) ≠ (false,false)), hu _ (by decide : (true,false) ≠ (false,false))]

/-- Equality of the complete conditional supports, for each possible
answer separately. The hidden reset components are summed out. -/
theorem same_next {a : Bool} (hv : Valid d s) (ho : Oriented d s a) (y : Bool) :
    nextState d false s (!a) .left y = nextState d true s a .right y := by
  unfold nextState
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨v,hm,i,rfl⟩
    obtain ⟨hl,hr⟩ := align ho v hm
    obtain ⟨z,hz⟩ := multiple hr hl (swap_private hv hm a)
    have he : hit false (.left i) (d.write (!a) v) = z • hit true (.right (!i)) (d.write a v) := by
      rw [left_hit hl, right_hit hr,hz]
      funext p
      cases i <;> simp [apply_ite (fun x : K => z • x)]
    rw [component, he, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v,hm,!i,rfl⟩)
  · rintro _ ⟨v,hm,i,rfl⟩
    obtain ⟨hl,hr⟩ := align ho v hm
    obtain ⟨z,hz⟩ := multiple hl hr (fun x => (swap_private hv hm a x).symm)
    have he : hit true (.right i) (d.write a v) = z • hit false (.left (!i)) (d.write (!a) v) := by
      rw [left_hit hl, right_hit hr,hz]
      funext p
      cases i <;> simp [apply_ite (fun x : K => z • x)]
    rw [component, he, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v,hm,!i,rfl⟩)

theorem pair {a : Bool} (hs : s ≠ ⊥) (hv : Valid d s) (ho : Oriented d s a) :
    ∃ y, Possible d false s (!a) .left y ∧
      nextState d false s (!a) .left y = nextState d true s a .right y := by
  obtain ⟨v,hm,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
  have hl := (align ho v hm).1
  have hnz : hit false (.left true) (d.write (!a) v) ≠ 0 := by
    intro hz
    exact nonzero hl (hv.live _ hm hn _) (congrFun hz (false,true))
  obtain ⟨y,hy⟩ := reader_live d _ hnz
  exact ⟨y, Classical.byContradiction fun hz =>
    hy ((impossible _ _ _ _ _ _).mp hz v hm true), same_next hv ho y⟩

theorem clean_agrees (d : Day H K) (s : Support H) (x y : Bool) :
    nextState d false s x .clean y = nextState d true s x .clean y := rfl

end Distinctions.Observer.QuantumDate
