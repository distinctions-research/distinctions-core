module

public import Distinctions.Observer.ServiceGateTrigger

@[expose] public section

/-!
# A reversible queue and a trigger that excludes its mirror

Use a cyclic set of places, including the port at zero. A forward step
moves the letter at i + 1 to i. Reversal negates the indices, exchanges
the two service tags and conjugates amplitudes. The ordinary tags and
the auxiliary register stay in place. A pair of different letters at
reflected positions prevents a trigger and its reverse from overlapping.
-/

noncomputable section
namespace Distinctions.Observer.ServiceGate.Queue

open Submodule
open scoped InnerProductSpace

variable {T G L I : Type*} [Fintype T] [Fintype G] [Fintype L] [Fintype I]
    [AddCommGroup L] [One L]

abbrev Label (T G L I : Type*) := (T ⊕ Bool) × G × (L → I)

def flip : T ⊕ Bool → T ⊕ Bool
  | .inl t => .inl t
  | .inr b => .inr (!b)

def reverseLabel (z : Label T G L I) : Label T G L I :=
  (flip z.1, z.2.1, fun i => z.2.2 (-i))

def predecessor (z : Label T G L I) : Label T G L I :=
  (z.1, z.2.1, fun i => z.2.2 (i - 1))

def origin (z : Label T G L I) : Label T G L I :=
  (flip z.1, z.2.1, fun i => z.2.2 (1 - i))

omit [Fintype T] [Fintype G] [Fintype I] [Fintype L] [One L] in
theorem reverse_twice (z : Label T G L I) : reverseLabel (reverseLabel z) = z := by
  rcases z with ⟨t|b,g,w⟩ <;> simp [reverseLabel,flip]

omit [Fintype T] [Fintype G] [Fintype I] [Fintype L] in
theorem origin_twice (z : Label T G L I) : origin (origin z) = z := by
  rcases z with ⟨t|b,g,w⟩ <;> simp [origin,flip]

omit [Fintype T] [Fintype G] [Fintype I] [Fintype L] in
theorem origin_eq (z : Label T G L I) : predecessor (reverseLabel z) = origin z := by
  simp [predecessor,reverseLabel,origin]

def roll : Equiv.Perm (Label T G L I) where
  toFun z := (z.1,z.2.1,fun i => z.2.2 (i+1))
  invFun := predecessor
  left_inv z := by simp [predecessor]
  right_inv z := by simp [predecessor]

def labelFlip : Equiv.Perm (Label T G L I) :=
  ⟨reverseLabel,reverseLabel,reverse_twice,reverse_twice⟩

abbrev Bank (T G L I : Type*) := EuclideanSpace ℂ (Label T G L I)

variable [DecidableEq L]

def mirror (T G L I : Type*) [Fintype T] [Fintype G] [Fintype L] [Fintype I]
    [AddCommGroup L] [DecidableEq L] : Bank T G L I ≃ₗᵢ⋆[ℂ] Bank T G L I :=
  let f : Bank T G L I → Bank T G L I := fun x =>
    (WithLp.equiv 2 _).symm fun z => star (x (reverseLabel z))
  have h (x : Bank T G L I) (z : Label T G L I) : f x z = star (x (reverseLabel z)) := rfl
  have hi : Function.Involutive f := by
    intro x
    ext z
    rw [h,h,reverse_twice,star_star]
  { toFun := f
    invFun := f
    left_inv := hi
    right_inv := hi
    map_add' := by
      intro x y
      ext z
      simp [h]
    map_smul' := by
      intro a x
      ext z
      simp [h,mul_comm]
    norm_map' := by
      intro x
      change ‖f x‖ = ‖x‖
      rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
      simp only [h,Complex.star_def,Complex.norm_conj]
      exact congrArg Real.sqrt (Equiv.sum_comp labelFlip (fun z => ‖x z‖ ^ 2)) }

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e : E ≃ₗᵢ[ℂ] Bank T G L I)

def fifo : E ≃ₗᵢ[ℂ] E :=
  (e.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ roll)).trans e.symm

def reversal : E ≃ₗᵢ⋆[ℂ] E := (e.trans (mirror T G L I)).trans e.symm

omit [One L] in
theorem at_reversal (x : E) (z : Label T G L I) :
    e (reversal e x) z = star (e x (reverseLabel z)) := by
  change e (e.symm _) z = _
  rw [e.apply_symm_apply]
  rfl

theorem at_fifo (x : E) (z : Label T G L I) :
    e (fifo e x) z = e x (predecessor z) := by
  change e (e.symm _) z = _
  rw [e.apply_symm_apply]
  rfl

theorem at_search (x : E) (z : Label T G L I) :
    e (reversal e (fifo e x)) z = star (e x (origin z)) := by
  rw [at_reversal,at_fifo,origin_eq]

omit [One L] in
theorem involution : Function.Involutive (reversal e) := by
  intro x
  apply e.injective
  ext z
  rw [at_reversal,at_reversal,reverse_twice,star_star]

theorem search (x : E) : reversal e (fifo e (reversal e (fifo e x))) = x := by
  apply e.injective
  ext z
  rw [at_search,at_search,origin_twice,star_star]

def sector (P : Label T G L I → Prop) : Submodule ℂ E where
  carrier := {x | ∀ z, ¬ P z → e x z = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy z hz
    rw [map_add,PiLp.add_apply,hx z hz,hy z hz,add_zero]
  smul_mem' := by
    intro a x hx z hz
    rw [map_smul,PiLp.smul_apply,hx z hz,smul_zero]

omit [AddCommGroup L] [One L] in
theorem orthogonal {x y : E}
    (h : ∀ z, e x z ≠ 0 → e y z = 0) : ⟪x,y⟫_ℂ = 0 := by
  rw [← e.inner_map_map,PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : e x z = 0
  · rw [hz,inner_zero_left]
  · rw [h z hz,inner_zero_right]

def ordinary := sector e fun z => ∃ t : T, z.1 = .inl t

def forward := sector e fun z => z.1 = .inr true

def pattern (p : L) (a b : I) :=
  sector e fun z => z.2.2 p = a ∧ z.2.2 (1-p) = b

omit [AddCommGroup L] [One L] in
theorem separate : forward e ≤ (ordinary e)ᗮ := by
  intro x hx
  apply (mem_orthogonal' _ _).mpr
  intro y hy
  apply orthogonal e
  intro z hz
  have hf : z.1 = .inr true := Classical.byContradiction fun h => hz (hx z h)
  exact hy z (by simp [hf])

omit [One L] in
theorem backward (x : E) (hx : x ∈ forward e) :
    reversal e x ∈ (ordinary e ⊔ forward e)ᗮ := by
  apply (mem_orthogonal' _ _).mpr
  intro y hy
  apply orthogonal e
  intro z hz
  rw [at_reversal] at hz
  have hf : flip z.1 = .inr true := by
    by_contra h
    exact hz (by rw [hx _ h,star_zero])
  have he : z.1 = .inr false := by
    cases hh : z.1 with
    | inl t => simp [hh,flip] at hf
    | inr b => cases b <;> simp [hh,flip] at hf ⊢
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hy
  rw [map_add,PiLp.add_apply,hu z (by simp [he]),hv z (by simp [he]),add_zero]

theorem stays (x : E) (hx : x ∈ ordinary e) :
    reversal e (fifo e x) ∈ ordinary e := by
  intro z hz
  rw [at_search,hx,star_zero]
  intro h
  obtain ⟨t,ht⟩ := h
  change flip z.1 = .inl t at ht
  cases he : z.1 with
  | inl k => exact hz ⟨k,he⟩
  | inr b => simp [he,flip] at ht

theorem exclusion {D : Submodule ℂ E} {p : L} {a b : I}
    (hne : a ≠ b) (hp : D ≤ pattern e p a b) (y : E) (hy : y ∈ D) :
    reversal e (fifo e y) ∈ Dᗮ := by
  apply (mem_orthogonal _ _).mpr
  intro x hx
  apply orthogonal e
  intro z hz
  have hm : z.2.2 p = a ∧ z.2.2 (1-p) = b := Classical.byContradiction fun h => hz (hp hx z h)
  rw [at_search,hp hy,star_zero]
  exact fun h => hne (h.1.symm.trans hm.2)

/-- The only tag conditions left for the service are where its
inputs and outputs fit. The queue geometry supplies the remaining
hypotheses to the stationary extension theorem. -/
theorem geometry {p : L} {a b : I} {D S : Submodule ℂ E}
    (V : S →ₗᵢ[ℂ] E) (hne : a ≠ b) (hp : D ≤ pattern e p a b)
    (hd : D ≤ ordinary e) (hi : D ≤ S) (hs : S ≤ D ⊔ forward e)
    (hv : ∀ s : S, V s ∈ forward e) :
    Tags (reversal e) (fifo e) S V (ordinary e) (forward e) D ∧
      ∀ y ∈ D, reversal e (fifo e y) ∈ Dᗮ :=
  ⟨⟨involution e,search e,stays e,separate e,backward e,hd,hi,hs,hv⟩,
    exclusion e hne hp⟩

/-- Any input in the trigger subspace is served exactly, independently
of its unknown amplitudes. Ordinary inputs see pure queue motion off
the two exceptional projections. -/
theorem stationary [FiniteDimensional ℂ E] {p : L} {a b : I} {D S : Submodule ℂ E}
    (V : S →ₗᵢ[ℂ] E) (hne : a ≠ b) (hp : D ≤ pattern e p a b)
    (hd : D ≤ ordinary e) (hi : D ≤ S) (hs : S ≤ D ⊔ forward e)
    (hv : ∀ s : S, V s ∈ forward e) :
    ∃ U : E ≃ₗᵢ[ℂ] E, (∀ s : S, U s = V s) ∧
      (∀ x, reversal e (U (reversal e x)) = U.symm x) ∧
      (∀ x ∈ untouched (reversal e) (fifo e) (ordinary e) D, U x = fifo e x) ∧
      ∀ (R : ℕ → E ≃ₗᵢ[ℂ] E) (x : E) (n : ℕ),
        (∀ i < n, path (fifo e) R x i ∈ ordinary e ∧ path (fifo e) R x i ∈ Dᗮ) →
        ∀ s : S, ‖U (path U R x n) - V s‖ ≤
          2 * (∑ i ∈ Finset.range n,
            ‖D.orthogonalProjection (reversal e (fifo e (path (fifo e) R x i)))‖) +
            ‖path (fifo e) R x n - s‖ := by
  obtain ⟨h,hrev⟩ := geometry e V hne hp hd hi hs hv
  exact tagged h hrev

end Distinctions.Observer.ServiceGate.Queue
