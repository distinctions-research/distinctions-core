module

public import Distinctions.Memory.Transfer

@[expose] public section

/-! # A third message would fit in the gap (What a Memory Must Do §§7–8)

A reader is oriented toward one selected answer. The third-message
decoder explicitly restores that pointer, inverts the gate and uses the
original distinguishing test. Capacity is evaluated with this sequential
test available, including any independent ready supplies.
-/

noncomputable section
namespace Distinctions.Memory

variable {V J : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup J] [Module ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H}

structure Reader (D : Pair K H) where
  blank : V
  ready : K.Pure blank
  gate : Gate H
  r : V
  s : V
  yes : K.Pure r
  no : K.Pure s
  test : V →ₗ[ℝ] ℝ
  probability : ∀ x ∈ K.K, test x ∈ Set.Icc (0:ℝ) 1
  hit : test r = 1
  miss : test s = 0
  retain : J →ₗ[ℝ] V
  positive : ∀ z ∈ H.K, K.Positive (retain z)
  on_product : ∀ x ∈ K.K, ∀ y ∈ K.K, retain (D.prod x y) = test y • x
  mass : ∀ z ∈ H.K, K.u (retain z) = test (D.right z)

namespace Reader
variable (R : Reader D)

def run := R.gate.U.toLinearMap ∘ₗ D.prod.flip R.blank
def pointer := D.right ∘ₗ R.run
def branch := R.retain ∘ₗ R.run
def effect := R.test ∘ₗ R.pointer
def restore := D.left ∘ₗ R.gate.U.symm.toLinearMap ∘ₗ D.prod.flip R.r ∘ₗ R.branch

/-- Probabilities of the three reports. -/
def decode (e : V →ₗ[ℝ] ℝ) (x : V) : ℝ × ℝ × ℝ :=
  (e (R.restore x), R.effect x - e (R.restore x), K.u x - R.effect x)

variable {x : V}

theorem run_mem (hx : x ∈ K.K) : R.run x ∈ H.K := R.gate.fwd (D.valid hx R.ready.1)
theorem pointer_mem (hx : x ∈ K.K) : R.pointer x ∈ K.K := D.right_mem (R.run_mem hx)

theorem yes_product (hx : x ∈ K.K) (he : R.pointer x = R.r) :
    R.run x = D.prod (D.left (R.run x)) R.r := by
  have hh : K.Pure (D.right (R.run x)) := by change K.Pure (R.pointer x); rw [he]; exact R.yes
  exact (D.factor (R.run_mem hx) hh).trans (by rw [← he]; rfl)

theorem yes_branch (hx : x ∈ K.K) (he : R.pointer x = R.r) :
    R.branch x = D.left (R.run x) := by
  change R.retain (R.run x) = _
  conv_lhs => rw [R.yes_product hx he]
  rw [R.on_product _ (D.left_mem (R.run_mem hx)) _ R.yes.1,R.hit,one_smul]

theorem no_branch (hx : x ∈ K.K) (he : R.pointer x = R.s) : R.branch x = 0 := by
  have hh : K.Pure (D.right (R.run x)) := by change K.Pure (R.pointer x); rw [he]; exact R.no
  have h := D.factor (R.run_mem hx) hh
  change R.run x = D.prod _ (R.pointer x) at h
  rw [he] at h
  change R.retain (R.run x) = _
  rw [h,R.on_product _ (D.left_mem (R.run_mem hx)) _ R.no.1,R.miss,zero_smul]

theorem restored (hx : x ∈ K.K) (he : R.pointer x = R.r) : R.restore x = x := by
  change D.left (R.gate.U.symm (D.prod (R.branch x) R.r)) = x
  rw [R.yes_branch hx he,← R.yes_product hx he]
  change D.left (R.gate.U.symm (R.gate.U (D.prod x R.blank))) = x
  rw [R.gate.U.symm_apply_apply,D.fst hx R.ready.1]

theorem decode_yes (e : V →ₗ[ℝ] ℝ) (hx : x ∈ K.K) (he : R.pointer x = R.r) :
    R.decode e x = (e x,1-e x,0) := by
  simp [decode,R.restored hx he,effect,he,R.hit,K.normed hx]

theorem decode_no (e : V →ₗ[ℝ] ℝ) (hx : x ∈ K.K) (he : R.pointer x = R.s) :
    R.decode e x = (0,0,1) := by
  have h : R.restore x = 0 := by simp [restore,R.no_branch hx he]
  simp [decode,h,effect,he,R.miss,K.normed hx]

end Reader

/-- Access to readers, binary tests, and their three-way decoding procedures.
Coverage at all non-full states is the boundary registration premise. -/
structure Access (D : Pair K H) where
  available : Reader D → Prop
  binary : (V →ₗ[ℝ] ℝ) → Prop
  ternary : (V → ℝ × ℝ × ℝ) → Prop
  can_read : ∀ R, available R → binary R.effect
  sequential : ∀ R e, available R → binary e → ternary (R.decode e)
  capacity : ∀ d, ternary d → ∀ x ∈ K.K, ∀ y ∈ K.K, ∀ z ∈ K.K,
    d x = (1,0,0) → d y = (0,1,0) → d z = (0,0,1) → False
  cover : ∀ m ∈ K.K, ¬K.Full m → ∃ R, available R ∧ R.pointer m = R.r ∧
    ∃ z ∈ K.K, R.pointer z = R.s

namespace Access
variable (A : Access D) {x y : V}

/-- The same contradiction works at every interior weight of the segment. -/
theorem full_pair (hx : x ∈ K.K) (hy : y ∈ K.K)
    {e : V →ₗ[ℝ] ℝ} (he : A.binary e) (h₁ : e x = 1) (h₀ : e y = 0)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) : K.Full (mix p x y) := by
  by_contra hm
  obtain ⟨R,hR,hr,z,hz,hs⟩ := A.cover _ (Body.mix_mem hx hy hp.le hp'.le) hm
  rw [map_mix] at hr
  obtain ⟨hrx,hry⟩ := R.yes.2 (R.pointer_mem hx) (R.pointer_mem hy) hp hp' hr
  apply A.capacity _ (A.sequential _ _ hR he) x hx y hy z hz
  · simp [R.decode_yes e hx hrx,h₁]
  · simp [R.decode_yes e hy hry,h₀]
  · exact R.decode_no e hz hs

theorem full_answers {R : Reader D} (hR : A.available R)
    (hx : x ∈ K.K) (hy : y ∈ K.K) (h₁ : R.pointer x = R.r) (h₀ : R.pointer y = R.s) :
    K.Full (mix (1/2) x y) :=
  A.full_pair hx hy (A.can_read _ hR) (by simp [Reader.effect,h₁,R.hit])
    (by simp [Reader.effect,h₀,R.miss]) (by norm_num) (by norm_num)

end Access
end Distinctions.Memory
