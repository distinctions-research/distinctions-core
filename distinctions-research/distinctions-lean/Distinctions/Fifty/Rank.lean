module

public import Distinctions.Fifty.Lower

@[expose] public section

/-!
# Binary ranks from explicit triangular bases

A packed column is a vector over the binary field with XOR addition.
Rank k means its column span has exactly 2^k distinct vectors. The
certificates give coefficient masks, not asserted elimination results.
Only the 37 proposed combinations are expanded by reduction. The proof
below derives the cardinality without enumerating a span of size 2^37.
-/

namespace Distinctions.Fifty
open List

/-- Site i of the packed column is exactly coordinate j of the ith profile. -/
theorem col_testBit (s : List ℕ) (j i : ℕ) (hi : i < s.length) :
    (col s j).testBit i = s[i].testBit j := by
  induction s generalizing i with
  | nil => simp at hi
  | cons x s ih =>
    have he : col (x::s) j = 2 * col s j + (x.testBit j).toNat := rfl
    rw [he]
    cases i with
    | zero =>
      rw [getElem_cons_zero,Nat.testBit_zero]
      cases x.testBit j <;> simp [Nat.add_mod]
    | succ i =>
      rw [getElem_cons_succ,Nat.testBit_succ]
      have hl : (2 * col s j + (x.testBit j).toNat) / 2 = col s j := by
        cases x.testBit j <;> simp
        omega
      rw [hl]
      exact ih _ (by simpa using hi)

def Rank (columns : List ℕ) (k : ℕ) : Prop :=
  (masks columns).toFinset.card = 2^k

def quadratic (s : List ℕ) : List ℕ :=
  (full :: linear s) ++ (range 8).flatMap fun i =>
    ((range 8).filter fun j => decide (i < j)).map fun j => col s i &&& col s j

private def combine : List ℕ → ℕ → ℕ
  | [], _ => 0
  | v::t, n =>
    let x := combine t (n/2)
    if n%2 = 1 then x ^^^ v else x

private theorem combine_mem (s : List ℕ) (n : ℕ) : combine s n ∈ masks s := by
  induction s generalizing n with
  | nil => exact masks_zero _
  | cons v t ih =>
    rw [masks_cons, combine]
    split
    · exact .inr ⟨_,ih _,rfl⟩
    · exact .inl (ih _)

private theorem zeros {i : ℕ} {s : List ℕ} (h : ∀ v ∈ s, v.testBit i = false)
    {x : ℕ} (hx : x ∈ masks s) : x.testBit i = false := by
  induction s generalizing x with
  | nil => simp [masks] at hx; simp [hx]
  | cons v t ih =>
    have ht := fun y hy => h y (mem_cons_of_mem v hy)
    rcases masks_cons.mp hx with hx|⟨y,hy,rfl⟩
    · exact ih ht hx
    · simp [Nat.testBit_xor, ih ht hy, h v (mem_cons_self ..)]

private def triangular : List (ℕ × ℕ) → Bool
  | [] => true
  | (i,v)::t => v.testBit i && t.all (fun e => !(e.2.testBit i)) && triangular t

private theorem independent {b : List (ℕ × ℕ)} (h : triangular b = true) :
    (masks (b.map Prod.snd)).Nodup := by
  induction b with
  | nil => simp [masks]
  | cons e t ih =>
    obtain ⟨i,v⟩ := e
    simp only [triangular, Bool.and_eq_true,all_eq_true,Bool.not_eq_true'] at h
    refine shifted (ih h.2) ?_
    intro hv
    have h0 : v.testBit i = false := zeros (s := t.map Prod.snd) (by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      exact h.1.2 y hy) hv
    rw [h.1.1] at h0
    contradiction

private def basis (s : List ℕ) (cert : List (ℕ × ℕ)) :=
  cert.map (fun e => (e.1, combine s e.2))

private theorem certify (s : List ℕ) (cert : List (ℕ × ℕ)) (k : ℕ)
    (hs : s.length = k) (hc : cert.length = k)
    (h : triangular (basis s cert) = true) : Rank s k := by
  let t := (basis s cert).map Prod.snd
  have ht : t ⊆ masks s := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_map.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp he
    exact combine_mem _ _
  have sub : (masks t).toFinset ⊆ (masks s).toFinset :=
    fun _ hx => mem_toFinset.mpr (masks_incl ht (mem_toFinset.mp hx))
  have lower := Finset.card_le_card sub
  have hi : (masks t).Nodup := independent h
  have hl : t.length = k := by simp [t,basis,hc]
  rw [toFinset_card_of_nodup hi, masks_length,hl] at lower
  have upper := toFinset_card_le (masks s)
  rw [masks_length,hs] at upper
  exact le_antisymm upper lower

private def easyCert1 : List (ℕ × ℕ) := [(36, 1)]
private def easyCert9 : List (ℕ × ℕ) := [
  (36, 1), (35, 256), (34, 128), (33, 64),
  (32, 32), (31, 16), (30, 8), (29, 4),
  (28, 2)]
private def easyCert37 : List (ℕ × ℕ) := [
  (36, 1), (35, 256), (34, 128), (33, 64),
  (32, 32), (31, 16), (30, 8), (29, 4),
  (28, 2), (27, 68719476736), (26, 34359738368), (25, 8589934592),
  (24, 1073741824), (23, 67108864), (22, 2097152), (21, 32768),
  (20, 17179869184), (19, 4294967296), (18, 536870912), (17, 33554432),
  (16, 1048576), (15, 16384), (14, 2147483648), (13, 268435456),
  (12, 16777216), (11, 524288), (10, 8192), (9, 134217728),
  (8, 8388608), (7, 262144), (6, 4096), (5, 4194304),
  (4, 131072), (3, 2048), (2, 65536), (1, 1024),
  (0, 512)]
private def hardCert1 : List (ℕ × ℕ) := [(36, 1)]
private def hardCert9 : List (ℕ × ℕ) := [
  (36, 1), (35, 4), (34, 12), (32, 45),
  (31, 2), (30, 25), (29, 119), (27, 129),
  (17, 257)]
private def hardCert37 : List (ℕ × ℕ) := [
  (36, 1), (35, 4), (34, 12), (33, 65544),
  (32, 45), (31, 2), (30, 25), (29, 119),
  (28, 2073), (27, 129), (26, 6275), (25, 198771),
  (24, 395487), (23, 4295362686), (22, 629), (21, 1026),
  (20, 4393503), (19, 14338), (18, 932354), (17, 257),
  (16, 25600), (15, 1391582), (14, 34299686), (13, 58370),
  (12, 2097156), (11, 270560343), (10, 20776930), (9, 8877075092),
  (8, 137134626), (7, 118905289), (6, 13041712), (5, 1608332959),
  (4, 814181611), (3, 2957534344), (2, 37391874856), (1, 33628087017),
  (0, 72211817622)]

def Profile (s : List ℕ) : Prop :=
  Rank [full] 1 ∧ Rank (full :: linear s) 9 ∧ Rank (quadratic s) 37

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

theorem easy_profile : Profile easy :=
  ⟨certify _ easyCert1 _ rfl rfl (by decide +kernel),
    certify _ easyCert9 _ rfl rfl (by decide +kernel),
    certify _ easyCert37 _ (by decide +kernel) rfl (by decide +kernel)⟩

theorem hard_profile : Profile hard :=
  ⟨certify _ hardCert1 _ rfl rfl (by decide +kernel),
    certify _ hardCert9 _ rfl rfl (by decide +kernel),
    certify _ hardCert37 _ (by decide +kernel) rfl (by decide +kernel)⟩

end Distinctions.Fifty
