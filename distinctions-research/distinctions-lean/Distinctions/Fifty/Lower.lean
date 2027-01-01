module

public import Distinctions.Fifty.Data

@[expose] public section

/-! # Triangularity of the sites paying at most one parity

Their signed single-test columns (constant one for the final free
site) are independent over the binary field. Count the distinct XOR
combinations directly, so the argument is independent of row order.
-/

namespace Distinctions.Fifty
open List

theorem masks_cons {x v : ℕ} {s : List ℕ} :
    x ∈ masks (v :: s) ↔ x ∈ masks s ∨ ∃ y ∈ masks s, y ^^^ v = x := by
  simp [masks]

theorem masks_length (s : List ℕ) : (masks s).length = 2 ^ s.length := by
  induction s with
  | nil => rfl
  | cons x s ih => simp [masks, ih, Nat.pow_succ, Nat.mul_two]

theorem masks_zero (s : List ℕ) : 0 ∈ masks s := by
  induction s with
  | nil => simp [masks]
  | cons x s ih => exact masks_cons.mpr (.inl ih)

theorem masks_xor {x y : ℕ} {s : List ℕ}
    (hx : x ∈ masks s) (hy : y ∈ masks s) : x ^^^ y ∈ masks s := by
  induction s generalizing x y with
  | nil => simp [masks] at hx hy; simp [masks,hx,hy]
  | cons i s ih =>
    rw [masks_cons] at hx hy ⊢
    rcases hx with hx|⟨a,ha,rfl⟩ <;> rcases hy with hy|⟨b,hb,rfl⟩
    · exact .inl (ih hx hy)
    · exact .inr ⟨_,ih hx hb,Nat.xor_assoc ..⟩
    · exact .inr ⟨_,ih ha hy,by rw [Nat.xor_assoc,Nat.xor_comm y i, ← Nat.xor_assoc]⟩
    · rw [Nat.xor_assoc, ← Nat.xor_assoc i, Nat.xor_comm i b, Nat.xor_assoc b,
        Nat.xor_self, Nat.xor_zero]
      exact .inl (ih ha hb)

theorem masks_incl {s t : List ℕ} (h : s ⊆ masks t) : masks s ⊆ masks t := by
  induction s with
  | nil => simpa [masks] using masks_zero t
  | cons i s ih =>
    intro x hx
    have hs := ih (fun y hy => h (mem_cons_of_mem _ hy))
    rcases masks_cons.mp hx with hx|⟨y,hy,rfl⟩
    · exact hs hx
    · exact masks_xor (hs hy) (h (mem_cons_self ..))

private def cheap : Plan → List ℕ
  | [] => []
  | (_,[]) :: r => full :: cheap r
  | (_,[x]) :: r => x :: cheap r
  | (_, _ :: _ :: _) :: r => cheap r

theorem shifted {s : List ℕ} {v : ℕ} (hs : (masks s).Nodup)
    (hv : v ∉ masks s) : (masks (v :: s)).Nodup := by
  unfold masks
  apply hs.append
  · apply Nodup.map _ hs
    intro x y he
    have h := congrArg (fun z => z ^^^ v) he
    simpa [Nat.xor_assoc] using h
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,hy',rfl⟩ := mem_map.mp hy
    exact hv (by simpa [← Nat.xor_assoc] using masks_xor hy' hx)

private def Indep (p : Plan) : Prop :=
  (masks (cheap p)).Nodup ∧
  ∀ v ∈ masks (cheap p), (∀ e ∈ p, v.testBit e.1 = false) → v = 0

private theorem add_indep {p : Plan} {i v : ℕ} {t : List ℕ}
    (h : Indep p) (hc : cheap ((i,t)::p) = v :: cheap p)
    (hi : v.testBit i = true) (ht : ∀ e ∈ p, v.testBit e.1 = false) :
    Indep ((i,t)::p) := by
  unfold Indep
  rw [hc]
  constructor
  · apply shifted h.1
    intro hv
    have he := h.2 v hv ht
    simp [he] at hi
  · intro x hx hx'
    rcases masks_cons.mp hx with hx|⟨y,hy,rfl⟩
    · exact h.2 x hx (fun e he => hx' e (mem_cons_of_mem _ he))
    · have he := h.2 y hy (fun e he => by
        have hh := hx' e (mem_cons_of_mem _ he)
        simpa [Nat.testBit_xor,ht e he] using hh)
      have hh := hx' _ (mem_cons_self ..)
      simp [he,hi] at hh

private theorem estimate {s : List ℕ} {p : Plan} (h : valid (affine s) p = true)
    (hlt : ∀ e ∈ p, e.1 < 37) :
    Indep p ∧ cheap p ⊆ affine s ∧ 2*p.length ≤ cost p + (cheap p).length + 1 := by
  induction p with
  | nil => simp [Indep,cheap,masks,cost]
  | cons e p ih =>
    obtain ⟨i,t⟩ := e
    simp only [valid, Bool.and_eq_true, all_eq_true, contains_iff_mem, any_eq_true,
      Bool.not_eq_true'] at h
    obtain ⟨⟨ht,hp⟩,hr⟩ := h
    obtain ⟨hind,hsub,hb⟩ := ih hr (fun e he => hlt e (mem_cons_of_mem _ he))
    cases t with
    | nil =>
      have he : p = [] := by
        cases p with
        | nil => rfl
        | cons e p => obtain ⟨_,hf,_⟩ := hp _ (mem_cons_self ..); contradiction
      subst p
      have hi : i < 37 := hlt _ (mem_cons_self ..)
      refine ⟨add_indep (v := full) hind rfl (by rw [full,Nat.testBit_two_pow_sub_one]; simp [hi]) (by simp), ?_, by simp [cheap,cost]⟩
      intro x hx
      simp [cheap] at hx
      subst x
      exact masks_cons.mpr (.inr ⟨0,masks_zero _,Nat.zero_xor _⟩)
    | cons v t =>
      cases t with
      | nil =>
        have hv := ht _ (mem_cons_self ..)
        refine ⟨add_indep hind rfl hv.2 ?_, ?_, ?_⟩
        · intro e he
          simpa using hp e he
        · exact List.cons_subset.mpr ⟨hv.1,hsub⟩
        · simp only [cost,cheap,length_cons,length_nil]; omega
      | cons w t =>
        refine ⟨⟨hind.1, fun x hx hh => hind.2 x hx
          (fun e he => hh e (mem_cons_of_mem _ he))⟩, hsub, ?_⟩
        simp only [cost,cheap,length_cons]; omega

private theorem cheap_le {s : List ℕ} {p : Plan} (h : valid (affine s) p = true)
    (hlt : ∀ e ∈ p, e.1 < 37) : (cheap p).length ≤ 9 ∧ 2*p.length ≤ cost p + 10 := by
  obtain ⟨hi,hs,hb⟩ := estimate h hlt
  have hsub : (masks (cheap p)).toFinset ⊆ (affine s).toFinset := by
    intro x hx
    exact mem_toFinset.mpr (masks_incl hs (mem_toFinset.mp hx))
  have hle := (Finset.card_le_card hsub).trans (toFinset_card_le _)
  rw [toFinset_card_of_nodup hi.1,masks_length,affine,masks_length] at hle
  have hh : (cheap p).length ≤ 9 := by
    simpa [linear] using (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp hle
  exact ⟨hh,by omega⟩

private theorem full_mem (s : List ℕ) : full ∈ affine s :=
  masks_cons.mpr (.inr ⟨0,masks_zero _,Nat.zero_xor _⟩)

private theorem first_three {s : List ℕ} (hn : noSingleton (affine s) = true)
    (hb : ∀ x ∈ affine s, x < 2^37)
    {i : ℕ} {t : List ℕ} {r : Plan}
    (hc : covers ((i,t)::r) = true) (h : valid (affine s) ((i,t)::r) = true) :
    3 ≤ t.length := by
  simp only [valid,Bool.and_eq_true,all_eq_true,contains_iff_mem,any_eq_true,
    Bool.not_eq_true'] at h
  simp only [covers,Bool.and_eq_true, all_eq_true, contains_iff_mem, sites, map_cons,
    mem_cons,mem_range] at hc
  have hi : i < 37 := of_decide_eq_true (hc.1.2 (i,t) (.inl rfl))
  have hf : full.testBit i = true := by rw [full,Nat.testBit_two_pow_sub_one]; simp [hi]
  apply Classical.byContradiction
  intro hlt
  have picked : ∃ a ∈ affine s, ∃ b ∈ affine s,
      a.testBit i = true ∧ b.testBit i = true ∧ ∀ z ∈ t, z = a ∨ z = b := by
    match t with
    | [] => exact ⟨full,full_mem _,full,full_mem _,hf,hf,by simp⟩
    | [a] =>
      have ha := h.1.1 _ (mem_cons_self ..)
      exact ⟨a,ha.1,full,full_mem _,ha.2,hf,by simp⟩
    | [a,b] =>
      have ha := h.1.1 _ (mem_cons_self ..)
      have hb' := h.1.1 b (by simp)
      exact ⟨a,ha.1,b,hb'.1,ha.2,hb'.2,by simp⟩
    | _::_::_::_ => simp at hlt
  obtain ⟨a,ha,b,hb',hai,hbi,ht⟩ := picked
  have he : a &&& b = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_two_pow]
    by_cases hij : i = j
    · subst j
      simp [Nat.testBit_and,hai,hbi]
    rw [decide_eq_false hij]
    by_cases hj : j < 37
    · have hm := hc.2 j hj
      rcases hm with hji|hm
      · exact False.elim (hij hji.symm)
      obtain ⟨e,he,heq⟩ := mem_map.mp hm
      obtain ⟨z,hz,hbit⟩ := h.1.2 e he
      rw [heq] at hbit
      rcases ht z hz with rfl|rfl <;> simp [Nat.testBit_and,hbit]
    · exact Nat.testBit_lt_two_pow (Nat.and_lt_two_pow a
        ((hb b hb').trans_le (Nat.pow_le_pow_right (by decide) (by omega))))
  have bad := all_eq_true.mp (all_eq_true.mp hn a ha) b hb'
  dsimp only at bad
  rw [he, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self] at bad
  simp [Nat.two_pow_pos i |>.ne'] at bad

theorem easy_min : IsLeast (bills easy) 64 := by
  refine ⟨easy_witness,?_⟩
  rintro _ ⟨p,hc,h,rfl⟩
  simp only [covers,Bool.and_eq_true,beq_iff_eq,all_eq_true,decide_eq_true_eq] at hc
  have b := (cheap_le h hc.1.2).2
  rw [hc.1.1] at b
  omega

theorem hard_min_of_check (hn : noSingleton (affine hard) = true) : IsLeast (bills hard) 65 := by
  refine ⟨hard_witness,?_⟩
  rintro _ ⟨p,hc,h,rfl⟩
  rcases p with _ | ⟨⟨i,t⟩,r⟩
  · simp [covers] at hc
  have hb : ∀ x ∈ affine hard, x < 2^37 := by
    rw [hard_affine]
    have h' : hardAffine.all (fun x => decide (x < 2^37)) = true := by decide +kernel
    simpa only [all_eq_true,decide_eq_true_eq] using h'
  have h3 := first_three hn hb hc h
  simp only [covers,Bool.and_eq_true,beq_iff_eq,all_eq_true,decide_eq_true_eq,length_cons] at hc
  have hr := (cheap_le (s := hard) (p := r) (Bool.and_eq_true_iff.mp h).2
    (fun e he => hc.1.2 e (mem_cons_of_mem _ he))).2
  rw [cost]
  omega

end Distinctions.Fifty
