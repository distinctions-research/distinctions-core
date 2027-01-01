module

public import VacancyBoard

@[expose] public section

/-!
# The entire matching component is one cycle

The board supplies both the moving claimant and the empty receiver.
The proof works for all signed path coordinates, including the wrap.
-/
namespace Vacancy

theorem start (n i : Int) (hn : 3 ≤ n) (hi : Slot n i) :
    state n 0 i=i := by
  by_cases h : i=0
  · subst i; rw [hole n 0 hn]; simp
  · rw [state,simple hi]
    simp [height,h,show ¬ n ≤ i by omega,Int.emod_eq_of_lt hi.1 hi.2]

theorem at_coord {n k s r : Int} (hn : 3 ≤ n) (hr : Part n r)
    (eq : k=(n-1)*s+r) : state n k = board n s r := by
  have e := (Int.ediv_emod_unique (show 0<n-1 by omega)).mpr
    (show r+(n-1)*s=k ∧ 0 ≤ r ∧ r<n-1 from ⟨by omega,hr⟩)
  rw [state,e.1,e.2]

theorem orbit (n k l : Int) (hn : 3 ≤ n) :
    state n k = state n l ↔ k % (n*(n-1)) = l % (n*(n-1)) := by
  have a := Int.mul_ediv_add_emod k (n-1)
  have b := Int.mul_ediv_add_emod l (n-1)
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.dvd_iff_emod_eq_zero]
  constructor
  · intro h
    obtain ⟨e,r⟩ := (recover hn (part n k hn) (part n l hn)).mp h
    have d := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e)
    obtain ⟨q,hq⟩ := d
    refine ⟨q,?_⟩
    rw [Int.mul_comm n (n-1),Int.mul_assoc,← hq,Int.mul_sub]
    omega
  · rintro ⟨q,hq⟩
    rw [Int.mul_comm n (n-1),Int.mul_assoc] at hq
    have e : state n k = board n (l/(n-1)+n*q) (l%(n-1)) :=
      at_coord hn (part n l hn) (by rw [Int.mul_add];omega)
    rw [e,state,(recover hn (part n l hn) (part n l hn))]
    exact ⟨Int.add_mul_emod_self_left _ _ _,rfl⟩

theorem period (n k t : Int) (hn : 3 ≤ n) :
    state n (k+t)=state n k ↔ n*(n-1) ∣ t := by
  rw [orbit n (k+t) k hn,Int.emod_eq_emod_iff_emod_sub_eq_zero,
    show k+t-k=t by omega,Int.dvd_iff_emod_eq_zero]

def step (n d : Int) (f : Board) : Board := fun i =>
  if i=0 then (f 0 - d)%n
  else if f i = (f 0 - d)%n then f 0 else f i

def mover (n k : Int) : Int := n - k%(n-1) - 1

theorem advances (n k : Int) (hn : 3 ≤ n) :
    state n (k+1) 0 = (state n k 0 - 1)%n := by
  rw [hole n (k+1) hn,hole n k hn,← Int.add_neg_eq_sub,Int.emod_add_emod,
    show -k + -1= -(k+1) by omega]


/-- At each transition the moved claimant has the old vacancy as
its new receiver. All other claimants keep their receivers. -/
theorem transfer (n k : Int) (hn : 3 ≤ n) :
    let i := mover n k
    0 < i ∧ i < n ∧ state n k i = state n (k+1) 0 ∧
    state n (k+1) i = state n k 0 ∧
    ∀ j, j ≠ 0 → j ≠ i → state n (k+1) j = state n k j := by
  let r := k%(n-1)
  let s := k/(n-1)
  have hr : Part n r := part n k hn
  have e : (n-1)*s+r=k := Int.mul_ediv_add_emod k (n-1)
  let i := n-r-1
  have hi : Slot n i := ⟨by omega,by omega⟩
  have h0 : Slot n 0 := ⟨by omega,by omega⟩
  have pre : state n k i = state n (k+1) 0 := by
    rw [advances n k hn, state, simple hi, simple h0,show ∀ a : Int, a % n - 1 = a%n + (-1) by intro a;omega,Int.emod_add_emod]
    congr 1
    change s + height n r i = s + height n r 0 + -1
    unfold height
    repeat' first | omega | split
  refine ⟨by change 0<i; omega,hi.2,pre,?_⟩
  have curr : state n k = board n s r := rfl
  change state n (k+1) i = state n k 0 ∧
    ∀ j, j ≠ 0 → j ≠ i → state n (k+1) j = state n k j
  rw [curr]
  by_cases carry : r+1 = n-1
  · have a := at_coord (n:=n) (k:=k+1) (s:=s+1) (r:=0) hn
      ⟨by omega,by omega⟩ (by rw [Int.mul_add,Int.mul_one]; omega)
    rw [a,simple hi,simple h0]
    constructor
    · congr 1
      unfold height
      repeat' first | omega | split
    · intro j j0 ji
      unfold board
      split
      · congr 1
        unfold height
        repeat' first | omega | split
      · rfl
  · have a := at_coord (n:=n) (k:=k+1) (s:=s) (r:=r+1) hn
      ⟨by omega,by omega⟩ (by omega)
    rw [a,simple hi,simple h0]
    constructor
    · congr 1
      unfold height
      repeat' first | omega | split
    · intro j j0 ji
      unfold board
      split
      · congr 1
        unfold height
        repeat' first | omega | split
      · rfl

theorem changed (n k : Int) (hn : 3 ≤ n) :
    ∃ i, 0 < i ∧ i < n ∧ state n k i = state n (k+1) 0 ∧
    state n (k+1) i = state n k 0 ∧
    ∀ j, j ≠ 0 → j ≠ i → state n (k+1) j = state n k j :=
  ⟨_,transfer n k hn⟩

theorem receiver_unique {n k i j : Int} (hn : 3 ≤ n) (hi : Slot n i)
    (h : state n k j = state n k i) : j=i := by
  have f := is_matching n k hn
  by_cases hj : Slot n j
  · exact f.2.1 j i hj hi h
  · have p := f.1 i hi
    have q : state n k j = -1 := ite_eq_right hj
    omega

theorem forward (n k : Int) (hn : 3 ≤ n) :
    step n 1 (state n k) = state n (k+1) := by
  obtain ⟨i,p,q,a,b,c⟩ := changed n k hn
  funext j
  unfold step
  rw [← advances n k hn]
  split
  · subst j; rfl
  · rename_i j0
    rw [← a]
    split
    · rename_i h
      have e := receiver_unique hn ⟨by omega,q⟩ h
      rw [e,b]
    · rename_i h
      exact (c j j0 (fun e => h (congrArg _ e))).symm

theorem retreats (n k : Int) (hn : 3 ≤ n) :
    state n k 0 = (state n (k+1) 0 - (-1))%n := by
  rw [hole n (k+1) hn,hole n k hn,← Int.add_neg_eq_sub,Int.emod_add_emod,
    show -(k+1) + - -1 = -k by omega]

theorem inverse (n k : Int) (hn : 3 ≤ n) :
    step n (-1) (state n (k+1)) = state n k := by
  obtain ⟨i,p,q,a,b,c⟩ := changed n k hn
  funext j
  unfold step
  rw [← retreats n k hn]
  split
  · subst j; rfl
  · rename_i j0
    rw [← b]
    split
    · rename_i h
      have e := receiver_unique hn ⟨by omega,q⟩ h
      rw [e,a]
    · rename_i h
      exact c j j0 (fun e => h (congrArg _ e))

theorem backward (n k : Int) (hn : 3 ≤ n) :
    step n (-1) (state n k) = state n (k-1) := by
  simpa only [Int.sub_add_cancel] using inverse n (k-1) hn


/-- Only one named claimant and one empty place suffice as diagnostic
data to recover the whole winding, provided both positions are known. -/
def decode (n : Int) (f : Board) :=
  (n-1)*((f 1 - 1)%n)+((f 1 - 1 - f 0)%n)

theorem decode_exact (n k : Int) (hn : 3 ≤ n) :
    decode n (state n k) = k % (n*(n-1)) := by
  let s := k/(n-1)
  let r := k%(n-1)
  have e : state n k = board n s r := rfl
  have hr : Part n r := part n k hn
  have d : (n-1)*s+r=k := Int.mul_ediv_add_emod _ _
  have a : (state n k 1-1)%n = s%n := by
    rw [e,first hr,show (s+1)%n-1=(s+1)%n + (-1) by omega,Int.emod_add_emod,
      show s+1 + (-1)=s by omega]
  have q : (state n k 1-1-state n k 0)%n = r := by
    have t := translate a (-state n k 0)
    rw [Int.add_neg_eq_sub,Int.add_neg_eq_sub] at t
    rw [t,e,vacant hn,Int.sub_emod,Int.emod_emod,← Int.sub_emod,
      show s-(s-r)=r by omega,Int.emod_eq_of_lt hr.1 (by omega)]
  have lo := Int.emod_nonneg s (show n≠0 by omega)
  have hi := Int.emod_lt_of_pos s (show n>0 by omega)
  have le := Int.mul_le_mul_of_nonneg_left (show s%n ≤ n-1 by omega) (show 0≤n-1 by omega)
  have pos := Int.mul_nonneg (show 0≤n-1 by omega) lo
  have bound : (n-1)*(s%n)+r<n*(n-1) := by
    rw [Int.mul_comm n]
    rw [Int.mul_sub,Int.mul_one] at le
    omega
  have z := at_coord (s:=s%n) (k:=(n-1)*(s%n)+r) hn hr rfl
  have w : state n ((n-1)*(s%n)+r) = state n k := by
    rw [z,e,recover hn hr hr]
    exact ⟨Int.emod_emod _ _,rfl⟩
  rw [decode,a,q,← (orbit _ _ _ hn).mp w,Int.emod_eq_of_lt (by omega) bound]

inductive Reach (n : Int) : Board → Prop where
  | begin : Reach n (state n 0)
  | plus {f} : Reach n f → Reach n (step n 1 f)
  | minus {f} : Reach n f → Reach n (step n (-1) f)

theorem natural (n : Int) (hn : 3 ≤ n) (k : Nat) : Reach n (state n k) := by
  induction k with
  | zero => exact .begin
  | succ k ih => rw [Int.natCast_succ,← forward n _ hn]; exact .plus ih

theorem all_dates (n k : Int) (hn : 3 ≤ n) : Reach n (state n k) := by
  have h : 0 ≤ k%(n*(n-1)) :=
    Int.emod_nonneg k (Int.ne_of_gt (Int.mul_pos (by omega) (by omega)))
  have t := natural n hn (k%(n*(n-1))).toNat
  rw [Int.toNat_of_nonneg h] at t
  have e := (orbit n (k%(n*(n-1))) k hn).mpr (Int.emod_emod _ _)
  exact e ▸ t

theorem only_dates (n : Int) (hn : 3 ≤ n) (f : Board) (hf : Reach n f) :
    ∃ k, f=state n k := by
  induction hf with
  | begin => exact ⟨0,rfl⟩
  | plus _ ih =>
    obtain ⟨k,rfl⟩ := ih
    exact ⟨k+1,forward n k hn⟩
  | minus _ ih =>
    obtain ⟨k,rfl⟩ := ih
    exact ⟨k-1,backward n k hn⟩

theorem encode_decode (n : Int) (hn : 3 ≤ n) (f : Board) (hf : Reach n f) :
    state n (decode n f)=f := by
  obtain ⟨k,rfl⟩ := only_dates n hn f hf
  rw [decode_exact n k hn,orbit n _ _ hn,Int.emod_emod]

end Vacancy
