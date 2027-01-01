module

public import SharedStreams
public import HitBudget

@[expose] public section

/-!
# Every incorrect date on the open line gives a permutation of mask words

Fix a trial displaced by d ≠ 0. At each step the contrast at the
higher index is a new bit. Its partner is the oldest member of a
queue of length 2 |d|. A queue initially fixed to any word works.
-/
namespace SharedTrial
open SharedStreams

abbrev Word := List Bool

def window (f : Int → Bool) (i : Int) : Nat → Word
  | 0 => []
  | n+1 => f i :: window f (i+1) n

theorem length (f : Int → Bool) (i : Int) (n : Nat) :
    (window f i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [window,ih]

theorem slide (f : Int → Bool) (i : Int) (n : Nat) :
    window f i (n+1) = window f i n ++ [f (i+n)] := by
  induction n generalizing i with
  | zero => simp [window]
  | succ n ih =>
    rw [window,ih,window,List.cons_append]
    rw [show i+1+n=i+((n+1:Nat):Int) by omega]

def encode : Word → Word → Word → Word
  | r::rs,z::zs,x::xs => (x ^^ r ^^ z) :: encode (rs ++ [x]) zs xs
  | _,_,_ => []

def decode : Word → Word → Word → Word
  | r::rs,z::zs,b::bs =>
    let x := b ^^ z ^^ r
    x :: decode (rs ++ [x]) zs bs
  | _,_,_ => []

theorem cancel (x r z : Bool) : ((x ^^ r ^^ z) ^^ z ^^ r) = x := by
  cases x <;> cases r <;> cases z <;> decide

theorem decode_encode {r z x : Word} (live : r ≠ []) (h : z.length = x.length) :
    decode r z (encode r z x) = x := by
  induction x generalizing r z with
  | nil => cases z <;> cases r <;> rfl
  | cons x xs ih =>
    cases r with
    | nil => contradiction
    | cons r rs =>
      cases z with
      | nil => simp at h
      | cons z zs =>
        rw [encode,decode]
        simp only [cancel]
        rw [ih (by simp) (by simpa using h)]

theorem encode_decode {r z b : Word} (live : r ≠ []) (h : z.length = b.length) :
    encode r z (decode r z b) = b := by
  induction b generalizing r z with
  | nil => cases z <;> cases r <;> rfl
  | cons b bs ih =>
    cases r with
    | nil => contradiction
    | cons r rs =>
      cases z with
      | nil => simp at h
      | cons z zs =>
        simp only [decode,encode,cancel]
        rw [ih (by simp) (by simpa using h)]

theorem exact_lengths {r z x : Word} (live : r ≠ []) (h : z.length = x.length) :
    (encode r z x).length = x.length ∧ (decode r z x).length = x.length := by
  induction x generalizing r z with
  | nil => cases z <;> cases r <;> exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases r with
    | nil => contradiction
    | cons r rs =>
      cases z with
      | nil => simp at h
      | cons z zs =>
        have k : zs.length = xs.length := by simpa using h
        simp only [encode,decode,List.length_cons]
        exact ⟨congrArg Nat.succ (ih (r:=rs++[x]) (by simp) k).1,
          congrArg Nat.succ (ih (r:=rs++[x ^^ z ^^ r]) (by simp) k).2⟩


theorem law {v w : Line} {t : Int} (h : At v t w)
    {q : Int} (wrong : q ≠ t) (i : Int) (n : Nat) :
    let a := (q-t).natAbs
    window (trial w q) i n =
      encode (window (A v) (i-a) (a+a))
        (window (Z v) (i-(q-t)) n) (window (A v) (i+a) n) := by
  let a := (q-t).natAbs
  have pos : 0 < a := by unfold a; omega
  change window (trial w q) i n = encode (window (A v) (i-a) (a+a)) _ (window (A v) (i+a) n)
  have e (j : Int) : trial w q j =
      (A v (j+a) ^^ A v (j-a) ^^ Z v (j-(q-t))) := by
    rw [trial_law h]
    have s : (a : Int) = q-t ∨ (a : Int) = -(q-t) := by unfold a; omega
    rcases s with b|b
    · rw [b]
    · rw [b,show j+ -(q-t)=j-(q-t) by omega,show j- -(q-t)=j+(q-t) by omega,
          Bool.xor_comm (A v (j+(q-t)))]
  obtain ⟨l,hl⟩ : ∃ l : Nat, a+a=l+1 := ⟨a+a-1,by omega⟩
  induction n generalizing i with
  | zero => rw [hl]; simp [window,encode]
  | succ n ih =>
    rw [hl,window,window,window,window,encode,e,ih]
    have z : window (A v) (i-a+1) l ++ [A v (i+a)] = window (A v) (i+1-a) (a+a) := by
      rw [hl,slide,show i-a+1=i+1-a by omega,
        show i+1-(a:Int)+l=i+a by omega]
    rw [z,show i-(q-t)+1=i+1-(q-t) by omega,show i+(a:Int)+1=i+1+a by omega]


open HitBudget

/-- The equality holds conditional on the entire initial queue and on
any fixed sequence of offsets. No independence between dates is used. -/
theorem uniform (n : Nat) {r z : Word} (live : r ≠ []) (h : z.length = n)
    (accept : Word → Bool) :
    ((words n).map (encode r z)).countP accept = (words n).countP accept := by
  induction n generalizing r z accept with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero h
    cases r <;> simp [e,words,encode]
  | succ n ih =>
    cases r with
    | nil => contradiction
    | cons r rs =>
      cases z with
      | nil => simp at h
      | cons z zs =>
        have hz : zs.length = n := by simpa using h
        have one (x : Bool) :
            (((words n).map (x :: ·)).map (encode (r::rs) (z::zs))).countP accept =
              ((words n).map ((x ^^ r ^^ z) :: ·)).countP accept := by
          have p := ih (r:=rs++[x]) (by simp) hz
            (accept ∘ ((x ^^ r ^^ z) :: ·))
          simp only [List.countP_map,Function.comp_def,encode] at p ⊢
          exact p
        rw [words,List.map_append,List.countP_append,List.countP_append,one,one]
        cases r <;> cases z <;> first | rfl | exact Nat.add_comm _ _

theorem exact_error_count {v : Line} {q t : Int} (wrong : q ≠ t) (i : Int)
    (n : Nat) (accept : Word → Bool) :
    let a := (q-t).natAbs
    let r := window (A v) (i-a) (a+a)
    let z := window (Z v) (i-(q-t)) n
    ((words n).map (encode r z)).countP accept = (words n).countP accept := by
  apply uniform n _ (length _ _ _)
  intro e
  have k := congrArg List.length e
  rw [length,List.length_nil] at k
  omega

end SharedTrial
