module

public import Distinctions.Observer.WitnessGasBridge

@[expose] public section

/-!
# Both readings are genuine solutions

Extend the given comparison two dates backwards by the same recurrence.
This defines the startup records without assuming a prior physical run.
Either orientation works on each parity. A shared orientation also passes
every neighboring test, including the first two.
-/
namespace Distinctions.Observer.WitnessGas.Echo.Line

def previous (d : World) (x : Int) := square (d 1 x) (d 0 (x+1)) (d 0 (x-1))

def shift (d : World) : World
  | 0, x => square (d 0 x) (previous d (x+1)) (previous d (x-1))
  | 1, x => previous d x
  | t+2, x => d t x

theorem shifted {d : World} (marks : ∀ t x, WaveAt d t x) (t : Nat) (x : Int) :
    WaveAt (shift d) t x := by
  unfold WaveAt
  match t with
  | 0 => exact (raw_payload _ _).symm
  | 1 => exact (raw_payload _ _).symm
  | t+2 => exact marks t x

def shadow (d : World) (a : Int) (p q : Bool) : World :=
  fun t x => if shade a p q (x+t) then d t x else shift d t x

theorem later (d : World) (a : Int) (p q : Bool) (t : Nat) (x : Int) :
    shadow d a p q (t+2) x = plan d a p q t x := by
  unfold shadow plan shade
  rw [show (x+↑(t+2:Nat)-a)%2 = (x+↑t-a)%2 by omega]
  cases (if (x+↑t-a)%2 = 0 then p else q) <;> rfl

theorem continued {d : World} (marks : ∀ t x, WaveAt d t x) (a : Int) (p q : Bool)
    (t : Nat) (x : Int) : WaveAt (shadow d a p q) t x := by
  unfold WaveAt shadow shade
  rw [show (x+↑(t+2:Nat)-a)%2 = (x+↑t-a)%2 by omega,
    show (x+1+↑(t+1:Nat)-a)%2 = (x+↑t-a)%2 by omega,
    show (x-1+↑(t+1:Nat)-a)%2 = (x+↑t-a)%2 by omega]
  cases (if (x+↑t-a)%2 = 0 then p else q)
  · exact shifted marks t x
  · exact marks t x

def actual (w : World) : History :=
  fun t x => records (w (t+1) (x-1)) (w (t+1) (x+1)) (w t x)

theorem flip_word {d w : World} (t : Nat) (x : Int)
    (wave : WaveAt w t x) (good : w t x = d t x ∨ w (t+2) x = d t x) :
    issued d (actual w) t x = w (t+2) x := by
  let h := kick (actual w t x)
  have e : w (t+2) x = plus (w t x) h := by
    rw [wave]
    have f : ∀ a b : K, plus a b = plus b a := by
      intro a b
      exact Prod.ext (Bool.xor_comm _ _) (Bool.xor_comm _ _)
    unfold square
    rw [f (w (t+1) (x+1))]
    rfl
  rw [e]
  apply passed_wave
  rcases good with p|p
  · exact .inl p
  · right
    exact (private_reversal ..).mpr (by rw [← p,e,raw_payload]; rfl)

theorem exhibit {d : World} (marks : ∀ t x, WaveAt d t x) (a : Int) (p q : Bool) :
    let v := actual (shadow d a p q)
    Runs d v ∧ (∀ t x, Pass d v t x) ∧ issued d v = plan d a p q ∧
      v 0 = prepare d (plan d a p q) := by
  let w := shadow d a p q
  have good (t : Nat) (x : Int) : w t x = d t x ∨ w (t+2) x = d t x := by
    dsimp only [w]
    rw [later]
    unfold shadow plan
    cases shade a p q (x+t)
    · right; rfl
    · left; rfl
  have out (t x) := flip_word t x (continued marks a p q t x) (good t x)
  have pass (t x) : Pass d (actual w) t x := by
    refine ⟨rfl,?_⟩
    rw [out]
    exact good t x
  have run : Runs d (actual w) := by
    intro t
    funext x
    have h := (both d (actual w) (pass t (x-1))).trans (out t (x-1))
    refine Prod.ext (Prod.ext h.symm ?_) (Prod.ext (out t (x+1)).symm ?_)
    · change w (t+1) x = w (t+1) (x-1+1)
      rw [Int.sub_add_cancel]
    · change w (t+1) x = w (t+1) (x+1-1)
      rw [Int.add_sub_cancel]
  have eq : issued d (actual w) = plan d a p q :=
    funext fun t => funext fun x => (out t x).trans (later d a p q t x)
  refine ⟨run,pass,eq,?_⟩
  funext x
  exact four d (actual w) run _ x (fun y _ _ => ⟨pass 2 y, pass 3 y⟩)
    (fun _ _ _ => by rw [eq]; exact ⟨rfl,rfl⟩)

theorem two_forms {d : World} (marks : ∀ t x, WaveAt d t x) (p : Bool) :
    ∃ v, Runs d v ∧ (∀ t x, Pass d v t x ∧ Link d v x t) ∧
      issued d v = answer d p ∧ v 0 = prepare d (answer d p) := by
  obtain ⟨r,h,u,e⟩ := exhibit marks 0 p p
  have a : plan d 0 p p = answer d p := by funext t x; simp [plan,shade]
  rw [a] at u e
  refine ⟨_,r,fun t x => ⟨h t x,?_⟩,u,e⟩
  unfold Link
  rw [u]
  cases p
  · left; rfl
  · right
    simp [actual, records, shadow, shade]

/-- Membership in the set of initial blocks that extend
to a run passing the finite test is equivalent to agreement with one explicit plan. -/
theorem classify {d : World} {a b x : Int} {n : Nat} (hn : 2 ≤ n)
    (h : Regular d a b n) (lo : a ≤ x) (hi : x+1 ≤ b)
    (info : Distinguishes d a x n) (f : Slice) :
    (∃ v, Runs d v ∧ Tested d v a b n ∧ Linked d v x n ∧
        ∀ i, a+5 ≤ i → i+5 ≤ b → v 0 i = f i) ↔
      ∃ p, ∀ i, a+5 ≤ i → i+5 ≤ b → prepare d (answer d p) i = f i := by
  constructor
  · rintro ⟨v,r,t,l,e⟩
    obtain ⟨p,s⟩ := one_choice hn h r t lo hi l info
    exact ⟨p,fun i a b => (s i a b).symm.trans (e i a b)⟩
  · rintro ⟨p,e⟩
    obtain ⟨v,r,t,_,u⟩ := two_forms h.marks p
    exact ⟨v,r,fun _ _ _ _ _ _ _ _ => (t _ _).1,fun _ _ _ => (t _ _).2,
      fun i a b => (congrFun u i).trans (e i a b)⟩

end Distinctions.Observer.WitnessGas.Echo.Line
