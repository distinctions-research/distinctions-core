module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# When must the encoder use memory?

A date has a writer and a reader. The writer puts a pair of bits on
the two exposed sites. The reader sees the resulting pair and the
private state. A single hidden law fixes the replacement bit for
every date, but the site and input may change adversarially.

We count variation over *reachable* private states. The lower bounds
allow any state type and any table of public words. The constructions
use three memory states and an external clock. This is a classical
reset model. For the quantum optimum see
`LearnerBlocks.minimum` in `LearnerOptimal`.
-/

namespace Distinctions.Observer.Scheduled

abbrev Word := Bool × Bool

inductive Fault
  | clean | left | right
  deriving DecidableEq

def expose (b : Bool) (w : Word) : Fault → Word
  | .clean => w
  | .left => (b,w.2)
  | .right => (w.1,b)

structure Day (S : Type) where
  write : S → Bool → Word
  read : S → Word → Bool × S

variable {S : Type}

abbrev Job := Bool × Fault

def result (d : Day S) (b : Bool) (s : S) (u : Job) :=
  d.read s (expose b (d.write s u.1) u.2)

def loss (d : Day S) (b : Bool) (s : S) (u : Job) : ℕ :=
  if (result d b s u).1 = u.1 then 0 else 1

/-- Every input and every single-site exposure must fit the remaining budget. -/
def Safe (b : Bool) : List (Day S) → S → ℕ → Prop
  | [], _, _ => True
  | d :: ds, s, m => ∀ u, loss d b s u ≤ m ∧
      Safe b ds (result d b s u).2 (m - loss d b s u)

abbrev Reach (S : Type) := Bool → Set S

def start (s : S) : Reach S := fun _ => {s}

def after (d : Day S) (R : Reach S) : Reach S :=
  fun b => {t | ∃ s ∈ R b, ∃ u, (result d b s u).2 = t}

def present (R : Reach S) (s : S) := ∃ b, s ∈ R b

def fixed (d : Day S) (R : Reach S) :=
  ∀ s t, present R s → present R t → d.write s = d.write t

/-- The response to a specified input and exposure is independent of
the entering history. The successor state may still depend on it. -/
def rigid (d : Day S) (R : Reach S) :=
  ∀ s t, present R s → present R t →
    ∀ b u, (result d b s u).1 = (result d b t u).1

def matched (w : Bool → Word) := w true = (true,true) ∧ w false = (false,false) ∨
  w true = (false,false) ∧ w false = (true,true)

def paired (d : Day S) (R : Reach S) :=
  fixed d R ∧ ∃ s, present R s ∧ matched (d.write s)

open Classical in
noncomputable def count (p : Day S → Reach S → Prop) : Reach S → List (Day S) → ℕ
  | _, [] => 0
  | R, d :: ds => (if p d R then 1 else 0) + count p (after d R) ds

/-- The number of dates with history-dependent public words. -/
noncomputable def adaptive (s : S) (ds : List (Day S)) : ℕ :=
  ds.length - count fixed (start s) ds

private theorem one_loss (d : Day S) (b : Bool) (s : S) (u : Job) :
    loss d b s u ≤ 1 := by unfold loss; split <;> decide

private theorem collision (w : Bool → Word) (b : Bool) (h : ¬ matched w) :
    ∃ f g, expose b (w false) f = expose b (w true) g := by
  unfold matched at h
  generalize w false = u at *
  generalize w true = v at *
  obtain ⟨a,c⟩ := u
  obtain ⟨x,y⟩ := v
  cases b <;> cases a <;> cases c <;> cases x <;> cases y <;>
    first | exact ⟨.left,.left,rfl⟩ | exact ⟨.right,.right,rfl⟩ |
      exact ⟨.left,.right,rfl⟩ | exact ⟨.right,.left,rfl⟩ | exact (h (by decide)).elim

private theorem forced (d : Day S) (b : Bool) (s : S) (h : ¬ matched (d.write s)) :
    ∃ u, loss d b s u = 1 := by
  obtain ⟨f,g,he⟩ := collision _ b h
  cases e : (d.read s (expose b (d.write s true) g)).1
  · exact ⟨(true,g), by simp [loss,result,e]⟩
  · exact ⟨(false,f), by simp [loss,result,he,e]⟩

private theorem split_pair (d : Day S) (s : S) (h : matched (d.write s)) :
    ∃ u v, (result d false s u).2 = (result d true s v).2 ∧
      loss d false s u + loss d true s v = 1 := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · refine ⟨(true,.left),(false,.right),?_⟩
    cases he : (d.read s (false,true)).1 <;> simp [loss,result,expose,a,b,he]
  · refine ⟨(false,.left),(true,.right),?_⟩
    cases he : (d.read s (false,true)).1 <;> simp [loss,result,expose,a,b,he]

private theorem advance {R : Reach S} {b : Bool} {s : S} (h : s ∈ R b)
    (d : Day S) (u : Job) : (result d b s u).2 ∈ after d R b :=
  ⟨s,h,u,rfl⟩

private theorem unpaired_bound {b : Bool} {ds : List (Day S)} {R : Reach S}
    {s : S} {m : ℕ} (hs : s ∈ R b) (h : Safe b ds s m) :
    count fixed R ds ≤ m + count paired R ds := by
  classical
  induction ds generalizing R s m with
  | nil => simp [count]
  | cons d ds ih =>
    obtain ⟨u,hu⟩ : ∃ u, fixed d R → ¬paired d R → loss d b s u = 1 := by
      by_cases hc : matched (d.write s)
      · exact ⟨(false,.clean), fun hf hp => (hp ⟨hf,s,⟨b,hs⟩,hc⟩).elim⟩
      obtain ⟨u,hu⟩ := forced d b s hc
      exact ⟨u,fun _ _ => hu⟩
    obtain ⟨hl,hr⟩ := h u
    have ht := ih (advance hs d u) hr
    simp only [count]
    split
    · rename_i hf
      split
      · omega
      · rename_i hp
        have := hu hf hp
        omega
    · split <;> omega

private theorem paired_bound {ds : List (Day S)} {R : Reach S}
    {s : S} {m n : ℕ} (hs : s ∈ R false) (ht : s ∈ R true)
    (h : Safe false ds s m) (k : Safe true ds s n) :
    count paired R ds ≤ m + n := by
  classical
  induction ds generalizing R s m n with
  | nil => simp [count]
  | cons d ds ih =>
    obtain ⟨u,v,he,hl⟩ : ∃ u v, (result d false s u).2 = (result d true s v).2 ∧
        (paired d R → loss d false s u + loss d true s v = 1) := by
      by_cases hp : paired d R
      · obtain ⟨hf,t,ht',hm⟩ := hp
        rw [hf t s ht' ⟨false,hs⟩] at hm
        obtain ⟨u,v,he,hl⟩ := split_pair d s hm
        exact ⟨u,v,he,fun _ => hl⟩
      exact ⟨(false,.clean),(false,.clean),rfl,fun p => (hp p).elim⟩
    obtain ⟨hm,h'⟩ := h u
    obtain ⟨hn,k'⟩ := k v
    have hsu := advance hs d u
    rw [he] at h' hsu
    have hb := ih hsu (advance ht d v) h' k'
    simp only [count]
    split
    · rename_i hp
      have := hl hp
      omega
    · omega

/-- Each scheduled date falls under one of two adversaries. A fixed
law can force a mistake on every unmatched date. Two paths can split
a mistake on every matched date and keep a common successor. -/
theorem lower {ds : List (Day S)} {s : S} {m : ℕ} (h : ∀ b, Safe b ds s m) :
    count fixed (start s) ds ≤ 3*m ∧ ds.length - 3*m ≤ adaptive s ds := by
  have h₀ : s ∈ start s false := rfl
  have h₁ : s ∈ start s true := rfl
  have ha := unpaired_bound h₀ (h false)
  have hb := paired_bound h₀ h₁ (h false) (h true)
  unfold adaptive
  omega

private theorem rigid_bound {ds : List (Day S)} {R : Reach S} {s t : S} {m n : ℕ}
    (hs : s ∈ R false) (ht : t ∈ R true) (h : Safe false ds s m) (k : Safe true ds t n) :
    count rigid R ds ≤ m + n := by
  classical
  induction ds generalizing R s t m n with
  | nil => simp [count]
  | cons d ds ih =>
    obtain ⟨u,v,hu⟩ : ∃ u v, rigid d R → 1 ≤ loss d false s u + loss d true t v := by
      by_cases hc : matched (d.write s)
      · obtain ⟨u,v,_,he⟩ := split_pair d s hc
        refine ⟨u,v,fun hf => ?_⟩
        unfold loss at he ⊢
        rw [hf t s ⟨true,ht⟩ ⟨false,hs⟩ true v]
        exact he.ge
      obtain ⟨u,hu⟩ := forced d false s hc
      exact ⟨u,(false,.clean),by intro; omega⟩
    obtain ⟨hm,h'⟩ := h u
    obtain ⟨hn,k'⟩ := k v
    have hb := ih (advance hs d u) (advance ht d v) h' k'
    simp only [count]
    split
    · rename_i hp
      have := hu hp
      omega
    · omega

theorem service_lower {ds : List (Day S)} {s : S} {m : ℕ}
    (h : ∀ b, Safe b ds s m) : count rigid (start s) ds ≤ 2*m := by
  have he := rigid_bound (R := start s) (s := s) (t := s) rfl rfl (h false) (h true)
  omega

/-! ## A clock and three memory states -/

abbrev Memory := Option Bool

def probe : Day Memory where
  write _ x := (x,!x)
  read s w := if w.1 = w.2 then (w.1,some w.1) else (w.1,s)

def repair (g : Bool) (w : Word) : Bool := if w.1 = w.2 then w.1 else !g

/-- A scheduled matched code. Use the stored law when there is one. -/
def guess (g : Bool) : Day Memory where
  write _ x := (x,x)
  read s w := (repair (s.getD g) w,s)

def learn : Day Memory where
  write s := if s.isSome then (guess false).write s else probe.write s
  read s := if s.isSome then (guess false).read s else probe.read s

/-- Pure clock control with no private information. -/
def clock (g : Bool) : Day Unit where
  write _ x := (x,x)
  read _ w := (repair g w,())

private def stable (d : Day S) (b : Bool) (s : S) (k : ℕ) :=
  ∀ u, (result d b s u).2 = s ∧ loss d b s u ≤ k

/-- A block that leaves the state unchanged spends at most k mistakes per job. -/
private theorem block {d : Day S} {b : Bool} {s : S} {k m : ℕ} {ds : List (Day S)}
    (hs : stable d b s k) (r : ℕ) (hc : r*k ≤ m)
    (h : ∀ n, m-r*k ≤ n → Safe b ds s n) :
    Safe b (List.replicate r d ++ ds) s m := by
  induction r generalizing m with
  | zero => simpa using h m (by simp)
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append]
    intro u
    obtain ⟨he,hl⟩ := hs u
    rw [he]
    rw [Nat.succ_mul] at h hc
    exact ⟨by omega, ih (by omega) (fun n hn => h _ (by omega))⟩

private theorem learned (g b : Bool) : stable (guess g) b (some b) 0 := by
  rintro ⟨x,f⟩
  cases g <;> cases b <;> cases x <;> cases f <;> decide

private theorem known (b : Bool) : stable learn b (some b) 0 := learned false b

private theorem remember (b : Bool) : stable probe b (some b) 1 := by
  rintro ⟨x,f⟩
  cases b <;> cases x <;> cases f <;> decide

private theorem discovery (b : Bool) (u : Job) :
    (result probe b none u).2 = some b ∨
    (result probe b none u).2 = none ∧ loss probe b none u = 0 := by
  obtain ⟨x,f⟩ := u
  cases b <;> cases x <;> cases f <;> decide

private theorem initial (g b : Bool) : stable (guess g) b none (if g = b then 0 else 1) := by
  rintro ⟨x,f⟩
  cases g <;> cases b <;> cases x <;> cases f <;> decide

private theorem clocked (g b : Bool) : stable (clock g) b () (if g = b then 0 else 1) := by
  rintro ⟨x,f⟩
  cases g <;> cases b <;> cases x <;> cases f <;> decide

def suffix (g : Bool → Day S) (p q : ℕ) :=
  List.replicate p (g false) ++ List.replicate q (g true)

private theorem split_guesses {b : Bool} {s : S} {g : Bool → Day S} {p q m : ℕ}
    (hs : ∀ t, stable (g t) b s (if t = b then 0 else 1)) (hp : p ≤ m) (hq : q ≤ m) :
    Safe b (suffix g p q) s m := by
  unfold suffix
  apply block (hs false)
  · split <;> simp_all
  intro n hn
  rw [← List.append_nil (List.replicate _ _)]
  apply block (hs true)
  · cases b <;> simp at *
    omega
  · exact fun _ _ => trivial

private theorem known_suffix (b : Bool) (a p q n : ℕ) :
    Safe b (List.replicate a learn ++ suffix guess p q) (some b) n := by
  apply block (known b) _ (by simp)
  intro k _
  unfold suffix
  apply block (learned false b) _ (by simp)
  intro l _
  rw [← List.append_nil (List.replicate _ _)]
  exact block (learned true b) _ (by simp) (fun _ _ => trivial)

/-- Entering unresolved means no error has been spent. One discovery
can be paid for, and from then on all the learned repairs are exact. -/
private theorem unresolved {b : Bool} {p q m : ℕ} (a : ℕ) (hm : 0 < m)
    (hp : p ≤ m) (hq : q ≤ m) :
    Safe b (List.replicate a learn ++ suffix guess p q) none m := by
  induction a with
  | zero => exact split_guesses (fun t => initial t b) hp hq
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append]
    intro u
    have hl := one_loss probe b none u
    change loss probe b none u ≤ m ∧
      Safe b _ (result probe b none u).2 (m - loss probe b none u)
    refine ⟨by omega, ?_⟩
    rcases discovery b u with he | ⟨he,hz⟩
    · rw [he]
      exact known_suffix _ _ _ _ _
    · rw [he,hz,Nat.sub_zero]
      exact ih

def plan (r a p q : ℕ) :=
  List.replicate r probe ++ (List.replicate a learn ++ suffix guess p q)

theorem plan_safe (b : Bool) {r a p q m : ℕ} (hm : 0 < m)
    (hr : r ≤ m) (hp : p ≤ m) (hq : q ≤ m) : Safe b (plan r a p q) none m := by
  unfold plan
  induction r with
  | zero => exact unresolved _ hm hp hq
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append]
    intro u
    have hl := one_loss probe b none u
    refine ⟨by omega, ?_⟩
    rcases discovery b u with he | ⟨he,hz⟩
    · rw [he]
      exact block (remember b) _ (by omega) (fun _ _ => known_suffix _ _ _ _ _)
    · rw [he,hz,Nat.sub_zero]
      exact ih (by omega)

/-- A block of fixed dates contributes its full length. We also use
k = 0 to pass through the learning block without counting it. -/
private theorem count_block (P : Day S → Reach S → Prop)
    (d : Day S) (ds : List (Day S)) (r k j : ℕ) (hd : ∀ R, k = 1 → P d R)
    (hk : k ≤ 1) (ht : ∀ R, j ≤ count P R ds) :
    ∀ R, r*k+j ≤ count P R (List.replicate r d ++ ds) := by
  classical
  induction r with
  | zero => simpa using ht
  | succ r ih =>
    intro R
    rw [List.replicate_succ, List.cons_append, count, Nat.succ_mul]
    have h := ih (after d R)
    split
    · omega
    · rename_i he
      have := mt (hd R) he
      omega

private theorem count_suffix (P : Day S → Reach S → Prop)
    (g : Bool → Day S) (p q : ℕ) (hg : ∀ t R, P (g t) R) :
    ∀ R, p+q ≤ count P R (suffix g p q) := by
  unfold suffix
  have h := count_block P (g true) [] q 1 0
    (fun R _ => hg _ R) le_rfl (fun _ => Nat.zero_le _)
  simpa using count_block P (g false) (List.replicate q (g true)) p 1 q
    (fun R _ => hg _ R) le_rfl (by simpa using h)

private theorem plan_count (r a p q : ℕ) : adaptive none (plan r a p q) ≤ a := by
  have ht := count_suffix fixed guess p q (fun _ _ _ _ _ _ => rfl)
  have hl := count_block fixed learn _ a 0 (p+q)
    (fun _ h => by contradiction) (by decide) ht
  have hf := count_block fixed probe _ r 1 (a*0+(p+q))
    (fun _ _ _ _ _ _ => rfl) le_rfl hl (start none)
  unfold adaptive plan
  simp only [List.length_append, List.length_replicate, suffix] at *
  omega

/-- The first block is truncated at m. The last two blocks get at most
m dates each. All excess dates belong to the learning block. -/
def policy (N m : ℕ) : List (Day Memory) :=
  plan (min N m) (N - 3*m) (min (N-m) m) (min (N-2*m) m)

/-- On every clean job the reader returns the input and leaves the
private state unchanged, even after an arbitrary sequence of faults. -/
def Clean (ds : List (Day S)) := ∀ d ∈ ds, ∀ b s x, result d b s (x,.clean) = (x,s)

theorem policy_clean (N m : ℕ) : Clean (policy N m) := by
  intro d hd b s x
  have pin : d = probe ∨ d = learn ∨ d = guess false ∨ d = guess true := by
    simp only [policy,plan,suffix,List.mem_append,List.mem_replicate] at hd
    rcases hd with ⟨_,he⟩ | ⟨_,he⟩ | ⟨_,he⟩ | ⟨_,he⟩ <;> simp [he]
  rcases pin with rfl | rfl | rfl | rfl <;> cases s <;> cases x <;> rfl

theorem optimal (N m : ℕ) (hm : 0 < m) :
    (policy N m).length = N ∧ (∀ b, Safe b (policy N m) none m) ∧
    adaptive none (policy N m) = N - 3*m := by
  have hl : (policy N m).length = N := by simp [policy,plan,suffix]; omega
  have hs : ∀ b, Safe b (policy N m) none m :=
    fun b => plan_safe b hm (min_le_right ..) (min_le_right ..) (min_le_right ..)
  refine ⟨hl,hs,le_antisymm (plan_count ..) ?_⟩
  simpa only [hl] using (lower hs).2

/-- The minimum ranges over arbitrary private state types and all
deterministic date tables. Three private states attain it. -/
theorem minimum (N m : ℕ) (hm : 0 < m) :
    IsLeast {k : ℕ | ∃ (T : Type) (s : T) (ds : List (Day T)),
      ds.length = N ∧ (∀ b, Safe b ds s m) ∧ adaptive s ds = k} (N - 3*m) := by
  refine ⟨⟨Memory,none,policy N m,optimal N m hm⟩,?_⟩
  rintro k ⟨T,s,ds,hl,hs,rfl⟩
  simpa only [hl] using (lower hs).2

/-- A clock may choose the encoding on every date exactly up to 3m.
The decoder may depend on the private history. -/
theorem scheduled_threshold (N m : ℕ) (hm : 0 < m) :
    (∃ (T : Type) (s : T) (ds : List (Day T)),
      ds.length = N ∧ Clean ds ∧ (∀ b, Safe b ds s m) ∧ adaptive s ds = 0) ↔ N ≤ 3*m := by
  constructor
  · rintro ⟨T,s,ds,hl,_,hs,he⟩
    have := (lower hs).2
    omega
  intro hn
  obtain ⟨hl,hs,he⟩ := optimal N m hm
  exact ⟨Memory,none,policy N m,hl,policy_clean N m,hs,he.trans (Nat.sub_eq_zero_of_le hn)⟩

theorem clock_clean (p q : ℕ) : Clean (suffix clock p q) := by
  intro d hd b s x
  simp only [suffix,List.mem_append,List.mem_replicate] at hd
  rcases hd with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases s <;> cases x <;> rfl

/-- The smaller threshold for a history-independent response. -/
theorem clock_threshold (N m : ℕ) :
    (∃ (T : Type) (s : T) (ds : List (Day T)),
      ds.length = N ∧ Clean ds ∧ (∀ b, Safe b ds s m) ∧ count rigid (start s) ds = N) ↔ N ≤ 2*m := by
  constructor
  · rintro ⟨T,s,ds,_,_,hs,hc⟩
    exact hc ▸ service_lower hs
  intro hn
  let p := min N m
  let q := N - m
  have he : p + q = N := by unfold p q; omega
  refine ⟨Unit,(),suffix clock p q,by simpa [suffix] using he,clock_clean p q,?_,?_⟩
  · exact fun b => split_guesses (fun t => clocked t b) (min_le_right ..) (by unfold q; omega)
  have h₁ := count_suffix rigid clock p q
    (fun _ _ _ _ _ _ _ _ => rfl) (start ())
  have h₂ (ds : List (Day Unit)) (R : Reach Unit) : count rigid R ds ≤ ds.length := by
    classical
    induction ds generalizing R with
    | nil => simp [count]
    | cons d ds ih =>
      have := ih (after d R)
      rw [count,List.length_cons]
      split <;> omega
  have h₃ := h₂ (suffix clock p q) (start ())
  rw [show (suffix clock p q).length = N by simpa [suffix] using he] at h₃
  omega

end Distinctions.Observer.Scheduled
