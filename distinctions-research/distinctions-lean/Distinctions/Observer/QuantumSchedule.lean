module

public import Distinctions.Observer.QuantumDate

@[expose] public section

/-!
# The cost of a calendar for two orthogonal qubit reset laws

We count only dates when some computational-basis outcome after the write
can disappear across public prefixes of positive probability. This can
undercount changes in the reduced state. The lower bound still holds.
A public prefix includes input letters, exposed sites and issued answers.
It never includes the Kraus index removed by a reset.
-/

noncomputable section
namespace Distinctions.Observer.QuantumSchedule

open QuantumDate PerfectVisit

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

abbrev History (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  Bool → Set (Support H)

def start (s : Support H) : History H := fun _ => {s}

def advance (d : Day H K) (R : History H) : History H :=
  fun b => {t | t ≠ ⊥ ∧ ∃ s ∈ R b, ∃ x e y, t = nextState d b s x e y}

def present (R : History H) (s : Support H) : Prop := ∃ b, s ∈ R b

def Fixed (d : Day H K) (R : History H) : Prop :=
  ∀ s t, present R s → present R t → ∀ x p, Shows d s x p ↔ Shows d t x p

def Matched (d : Day H K) (R : History H) : Prop :=
  ∃ a, ∀ s, present R s → Oriented d s a

/-- Even constancy of the single yes/no question "can a mistake occur
on some input and exposure?" for each law is restrictive. -/
def Rigid (d : Day H K) (R : History H) : Prop :=
  ∀ b s t, s ∈ R b → t ∈ R b → (Fails d b s ↔ Fails d b t)

open Classical in
def count (p : Day H K → History H → Prop) : History H → List (Day H K) → ℕ
  | _, [] => 0
  | R, d :: ds => (if p d R then 1 else 0) + count p (advance d R) ds

def cost (x y : Bool) : ℕ := if x = y then 0 else 1

/-- Demand erasure on every conditional support and debit only an
issued wrong answer. No fidelity threshold or probability cutoff. -/
def Safe (b : Bool) : List (Day H K) → Support H → ℕ → Prop
  | [], _, _ => True
  | d :: ds, s, m => Valid d s ∧ ∀ x e y, Possible d b s x e y →
      cost x y ≤ m ∧ Safe b ds (nextState d b s x e y) (m - cost x y)

variable {d : Day H K} {s : Support H} {R : History H} {b : Bool}

private theorem reaches {x y : Bool} {e : Exposure} (hs : s ∈ R b)
    (h : Possible d b s x e y) : nextState d b s x e y ∈ advance d R b :=
  ⟨h,s,hs,x,e,y,rfl⟩

private theorem classify (hf : Fixed d R) (hs : s ≠ ⊥) (hm : s ∈ R b)
    (hv : Valid d s) (hn : ¬ Fails d b s) : Matched d R := by
  obtain ⟨a,ha⟩ := common hs hv hn
  refine ⟨a, ?_⟩
  intro t ht v hh
  constructor
  · intro p hp
    by_contra h
    obtain ⟨w,hw,hne⟩ := (hf t s ht ⟨b,hm⟩ false p).mp ⟨v,hh,h⟩
    exact hne ((ha w hw).1 p hp)
  · intro p hp
    by_contra h
    obtain ⟨w,hw,hne⟩ := (hf t s ht ⟨b,hm⟩ true p).mp ⟨v,hh,h⟩
    exact hne ((ha w hw).2 p hp)

private theorem unpaired {ds : List (Day H K)} {m : ℕ}
    (hs : s ≠ ⊥) (hm : s ∈ R b) (h : Safe b ds s m) :
    count Fixed R ds ≤ m + count Matched R ds := by
  classical
  induction ds generalizing R s m with
  | nil => simp [count]
  | cons d ds ih =>
    obtain ⟨hv,h⟩ := h
    obtain ⟨x,e,y,hy,ha⟩ : ∃ x e y, Possible d b s x e y ∧
        (Fixed d R → ¬ Matched d R → cost x y = 1) := by
      by_cases hw : Fails d b s
      · obtain ⟨x,e,he⟩ := hw
        exact ⟨x,e,!x,he,fun _ _ => by cases x <;> rfl⟩
      obtain ⟨y,hy⟩ := some_clean hv hs b false
      exact ⟨false,.clean,y,hy,fun hf hn => (hn (classify hf hs hm hv hw)).elim⟩
    obtain ⟨hl,hr⟩ := h x e y hy
    have hh := ih hy (reaches hm hy) hr
    simp only [count]
    split
    · rename_i hf
      split
      · omega
      · rename_i hn
        have := ha hf hn
        omega
    · omega

private theorem paired {ds : List (Day H K)} {m n : ℕ}
    (hs : s ≠ ⊥) (h₀ : s ∈ R false) (h₁ : s ∈ R true)
    (h : Safe false ds s m) (k : Safe true ds s n) :
    count Matched R ds ≤ m + n := by
  classical
  induction ds generalizing R s m n with
  | nil => simp [count]
  | cons d ds ih =>
    obtain ⟨hv,h⟩ := h
    obtain ⟨_,k⟩ := k
    obtain ⟨x,e,z,f,y,hy,he,hl⟩ : ∃ x e z f y, Possible d false s x e y ∧
        nextState d false s x e y = nextState d true s z f y ∧
        (Matched d R → cost x y + cost z y = 1) := by
      by_cases hp : Matched d R
      · obtain ⟨a,ha⟩ := hp
        obtain ⟨y,hy,he⟩ := pair hs hv (ha s ⟨false,h₀⟩)
        exact ⟨!a,.left,a,.right,y,hy,he,fun _ => by cases a <;> cases y <;> rfl⟩
      obtain ⟨y,hy⟩ := some_clean hv hs false false
      exact ⟨false,.clean,false,.clean,y,hy,clean_agrees ..,fun hp' => (hp hp').elim⟩
    have hz : Possible d true s z f y := by rw [Possible, ← he]; exact hy
    obtain ⟨hm,hh⟩ := h x e y hy
    obtain ⟨hn,kk⟩ := k z f y hz
    have hr := reaches h₁ hz
    rw [← he] at hr kk
    have := ih hy (reaches h₀ hy) hr hh kk
    rw [count]
    split
    · rename_i hp
      have := hl hp
      omega
    · omega

theorem lower {ds : List (Day H K)} {m : ℕ} (hs : s ≠ ⊥)
    (h : ∀ b, Safe b ds s m) :
    count Fixed (start s) ds ≤ 3*m ∧
      ds.length - 3*m ≤ ds.length - count Fixed (start s) ds := by
  have h₀ : s ∈ start s false := rfl
  have h₁ : s ∈ start s true := rfl
  have ha := unpaired hs h₀ (h false)
  have hb := paired hs h₀ h₁ (h false) (h true)
  omega
/-- Either law alone bounds the number of fixed dates outside the
matched class. This gives a sharper inequality for unequal budgets. -/
theorem asymmetric {ds : List (Day H K)} {m n : ℕ} (hs : s ≠ ⊥)
    (h : Safe false ds s m) (k : Safe true ds s n) :
    count Fixed (start s) ds ≤ m + n + min m n := by
  have h₀ : s ∈ start s false := rfl
  have h₁ : s ∈ start s true := rfl
  have ha := unpaired hs h₀ h
  have hb := unpaired hs h₁ k
  have hc := paired hs h₀ h₁ h k
  omega

private theorem either_fails (hs : s ≠ ⊥) (hv : Valid d s) :
    Fails d false s ∨ Fails d true s := by
  by_contra! he
  obtain ⟨a,ho⟩ := common hs hv he.1
  obtain ⟨y,hy,hh⟩ := pair hs hv ho
  by_cases h : y = a
  · subst y
    exact he.1 ⟨!a,.left,by simpa only [Bool.not_not] using hy⟩
  have hn : (!a) = y := by cases a <;> cases y <;> simp_all
  apply he.2
  refine ⟨a,.right,?_⟩
  rw [hn, Possible, ← hh]
  exact hy

private theorem rigid_count {ds : List (Day H K)} {m n r : ℕ} {t c : Support H}
    (hs : s ≠ ⊥) (ht : t ≠ ⊥) (hc : c ≠ ⊥)
    (h₀ : s ∈ R false) (h₁ : t ∈ R true) (c₀ : c ∈ R false) (c₁ : c ∈ R true)
    (h : Safe false ds s m) (k : Safe true ds t n) (g : Safe false ds c r) :
    count Rigid R ds ≤ m + n := by
  classical
  induction ds generalizing R s t c m n r with
  | nil => simp [count]
  | cons d ds ih =>
    obtain ⟨hv,h⟩ := h
    obtain ⟨kv,k⟩ := k
    obtain ⟨gv,g⟩ := g
    obtain ⟨p,hp⟩ := some_clean hv hs false false
    obtain ⟨q,hq⟩ := some_clean kv ht true false
    obtain ⟨w,hw⟩ := some_clean gv hc false false
    obtain ⟨x,e,y,z,f,u,hy,hu,hcst⟩ : ∃ x e y z f u, Possible d false s x e y ∧
        Possible d true t z f u ∧ (Rigid d R → 1 ≤ cost x y + cost z u) := by
      by_cases hr : Rigid d R
      · rcases either_fails hc gv with ha | ha
        · obtain ⟨x,e,he⟩ := (hr false c s c₀ h₀).mp ha
          exact ⟨x,e,!x,false,.clean,q,he,hq,fun _ => by cases x <;> simp [cost]⟩
        · obtain ⟨x,e,he⟩ := (hr true c t c₁ h₁).mp ha
          exact ⟨false,.clean,p,x,e,!x,hp,he,fun _ => by cases x <;> simp [cost]⟩
      exact ⟨false,.clean,p,false,.clean,q,hp,hq,fun hh => (hr hh).elim⟩
    obtain ⟨hl,hs'⟩ := h x e y hy
    obtain ⟨kl,ht'⟩ := k z f u hu
    have hw' : Possible d true c false .clean w := hw
    have ha := reaches c₁ hw'
    rw [← clean_agrees] at ha
    have hb := (g false .clean w hw).2
    have step := ih (R := advance d R) (s := nextState d false s x e y)
      (t := nextState d true t z f u) (c := nextState d false c false .clean w)
      hy hu hw (reaches h₀ hy) (reaches h₁ hu) (reaches c₀ hw) ha hs' ht' hb
    rw [count]
    split
    · rename_i hr
      have := hcst hr
      omega
    · omega

/-- History-independent answers can persist for fewer dates than
history-independent writes. This only tests possibility of failure. -/
theorem response {ds : List (Day H K)} {m n : ℕ} (hs : s ≠ ⊥)
    (h : Safe false ds s m) (k : Safe true ds s n) :
    count Rigid (start s) ds ≤ m+n :=
  rigid_count hs hs hs rfl rfl rfl rfl h k h

end Distinctions.Observer.QuantumSchedule
