module

public import Mathlib.Logic.Equiv.Basic

@[expose] public section

/-!
# Full-support binary service

The age of a ray counts encounters since its last trade. A finite
deadline applies to every starting bit and every opposing word, as
justified for finite arrays by the frontier argument. The rule is
symmetric, work-independent, reversible on the two marks and must
allow a miss. No identity of a traveling job is tracked here.
-/

namespace Distinctions.Observer.EncounterLoan

abbrev Marks := Bool × Bool

structure Rule where
  step : Marks ≃ Marks
  trade : Bool → Bool → Bool
  equivariant : ∀ x y, step (y,x) = (step (x,y)).swap
  symmetric : ∀ x y, trade x y = trade y x
  miss : ∃ x y, trade x y = false

variable (g : Rule)

def hits : Bool → List Bool → ℕ
  | _, [] => 0
  | x, y :: ys => (g.trade x y).toNat + hits (g.step (x,y)).1 ys

def Bound (n : ℕ) : Prop := ∀ x w, w.length = n → 0 < hits g x w

/-- The failed mark is f. On unequal marks the two possible laws
preserve the pair or interchange it, uniformly at all crossings. -/
structure Normal (f : Bool) : Prop where
  failure : ∀ x y, g.trade x y = false ↔ x = f ∧ y = f
  diagonal : ∀ x, g.step (x,x) = (!x,!x)
  mixed : (g.step (false,true) = (false,true) ∧ g.step (true,false) = (true,false)) ∨
    (g.step (false,true) = (true,false) ∧ g.step (true,false) = (false,true))

theorem chain (h : ∀ x, ∃ y, g.trade x y = false) (n : ℕ) (x : Bool) :
    ∃ w : List Bool, w.length = n ∧ hits g x w = 0 := by
  induction n generalizing x with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := h x
    obtain ⟨w,hw,hz⟩ := ih (g.step (x,y)).1
    exact ⟨y :: w,by simp [hw],by simp [hits,hy,hz]⟩

theorem terminal {n : ℕ} (h : Bound g n) : ∃ x, ∀ y, g.trade x y = true := by
  by_contra hn
  have each (x : Bool) : ∃ y, g.trade x y = false := by
    obtain ⟨y,hy⟩ := not_forall.mp (fun h : ∀ y, g.trade x y = true => hn ⟨x,h⟩)
    exact ⟨y,Bool.eq_false_iff.mpr hy⟩
  obtain ⟨w,hw,hz⟩ := chain g each n false
  exact (Nat.ne_of_gt (h _ _ hw)) hz

theorem escapes {n : ℕ} (h : Bound g n) (f : Bool) (hf : g.trade f f = false) :
    (g.step (f,f)).1 ≠ f := by
  intro eq
  have loop (k : ℕ) : hits g f (List.replicate k f) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,hits,hf,eq,ih]
  exact (Nat.ne_of_gt (h f _ (List.length_replicate (n := n) (a := f)))) (loop n)

theorem diagonal_pair (x : Bool) :
    g.step (x,x) = ((g.step (x,x)).1,(g.step (x,x)).1) := by
  have e := congrArg Prod.snd (g.equivariant x x)
  exact Prod.ext rfl e

theorem unequal (x y : Bool) (ne : x ≠ y) : (g.step (x,y)).1 ≠ (g.step (x,y)).2 := by
  intro e
  have eq : g.step (y,x) = g.step (x,y) := by
    rw [g.equivariant]
    exact Prod.ext e.symm e
  exact ne (congrArg Prod.fst (g.step.injective eq.symm))

theorem classify {n : ℕ} (h : Bound g n) : ∃ f, Normal g f := by
  obtain ⟨u,hu⟩ := terminal g h
  let f := !u
  have single (x y : Bool) (he : g.trade x y = false) : x = f ∧ y = f := by
    have hx : x ≠ u := fun e => by rw [e,hu] at he; contradiction
    have hy : y ≠ u := fun e => by rw [e,g.symmetric,hu] at he; contradiction
    cases x <;> cases y <;> cases u <;> simp_all [f]
  obtain ⟨x,y,hxy⟩ := g.miss
  obtain ⟨rfl',rfl''⟩ := single x y hxy
  rw [rfl',rfl''] at hxy
  have left : g.step (f,f) = (!f,!f) := by
    have e := escapes g h f hxy
    have ne : (g.step (f,f)).1 = !f := by
      revert e; generalize (g.step (f,f)).1 = z
      cases z <;> cases f <;> decide
    exact (diagonal_pair g f).trans (by rw [ne])
  have right : g.step (!f,!f) = (f,f) := by
    have ne : (g.step (!f,!f)).1 ≠ !f := by
      intro he
      have e : g.step (!f,!f) = g.step (f,f) :=
        (diagonal_pair g (!f)).trans ((by rw [he] : (_,_) = (!f,!f)).trans left.symm)
      have hh : (!f) = f := congrArg Prod.fst (g.step.injective e)
      exact (by cases f <;> decide : (!f) ≠ f) hh
    have eq : (g.step (!f,!f)).1 = f := by
      revert ne; generalize (g.step (!f,!f)).1 = z
      cases z <;> cases f <;> decide
    exact (diagonal_pair g (!f)).trans (by rw [eq])
  refine ⟨f,fun a b => ⟨single a b,fun ⟨ha,hb⟩ => ha.symm ▸ hb.symm ▸ hxy⟩,?_,?_⟩
  · intro a
    rcases (show a = f ∨ a = !f by cases a <;> cases f <;> decide) with rfl|rfl
    · exact left
    · simpa using right
  · have e := unequal g false true (by decide)
    rw [g.equivariant false true]
    generalize g.step (false,true) = z at *
    rcases z with ⟨a,b⟩
    cases a <;> cases b <;> simp_all

theorem pair_hits {f : Bool} (h : Normal g f) (x y z : Bool) :
    1 ≤ (g.trade x y).toNat + (g.trade (g.step (x,y)).1 z).toNat := by
  cases a : g.trade x y
  · obtain ⟨hx,hy⟩ := (h.failure x y).mp a
    subst x y
    rw [h.diagonal]
    have e : g.trade (!f) z = true := by
      by_contra he
      exact (by cases f <;> decide : (!f) ≠ f) (((h.failure _ _).mp (Bool.eq_false_iff.mpr he)).1)
    simp [e]
  · simp

theorem frequency {f : Bool} (h : Normal g f) (w : List Bool) (x : Bool) :
    w.length / 2 ≤ hits g x w := by
  match w with
  | [] => exact Nat.zero_le _
  | [_] => simp
  | y :: z :: ys =>
    have ih := frequency h ys (g.step ((g.step (x,y)).1,z)).1
    have hg := pair_hits g h x y z
    simp only [hits,List.length_cons]
    omega

theorem two {f : Bool} (h : Normal g f) : Bound g 2 ∧ ¬Bound g 1 := by
  refine ⟨fun x w hw => ?_,fun h1 => ?_⟩
  · have := frequency g h w x
    omega
  · have zero : hits g f [f] = 0 := by simp [hits,(h.failure f f).mpr ⟨rfl,rfl⟩]
    exact (Nat.ne_of_gt (h1 f [f] rfl)) zero

theorem iff_deadline : (∃ n, Bound g n) ↔ ∃ f, Normal g f :=
  ⟨fun ⟨_,h⟩ => classify g h,fun ⟨_,h⟩ => ⟨2,(two g h).1⟩⟩

theorem no_conservation {n : ℕ} (h : Bound g n)
    (hc : ∀ x y, (g.step (x,y)).1.toNat + (g.step (x,y)).2.toNat = x.toNat + y.toNat) :
    False := by
  obtain ⟨_,hn⟩ := classify g h
  have e := hc false false
  rw [hn.diagonal] at e
  contradiction

end Distinctions.Observer.EncounterLoan
