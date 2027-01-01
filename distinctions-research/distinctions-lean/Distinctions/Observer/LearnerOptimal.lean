module

public import Distinctions.Observer.LearnerBlocks
public import Distinctions.Observer.LearnerTests
public import Distinctions.Observer.LearnerExposure

@[expose] public section

/-!
# The minimum number of adaptive dates for one repeated quantum collision

A reset on a basis word has one possible surviving component. We match
the incoming line, the answer and the outgoing address at each reachable
history. This identifies the calendar of the quantum collision with the
calendar of the permutation, including the initial dummy and final flush.
-/

noncomputable section
namespace Distinctions.Observer.LearnerBlocks

open LearnerGate Scheduled CollisionSchedule
open QuantumDate (Exposure)

variable {n : ℕ} {ds : Program} {C : CollisionCut.Collision (PrivateTape n)}
  {p : Word} {a t : Address n} {y : Bool} {W : Equiv.Perm (Wires n)}

theorem answer_line (hw : Implements W C) (he : Emits W ds p a y t) (z : Bool) :
    answers C (line p a) z ↔ z = y := by
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
    by_contra hn
    exact h (by rw [map_smul,hw,he]; simp [hn])
  · rintro rfl
    refine ⟨basis p a, Submodule.subset_span (Set.mem_singleton _),?_⟩
    rw [hw,he,if_pos rfl]
    intro hz
    exact live (send ds t false).1 t (congrFun hz (send ds t false).1)

/-- Relate supports and addresses under each law in both directions. -/
def Tracks (W : Equiv.Perm (Wires n)) (C : CollisionCut.Collision (PrivateTape n))
    (ds : Program) (R : Reach (Address n))
    (S : QuantumSchedule.History (CollisionCut.Memory (PrivateTape n))) : Prop :=
  (∀ b s, s ∈ S b → ∃ p a y t, t ∈ R b ∧ Emits W ds p a y t ∧
    s = CollisionCut.slice C (line p a) y) ∧
  (∀ b t, t ∈ R b → ∃ p a y, Emits W ds p a y t ∧ CollisionCut.slice C (line p a) y ∈ S b)

theorem begins (C : CollisionCut.Collision (PrivateTape n)) (he : Emits W ds p a y t) :
    Tracks W C ds (Scheduled.start t)
      (QuantumSchedule.start (CollisionCut.slice C (line p a) y)) := by
  constructor
  · rintro b s (h : s = _)
    exact ⟨p,a,y,t,rfl,he,h⟩
  · rintro b v (h : v = _)
    rw [h]
    exact ⟨p,a,y,he,rfl⟩

variable {hs : Systematic ds} {R : Reach (Address n)}
  {S : QuantumSchedule.History (CollisionCut.Memory (PrivateTape n))}
  {d : Day Scheduled.Memory} {l : Program}
  (hw : Implements (gate hs n) C) (hc : Scheduled.Clean ds) (hp : Parity ds)

theorem outgoing (hs : Systematic ds) (a : Address n) (hr : room a) (p : Word) :
    ∃ y t, Emits (gate hs n) ds p a y t :=
  ⟨_,_,gate_apply hs a hr p⟩


include hw hc in
theorem forward_tracks (h : Aligned ds R (d :: l)) (g : Tracks (gate hs n) C ds R S) :
    Tracks (gate hs n) C ds (forward (gate hs n) ds R)
      (QuantumSchedule.advance (CollisionCut.day C) S) := by
  constructor
  · rintro b _ ⟨hn,s,hs',x,e,z,rfl⟩
    obtain ⟨p,a,y,t,ht,he,rfl⟩ := g.1 b s hs'
    have hr := room_of h ht
    obtain ⟨w,v,hv⟩ := outgoing hs t hr (expose b (send ds t x).1 (fault e))
    rw [CollisionCut.next_slice (clean_line hw hc he hr), after_line hw he] at hn ⊢
    have hz := (answer_line hw hv z).mp ((answer_iff C _ _).mpr hn)
    subst z
    exact ⟨_,_,_,v,⟨t,ht,x,fault e,false,by rw [hv]; rfl⟩,hv,rfl⟩
  · rintro b _ ⟨t,ht,x,f,z,rfl⟩
    obtain ⟨p,a,y,he,ha⟩ := g.2 b t ht
    have hr := room_of h ht
    obtain ⟨e,rfl⟩ := exhaustive f
    obtain ⟨w,v,hv⟩ := outgoing hs t hr (expose b (send ds t x).1 (fault e))
    rw [hv z]
    refine ⟨_,_,w,hv,(answer_iff C _ _).mp ((answer_line hw hv w).mpr rfl),
      _,ha,x,e,w,?_⟩
    rw [CollisionCut.next_slice (clean_line hw hc he hr), after_line hw he]

include hw hc in
theorem fixed_iff (h : Aligned ds R (d :: l)) (g : Tracks (gate hs n) C ds R S) :
    QuantumSchedule.Fixed (CollisionCut.day C) S ↔ scheduled ds R := by
  constructor
  · rintro hf t v ⟨b,ht⟩ ⟨c,hv⟩ x
    obtain ⟨p,a,y,he,ha⟩ := g.2 b t ht
    obtain ⟨q,u,z,hf',hu⟩ := g.2 c v hv
    have e := hf _ _ ⟨b,ha⟩ ⟨c,hu⟩ x (send ds v x).1
    rw [shows_line hw he (clean_line hw hc he (room_of h ht)),
        shows_line hw hf' (clean_line hw hc hf' (room_of h hv))] at e
    exact e.mpr rfl
  · rintro hg s r ⟨b,hb⟩ ⟨c,hc'⟩ x w
    obtain ⟨p,a,y,t,ht,he,rfl⟩ := g.1 b s hb
    obtain ⟨q,u,z,v,hv,hf,rfl⟩ := g.1 c r hc'
    rw [shows_line hw he (clean_line hw hc he (room_of h ht)),
        shows_line hw hf (clean_line hw hc hf (room_of h hv)), hg t v ⟨b,ht⟩ ⟨c,hv⟩ x]

include hw hc in
theorem count_eq (h : Aligned ds R l) (g : Tracks (gate hs n) C ds R S) :
    changes (gate hs n) ds l.length R +
      QuantumSchedule.count QuantumSchedule.Fixed S (List.replicate l.length (CollisionCut.day C))
        = l.length := by
  induction l generalizing R S with
  | nil => rfl
  | cons d l ih =>
    have h' := ih (aligned_forward hs h) (forward_tracks hw hc h g)
    have hu := fixed_iff hw hc h g
    rw [List.length_cons, changes,List.replicate_succ,QuantumSchedule.count]
    split_ifs <;> first | omega | tauto

include hw hc hp in
theorem certified {b : Bool} {k m : ℕ} (he : Emits (gate hs n) ds p a y t)
    (ok : Works (gate hs n) ds b k t m) :
    Tests C b k (line p a) y ∧ ∀ j, Record C b k (line p a) y j → j ≤ m := by
  induction k generalizing p a t y m with
  | zero =>
    refine ⟨trivial,?_⟩
    intro j hj
    cases hj
    exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨hr,ok⟩ := ok
    constructor
    · refine ⟨clean_line hw hc he hr,erase_line hw hs hp he,?_⟩
      intro x e z hz
      rw [after_line hw he] at hz ⊢
      obtain ⟨w,v,hv,_,hn⟩ := ok x (fault e)
      have hem : Emits (gate hs n) ds (expose b (send ds t x).1 (fault e)) t w v := hv
      rw [(answer_line hw hem z).mp hz]
      exact (ih hem hn).1
    · intro j hj
      cases hj with
      | @visit _ _ _ i x e z _ hz =>
        rw [after_line hw he] at hz
        obtain ⟨w,v,hv,hl,hn⟩ := ok x (fault e)
        have hem : Emits (gate hs n) ds (expose b (send ds t x).1 (fault e)) t w v := hv
        have ha : answers C (line (expose b (send ds t x).1 (fault e)) t) z := by
          cases hz with
          | flush h => exact h
          | visit _ _ _ h _ => exact h
        rw [(answer_line hw hem z).mp ha] at hz ⊢
        have h := (ih hem hn).2 i hz
        simp only [QuantumSchedule.cost,eq_comm (a := x) (b := w)]
        omega


section AllStarts

open QuantumSchedule
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Across all positive first outputs, even if the dummy is random. -/
def initial (D : CollisionCut.Collision K) (s : MaterialSpace K) :
    History (CollisionCut.Memory K) :=
  fun _ => {u | ∃ z, answers D s z ∧ u = CollisionCut.slice D s z}

theorem fewer_fixed {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    {A B : History H} (h : ∀ b, A b ⊆ B b) (days : List (QuantumDate.Day H L)) :
    QuantumSchedule.count Fixed B days ≤ QuantumSchedule.count Fixed A days := by
  induction days generalizing A B with
  | nil => exact le_rfl
  | cons d ds ih =>
    have hm : ∀ b, QuantumSchedule.advance d A b ⊆ QuantumSchedule.advance d B b := by
      rintro b t ⟨ht,s,hs',hr⟩
      exact ⟨ht,s,h b hs',hr⟩
    have hi : Fixed d B → Fixed d A := by
      rintro hf s t ⟨b,hb⟩ ⟨c,he⟩
      exact hf _ _ ⟨b,h b hb⟩ ⟨c,h c he⟩
    rw [QuantumSchedule.count,QuantumSchedule.count]
    exact Nat.add_le_add (by split_ifs <;> first | omega | tauto) (ih hm)

/-- A qualifying collision starts on a common nonzero support and
meets both tests and the complete-record bound under both laws. -/
def Qualified (D : CollisionCut.Collision K) (s : MaterialSpace K) (N m : ℕ) : Prop :=
  s ≠ ⊥ ∧ (∀ y, answers D s y → ∀ b, Tests D b N s y) ∧
  ∀ y b k, Record D b N s y k → k ≤ m

def adaptiveDates (D : CollisionCut.Collision K) (s : MaterialSpace K) (N : ℕ) : ℕ :=
  N - QuantumSchedule.count Fixed (initial D s) (List.replicate N (CollisionCut.day D))

theorem necessary {D : CollisionCut.Collision K} {s : MaterialSpace K} {N m : ℕ}
    (h : Qualified D s N m) : N - 3*m ≤ adaptiveDates D s N := by
  obtain ⟨y,hy,hl,_⟩ := forced h.1 h.2.1 h.2.2
  have hi : ∀ b, QuantumSchedule.start (CollisionCut.slice D s y) b ⊆ initial D s b :=
    fun _ _ he => ⟨y,hy,he⟩
  exact hl.trans (Nat.sub_le_sub_left (fewer_fixed hi _) _)

end AllStarts


/-- One stationary gate attains the bound, on its actual quantum supports. -/
theorem attain (N m : ℕ) (hm : 0 < m) :
    let D := build (gate (policy_systematic N m) (N+1))
    let s := line (false,true) (LearnerGate.start N)
    Qualified D s N m ∧ adaptiveDates D s N = N - 3*m := by
  let W := gate (policy_systematic N m) (N+1)
  let D := build W
  let s := line (false,true) (LearnerGate.start N)
  change Qualified D s N m ∧ adaptiveDates D s N = N - 3*m
  obtain ⟨hboot,hworks,_⟩ := adaptive_gate N m hm
  have he : Emits W (policy N m) (false,true) (LearnerGate.start N) false (launch N) := hboot
  have hz : ∀ z, answers D s z ↔ z = false := answer_line (realizes W) he
  have ht (b) := certified (realizes W) (policy_clean N m) (policy_parity N m) he (hworks b)
  constructor
  · refine ⟨?_,?_,?_⟩
    · obtain ⟨u,hu,hn⟩ := (hz false).mpr rfl
      intro hs'
      rw [hs',Submodule.mem_bot] at hu
      exact hn (by rw [hu,map_zero])
    · intro y hy b
      rw [(hz y).mp hy]
      exact (ht b).1
    · intro y b k h
      have hy : answers D s y := by
        cases h with
        | flush ha => exact ha
        | visit _ _ _ ha _ => exact ha
      rw [(hz y).mp hy] at h
      exact (ht b).2 k h
  · have hi : initial D s = QuantumSchedule.start (CollisionCut.slice D s false) := by
      funext b
      ext u
      simp [initial,QuantumSchedule.start,hz]
    have hl := (optimal N m hm).1
    have hal : Aligned (policy N m) (Scheduled.start (launch N)) (policy N m) := by
      rintro b a (ha : a = launch N)
      subst a
      rw [hl,launch,LearnerGate.advance]
      exact ⟨rfl,le_rfl⟩
    have hcount := count_eq (realizes W) (policy_clean N m) hal (begins D he)
    rw [hl,physical_count N m hm] at hcount
    rw [adaptiveDates,hi]
    change N - 3*m + QuantumSchedule.count QuantumSchedule.Fixed
      (QuantumSchedule.start (CollisionCut.slice D s false))
      (List.replicate N (CollisionCut.day D)) = N at hcount
    omega

/-- Minimum over all finite complex private spaces and all qualified
collisions. The statistic only sees changes in which basis words are
possible. For the minimizer each history gives one definite basis word. -/
theorem minimum (N m : ℕ) (hm : 0 < m) :
    IsLeast {k : ℕ | ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : FiniteDimensional ℂ K) (D : CollisionCut.Collision K) (s : MaterialSpace K),
      Qualified D s N m ∧ adaptiveDates D s N = k} (N - 3*m) := by
  constructor
  · exact ⟨PrivateTape (N+1),inferInstance,inferInstance,inferInstance,_,_,attain N m hm⟩
  · rintro k ⟨K,i,j,_,D,s,h,rfl⟩
    exact necessary h

end Distinctions.Observer.LearnerBlocks
