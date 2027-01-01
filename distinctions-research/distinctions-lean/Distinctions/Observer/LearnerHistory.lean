module

public import Distinctions.Observer.LearnerGate

@[expose] public section

/-!
# Count adaptive writes on the actual machine

A visit is adaptive if two reachable histories can leave different pairs
on the exposed sites for the same public input. The private tape may vary
without changing that pair. Projecting reachable addresses down to the
three controller states gives exactly the original policy histories.
-/

noncomputable section
namespace Distinctions.Observer.LearnerGate

open Scheduled
variable {ds : Program} {n : ℕ}

def project (R : Reach (Address n)) : Reach Memory :=
  fun b => Prod.fst '' R b

/-- The next address comes from the permutation after an actual exposure.
Varying z allows all possible fresh inputs at the following collision. -/
def forward (U : Equiv.Perm (Wires n)) (ds : Program)
    (R : Reach (Address n)) : Reach (Address n) :=
  fun b => {v | ∃ a ∈ R b, ∃ x f z,
    (U (z, expose b (send ds a x).1 f, a)).2.2 = v}

def scheduled (ds : Program) (R : Reach (Address n)) : Prop :=
  ∀ a c, present R a → present R c → ∀ x, (send ds a x).1 = (send ds c x).1

open Classical in
def changes (U : Equiv.Perm (Wires n)) (ds : Program) :
    ℕ → Reach (Address n) → ℕ
  | 0, _ => 0
  | k+1, R =>
    (if scheduled ds R then 0 else 1) + changes U ds k (forward U ds R)

def Aligned (ds : Program) (R : Reach (Address n)) (l : Program) : Prop :=
  ∀ b, ∀ a ∈ R b, remaining ds a = l ∧ l.length + a.2.val.length ≤ n

variable {R : Reach (Address n)} {d : Day Memory} {l : Program}

theorem head_eq (h : Aligned ds R (d :: l)) {b a} (ha : a ∈ R b) :
    current ds a = d := by
  rw [current,(h b a ha).1,List.headD_cons]

theorem room_of (h : Aligned ds R (d :: l)) {b a} (ha : a ∈ R b) : room a := by
  have ht := (h b a ha).2
  rw [List.length_cons] at ht
  unfold room
  omega

theorem scheduled_iff (h : Aligned ds R (d :: l)) :
    scheduled ds R ↔ fixed d (project R) := by
  constructor
  · rintro hs _ _ ⟨b,a,ha,rfl⟩ ⟨e,c,hc,rfl⟩
    funext x
    have he := hs a c ⟨b,ha⟩ ⟨e,hc⟩ x
    simpa only [send,head_eq h ha, head_eq h hc] using he
  · rintro hf a c ⟨b,ha⟩ ⟨e,hc⟩ x
    have he := hf a.1 c.1 ⟨b,a,ha,rfl⟩ ⟨e,c,hc,rfl⟩
    simp only [send,head_eq h ha,head_eq h hc,he]

theorem project_forward (hs : Systematic ds) (h : Aligned ds R (d :: l)) :
    project (forward (gate hs n) ds R) = after d (project R) := by
  funext b
  ext s
  constructor
  · rintro ⟨_,⟨a,ha,x,f,z,rfl⟩,rfl⟩
    refine ⟨a.1,⟨a,ha,rfl⟩,(x,f),?_⟩
    rw [gate_apply hs a (room_of h ha)]
    simp only [result,send,next,save,head_eq h ha]
  · rintro ⟨_,⟨a,ha,rfl⟩,⟨x,f⟩,rfl⟩
    exact ⟨_,⟨a,ha,x,f,false,rfl⟩,by
      rw [gate_apply hs a (room_of h ha)]
      simp only [result,send,next,save,head_eq h ha]⟩

theorem aligned_forward (hs : Systematic ds) (h : Aligned ds R (d :: l)) :
    Aligned ds (forward (gate hs n) ds R) l := by
  rintro b _ ⟨a,ha,x,f,z,rfl⟩
  rw [gate_apply hs a (room_of h ha)]
  change remaining ds (next ds a (room_of h ha) (expose b (send ds a x).1 f)) = l ∧ _
  obtain ⟨he,ht⟩ := h b a ha
  constructor
  · rw [next,advance,he]; rfl
  · simp only [send,next,save,List.length_cons] at ht ⊢
    omega

theorem counting (hs : Systematic ds) (h : Aligned ds R l) :
    changes (gate hs n) ds l.length R + count fixed (project R) l = l.length := by
  classical
  induction l generalizing R with
  | nil => rfl
  | cons d l ih =>
    have hw := ih (aligned_forward hs h)
    rw [project_forward hs h] at hw
    rw [List.length_cons,changes,count]
    have ht := scheduled_iff h
    split_ifs <;> first | omega | tauto

/-- The sharp date count is attained on reachable histories of the
permutation. No hypothetical inputs to unused columns enter the count. -/
theorem physical_count (N m : ℕ) (hm : 0 < m) :
    changes (gate (policy_systematic N m) (N+1)) (policy N m)
      N (Scheduled.start (launch N)) = N - 3*m := by
  obtain ⟨hl,_,he⟩ := optimal N m hm
  have h : Aligned (policy N m) (Scheduled.start (launch N)) (policy N m) := by
    rintro b a (ha : a ∈ ({launch N} : Set _))
    have : a = launch N := ha
    subst a
    rw [hl,launch,advance]
    exact ⟨rfl,le_rfl⟩
  have ht := counting (policy_systematic N m) h
  have hp : project (Scheduled.start (launch N)) = Scheduled.start none := by
    funext b
    exact Set.image_singleton
  rw [hl,hp] at ht
  rw [adaptive,hl] at he
  omega

end Distinctions.Observer.LearnerGate
