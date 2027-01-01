module

public import Std

@[expose] public section

/-!
# Scalar experiments and Johnson cliques

Sources: Identifying collective exchange costs, §§4–5.1. This file
separates the decision-theoretic statement from the network model. A
"legal" set can be any family of sets, in particular Johnson cliques
with a size restriction. Detection and identification coincide with
covering *given* distinguishable responses on each legal set. The
assumptions on feasible layer lists and realizable response vectors are
explicit. Network flow, grid construction and the greedy code require
additional arguments.
-/

namespace Distinctions.Collective

variable {Q A X R : Type}

/-- A deterministic adaptive decision tree. -/
inductive Tree (Q A R : Type) : Type where
  | stop : R → Tree Q A R
  | ask : Q → (A → Tree Q A R) → Tree Q A R

def run (o : Q → A) : Tree Q A R → R
  | .stop r => r
  | .ask q t => run o (t (o q))

def path (o : Q → A) : Tree Q A R → List Q
  | .stop _ => []
  | .ask q t => q :: path o (t (o q))

/-- Coupling two executions along the first oracle's path. -/
theorem samePathResult (f g : Q → A) (t : Tree Q A R)
    (h : ∀ q ∈ path f t, f q = g q) : run f t = run g t := by
  induction t with
  | stop _ => rfl
  | ask q t ih =>
    have e := h q (by simp [path])
    rw [run, run, ← e]
    apply ih
    intro x hx
    exact h x (by simp only [path, List.mem_cons]; exact .inr hx)

def Cover (legal : (X → Prop) → Prop) (k : Nat) : Prop :=
  ∃ cs : List (X → Prop), cs.length ≤ k ∧
    (∀ c ∈ cs, legal c) ∧ ∀ x, ∃ c ∈ cs, c x

def Changed (obs : Option X → Q → A) (q : Q) (x : X) : Prop :=
  obs none q ≠ obs (some x) q

def Detect (obs : Option X → Q → A) (k : Nat) : Prop :=
  ∃ t : Tree Q A Bool, (∀ z, (path (obs z) t).length ≤ k) ∧
    run (obs none) t = false ∧ ∀ x, run (obs (some x)) t = true

def Identify (obs : Option X → Q → A) (k : Nat) : Prop :=
  ∃ t : Tree Q A (Option X), (∀ z, (path (obs z) t).length ≤ k) ∧
    ∀ z, run (obs z) t = z

def Separates (obs : Option X → Q → A) (c : X → Prop) (q : Q) : Prop :=
  ∀ x, c x → ∀ z, obs (some x) q = obs z q → some x = z

def Fixed (obs : Option X → Q → A) (k : Nat) : Prop :=
  ∃ qs : List Q, qs.length ≤ k ∧ ∀ u v, (∀ q ∈ qs, obs u q = obs v q) → u = v

theorem detection_lower {obs : Option X → Q → A}
    {legal : (X → Prop) → Prop} (bounded : ∀ q, legal (Changed obs q))
    {k : Nat} (h : Detect obs k) : Cover legal k := by
  obtain ⟨t,b,h₀,h₁⟩ := h
  let qs := path (obs none) t
  refine ⟨qs.map (Changed obs), ?_, ?_, ?_⟩
  · rw [List.length_map]
    exact b none
  · intro c hc
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
    exact bounded q
  · intro x
    apply Classical.byContradiction
    intro bad
    have e := samePathResult (obs none) (obs (some x)) t (by
      intro q hq
      apply Classical.byContradiction
      intro ne
      exact bad ⟨Changed obs q, List.mem_map.mpr ⟨q,hq,rfl⟩,ne⟩)
    rw [h₀, h₁] at e
    cases e

theorem panel_upper {obs : Option X → Q → A}
    {legal : (X → Prop) → Prop}
    (realize : ∀ c, legal c → ∃ q, Separates obs c q)
    {k : Nat} (cover : Cover legal k) : Fixed obs k := by
  classical
  obtain ⟨cs,b,h,hits⟩ := cover
  let idx := {c : X → Prop // c ∈ cs}
  have choose : ∀ i : idx, ∃ q, Separates obs i.val q :=
    fun i => realize i.val (h i.val i.property)
  let pick : idx → Q := fun i => Classical.choose (choose i)
  let qs := cs.attach.map pick
  have sep : ∀ x, ∃ q ∈ qs, ∀ z, obs (some x) q = obs z q → some x = z := by
    intro x
    obtain ⟨c, hc, cx⟩ := hits x
    let i : idx := ⟨c,hc⟩
    have hi : i ∈ cs.attach := List.mem_attach cs i
    exact ⟨pick i, List.mem_map.mpr ⟨i,hi,rfl⟩, Classical.choose_spec (choose i) x cx⟩
  refine ⟨qs, Nat.le_trans (Nat.le_of_eq (Eq.trans (List.length_map pick) (List.length_attach (l:=cs)))) b, ?_⟩
  intro u v e
  cases u with
  | some x =>
    obtain ⟨q,hq,s⟩ := sep x
    exact s v (e q hq)
  | none =>
    cases v with
    | none => rfl
    | some y =>
      obtain ⟨q,hq,s⟩ := sep y
      exact (s none (e q hq).symm).symm

def schedule : List Q → (List A → R) → Tree Q A R
  | [], decode => .stop (decode [])
  | q::qs, decode => .ask q (fun a => schedule qs (fun tail => decode (a::tail)))

theorem schedule_path (qs : List Q) (decode : List A → R) (o : Q → A) :
    path o (schedule qs decode) = qs := by
  induction qs generalizing decode with
  | nil => rfl
  | cons q qs ih => simp only [schedule,path,ih]

theorem schedule_run (qs : List Q) (decode : List A → R) (o : Q → A) :
    run o (schedule qs decode) = decode (qs.map o) := by
  induction qs generalizing decode with
  | nil => rfl
  | cons q qs ih => simp only [schedule,run,ih,List.map_cons]

theorem fixed_identifies {obs : Option X → Q → A} {k : Nat} (h : Fixed obs k) :
    Identify obs k := by
  classical
  obtain ⟨qs, b, sep⟩ := h
  let decode : List A → Option X := fun ys =>
    if h : ∃ z, qs.map (obs z) = ys then Classical.choose h else none
  refine ⟨schedule qs decode, fun z => ?_, ?_⟩
  · rw [schedule_path]
    exact b
  · intro z
    rw [schedule_run]
    have p : ∃ u, qs.map (obs u) = qs.map (obs z) := ⟨z,rfl⟩
    simp only [decode,dite_eq_left p]
    apply sep
    exact List.map_inj_left.mp (Classical.choose_spec p)

def label (g : R → Bool) : Tree Q A R → Tree Q A Bool
  | .stop x => .stop (g x)
  | .ask q t => .ask q (fun a => label g (t a))

theorem label_correct (g : R → Bool) (t : Tree Q A R) (o : Q → A) :
    path o (label g t) = path o t ∧ run o (label g t) = g (run o t) := by
  induction t with
  | stop x => exact ⟨rfl,rfl⟩
  | ask q t ih =>
    obtain ⟨p,r⟩ := ih (o q)
    simp only [path,run,label,p,r,and_self]

theorem identification_detects {obs : Option X → Q → A} {k : Nat} (h : Identify obs k) :
    Detect obs k := by
  obtain ⟨t,b,e⟩ := h
  refine ⟨label Option.isSome t, ?_, ?_, ?_⟩
  · intro z
    rw [(label_correct _ _ _).1]
    exact b z
  · rw [(label_correct _ _ _).2, e]
    rfl
  · intro x
    rw [(label_correct _ _ _).2, e]
    rfl

/-- Deterministic adaptive detection, adaptive identification, and fixed
identification all use the same optimal budget. The two oracle premises are
the structural inputs from the layer argument. -/
theorem cover_characterization {obs : Option X → Q → A}
    {legal : (X → Prop) → Prop} (bounded : ∀ q, legal (Changed obs q))
    (realize : ∀ c, legal c → ∃ q, Separates obs c q) (k : Nat) :
    (Detect obs k ↔ Cover legal k) ∧
    (Identify obs k ↔ Cover legal k) ∧ (Fixed obs k ↔ Cover legal k) := by
  have lo := detection_lower bounded (k := k)
  have up := panel_upper realize (k := k)
  exact ⟨⟨lo,fun c => identification_detects (fixed_identifies (up c))⟩,
         ⟨fun h => lo (identification_detects h), fun c => fixed_identifies (up c)⟩,
         ⟨fun h => lo (identification_detects (fixed_identifies h)),up⟩⟩


/-! ## Johnson layer exchanges -/
variable {I : Type}

/-- On an antichain of k-sets, Near holds just for equality or a Johnson edge. -/
def Near (u v : I → Prop) : Prop :=
  ∀ i j, u i → ¬ v i → u j → ¬ v j → i = j

def Clique (c : (I → Prop) → Prop) : Prop :=
  ∀ u v, c u → c v → Near u v

/-- The star-or-top dichotomy through a fixed pair. The two witnesses are
the exchanged elements of two different k-sets in the clique. -/
theorem starOrTop {c : (I → Prop) → Prop} (cl : Clique c)
    {u v : I → Prop} (hu : c u) (hv : c v)
    {a b : I} (au : u a) (av : ¬ v a) (bu : ¬ u b) (bv : v b) :
    (∀ w, c w → ∀ i, u i → v i → w i) ∨
    (∀ w, c w → ∀ i, w i → u i ∨ v i) := by
  classical
  by_cases outside : ∃ w, c w ∧ ∃ i, w i ∧ ¬ u i ∧ ¬ v i
  · obtain ⟨w,hw,i,wi,ui,vi⟩ := outside
    left
    intro z hz j uj vj
    apply Classical.byContradiction
    intro zj
    have bz : z b := by
      apply Classical.byContradiction
      intro nb
      have e := cl v z hv hz b j bv nb vj zj
      exact bu (e.symm ▸ uj)
    have wj : w j := by
      apply Classical.byContradiction
      intro nw
      have aw : w a := by
        apply Classical.byContradiction
        intro na
        have e := cl u w hu hw a j au na uj nw
        exact av (e.symm ▸ vj)
      have e := cl w v hw hv a i aw av wi vi
      exact ui (e ▸ au)
    have zi : ¬ z i := by
      intro zi
      have e := cl z u hz hu i b zi ui bz bu
      exact vi (e.symm ▸ bv)
    have e := cl w z hw hz i j wi zi wj zj
    exact ui (e.symm ▸ uj)
  · right
    intro w hw i wi
    by_cases ui : u i
    · exact Or.inl ui
    right
    exact Classical.byContradiction (fun vi => outside ⟨w, hw, i, wi, ui, vi⟩)

/-- Replace x by y. -/
def swapIn (u : I → Prop) (x y : I) : I → Prop :=
  fun z => (u z ∧ z ≠ x) ∨ z = y

/-- Swapping preserves every label incidence, one occurrence at a time. -/
theorem exchangeIncidence [DecidableEq I] (u v : I → Prop) (x y : I)
    (ux : u x) (vx : ¬ v x) (uy : ¬ u y) (vy : v y) (i : I) :
    (swapIn u x y i ↔ if i = x ∨ i = y then v i else u i) ∧
    (swapIn v y x i ↔ if i = x ∨ i = y then u i else v i) := by
  by_cases hx : i = x
  · subst i
    have ne : x ≠ y := fun e => uy (e ▸ ux)
    simp [swapIn,ne,ux,vx]
  by_cases hy : i = y
  · subst i
    simp [swapIn,hx,uy,vy]
  simp [swapIn,hx,hy]

/-- A family of optimal lists of full layers. Smaller layers and free
pairs can be kept fixed throughout this exchange. -/
structure ExchangeFamily (I : Type) where
  good : List (I → Prop) → Prop
  existsGood : ∃ l, good l
  permute : ∀ {l r}, good l → l.Perm r → good r
  exchange : ∀ {u v l x y}, good (u::v::l) → u x → ¬v x → ¬ u y → v y →
    good (swapIn u x y :: swapIn v y x :: l)

def Forced (F : ExchangeFamily I) (u : I → Prop) : Prop :=
  ∀ l, F.good l → u ∈ l

/-- For a uniform family, distinct members have differences on both sides. -/
def Antichain (c : (I → Prop) → Prop) : Prop :=
  ∀ u v, c u → c v → u ≠ v → ∃ i, u i ∧ ¬ v i

/-- Any set of deletion candidates that occur in all optimal layer lists
forms a Johnson clique. This proves the exchange direction of §4. -/
theorem forcedClique (F : ExchangeFamily I) (c : (I → Prop) → Prop)
    (uni : Antichain c) (forced : ∀ u, c u → Forced F u) : Clique c := by
  classical
  intro u v hu hv x z ux vx uz vz
  apply Classical.byContradiction
  intro xz
  have uv : u ≠ v := fun e => vx (e ▸ ux)
  obtain ⟨y,vy,uy⟩ := uni v u hv hu (Ne.symm uv)
  have yx : y ≠ x := fun e => vx (e ▸ vy)
  have zx : z ≠ x := Ne.symm xz
  have e₁ : swapIn u x y ≠ u := by
    intro e
    have hx : swapIn u x y x := e.symm ▸ ux
    exact (hx.elim (fun h => h.2 rfl) (Ne.symm yx))
  have e₂ : swapIn v y x ≠ u := by
    intro e
    have hz : swapIn v y x z := e.symm ▸ uz
    exact hz.elim (fun h => vz h.1) zx
  have impossible : ∀ k : Nat, ∀ l, F.good l → l.count u ≤ k → False := by
    intro k
    induction k with
    | zero =>
      intro l hl m
      exact List.not_mem_of_count_eq_zero (Nat.eq_zero_of_le_zero m) (forced u hu l hl)
    | succ k ih =>
      intro l hl m
      have h₁ := List.perm_cons_erase (forced u hu l hl)
      have h₂ := F.permute hl h₁
      have hv' : v ∈ l.erase u := by
        have h := forced v hv _ h₂
        exact (List.mem_cons.mp h).resolve_left (Ne.symm uv)
      have h₃ := List.perm_cons_erase hv'
      have h₄ := F.permute h₂ (h₃.cons u)
      have h₅ := F.exchange h₄ ux vx uy vy
      apply ih _ h₅
      rw [List.count_cons_of_ne e₁, List.count_cons_of_ne e₂]
      rw [h₁.count_eq u, List.count_cons_self, h₃.count_eq u,
        List.count_cons_of_ne (Ne.symm uv)] at m
      omega
  obtain ⟨l,hl⟩ := F.existsGood
  exact impossible (l.count u) l hl (Nat.le_refl _)


/-! ## Price labels (§4.1)
Write k=p+1. The integer below equals twice h(t). The quotient term
k*t - u = p*floor(k*t/p) is combined with u*(k-u). -/

/-- Doubled price change in cancellation-free form. -/
def change (p t : Nat) : Nat :=
  (p+1)*t + (t%p)*(p - t%p)

theorem change_formula {p : Nat} (hp : 0 < p) (t : Nat) :
    change p t = p * (((p+1)*t)/p) + (((p+1)*t)%p) * (p+1 - ((p+1)*t)%p) := by
  have e : ((p+1)*t)%p = t%p := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, Nat.add_mul_mod_self_left]
  have eu := Nat.mod_lt t hp
  have eq := Nat.mod_add_div ((p+1)*t) p
  rw [e] at eq
  rw [change, e, show p+1 - t%p = (p - t%p)+1 by omega, Nat.mul_succ]
  omega

theorem next_change {p : Nat} (hp : 0 < p) (t : Nat) :
    change p (t+1) = change p t + 2*(p - t%p) := by
  let u := t%p
  have hu : u < p := Nat.mod_lt t hp
  have he : (t+1)%p = (u+1)%p := (Nat.mod_add_mod t p 1).symm
  unfold change
  rw [he, Nat.mul_succ]
  change (p+1)*t + (p+1) + _ = (p+1)*t + u*(p-u) + 2*(p-u)
  by_cases edge : u+1=p
  · rw [edge, Nat.mod_self, Nat.zero_mul, show p-u=1 by omega, Nat.mul_one]
    omega
  · rw [Nat.mod_eq_of_lt (show u+1 < p by omega)]
    have h : u*(p-u) = u*(p-(u+1)) + u := by
      rw [← Nat.mul_succ]
      exact congrArg (Nat.mul u) (by omega)
    rw [Nat.succ_mul u (p-(u+1))]
    omega

theorem change_strict {p : Nat} (hp : 0 < p) {t u : Nat} (lt : t < u) :
    change p t < change p u := by
  induction u with
  | zero => omega
  | succ u ih =>
    have e := next_change hp u
    have m := Nat.mod_lt u hp
    by_cases h : t = u
    · subst t; omega
    · have := ih (by omega)
      omega

theorem change_pos {p : Nat} (hp : 0 < p) (t : Nat) : 0 < change p (t+1) := by
  have e := change_strict hp (t := 0) (u := t+1) (by omega)
  omega

theorem change_injective {p : Nat} (hp : 0 < p) {t u : Nat}
    (e : change p t = change p u) : t = u := by
  by_cases a : t < u
  · have := change_strict hp a
    omega
  by_cases b : u < t
  · have := change_strict hp b
    omega
  omega

/-- An explicit response-vector oracle. Each legal subset can be asked
with fixed distinct positive weights. The natural label may start at zero. -/
noncomputable def labeled (legal : (X → Prop) → Prop) (w : X → Nat) (p : Nat) :
    Option X → {c : X → Prop // legal c} → Nat := by
  classical
  exact fun z q => match z with
    | none => 0
    | some x => if q.val x then change p (w x+1) else 0

theorem labeled_support {legal : (X → Prop) → Prop} {w : X → Nat} {p : Nat}
    (hp : 0 < p) (q : {c : X → Prop // legal c}) :
    Changed (labeled legal w p) q = q.val := by
  funext x
  apply propext
  by_cases h : q.val x
  · have e := change_pos hp (w x)
    simp [Changed,labeled,h,Nat.ne_of_lt e]
  · simp [Changed,labeled,h]

theorem labeled_separates {legal : (X → Prop) → Prop} {w : X → Nat} {p : Nat}
    (hp : 0 < p) (hw : ∀ x y, w x = w y → x = y) (c : X → Prop) (hc : legal c) :
    ∃ q, Separates (labeled legal w p) c q := by
  refine ⟨⟨c,hc⟩, ?_⟩
  intro x h z eq
  have nx := change_pos hp (w x)
  cases z with
  | none =>
    simp [labeled,h] at eq
    omega
  | some y =>
    by_cases hy : c y
    · simp [labeled,h,hy] at eq
      have := change_injective hp eq
      exact congrArg some (hw x y (by omega))
    · simp [labeled,h,hy] at eq
      omega

/-- The cover identity for the scalar response-vector oracle, with no
query-specific hypotheses left. Instantiating legal by Clique recovers
the Johnson response model. -/
theorem labeled_cover (legal : (X → Prop) → Prop) {w : X → Nat} {p : Nat}
    (hp : 0 < p) (hw : ∀ x y, w x = w y → x = y) (k : Nat) :
    (Detect (labeled legal w p) k ↔ Cover legal k) ∧
    (Identify (labeled legal w p) k ↔ Cover legal k) ∧
    (Fixed (labeled legal w p) k ↔ Cover legal k) := by
  apply cover_characterization
  · intro q
    rw [labeled_support hp]
    exact q.property
  exact labeled_separates hp hw

end Distinctions.Collective

