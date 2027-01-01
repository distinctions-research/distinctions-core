module

public import Std

@[expose] public section

/-!
# Identification from anchored mixtures

Sources: Finding a distinguishing experiment, §§1–2, and How many experiments
are enough?, §§1–2 and 3.5–3.6.

A column is oriented by making a distinguished anchor row positive.
A histogram on n further binary rows stores both restrictions at every node.
Its leaves, in lexicographic order, are multiplicities of the oriented columns.
We work with total integer savings, which determine prices for fixed width
and workload. The proof about this numerical oracle does not derive the
operational optimality of savings from the broadcast model.

The proof uses conjunction counts alongside the sign Fourier basis.
A unit increment of the anchor at a particular integer load measures such
a count exactly. This gives a direct identification theorem with at most d+1 names when
K < 2^d. We then sharpen to d + (d mod 2) and establish half-bit separation
by the alternating coefficient. Padded parity pairs show sharpness.
-/

namespace Distinctions.Identification

inductive Table : Nat → Type where
  | leaf : Nat → Table 0
  | fork {n : Nat} : Table n → Table n → Table (n+1)

inductive Sel : Nat → Type where
  | base : Sel 0
  | off {n : Nat} : Sel n → Sel (n+1)
  | on {n : Nat} : Sel n → Sel (n+1)

variable {n : Nat}

private theorem bothArgs {A B C : Type} (f : A → B → C) {a b : A} {c d : B}
    (ha : a = b) (hb : c = d) : f a c = f b d := by rw [ha,hb]

def width : {n : Nat} → Table n → Nat
  | _, .leaf m => m
  | _, .fork a b => width a + width b

def degree : {n : Nat} → Sel n → Nat
  | _, .base => 0
  | _, .off q => degree q
  | _, .on q => degree q + 1

def blank : (n : Nat) → Sel n
  | 0 => .base
  | n+1 => .off (blank n)

/-- Number of columns negative on every selected row. -/
def hits : {n : Nat} → Table n → Sel n → Nat
  | _, .leaf m, .base => m
  | _, .fork a b, .off q => hits a q + hits b q
  | _, .fork a _, .on q => hits a q

/-- Signs multiplied on selected rows, summed over all columns. -/
def moment : {n : Nat} → Table n → Sel n → Int
  | _, .leaf m, .base => (m : Int)
  | _, .fork a b, .off q => moment a q + moment b q
  | _, .fork a b, .on q => moment b q - moment a q

def Agree (d : Nat) (a b : Table n) : Prop :=
  ∀ q : Sel n, degree q ≤ d → hits a q = hits b q

def MomentAgree (d : Nat) (a b : Table n) : Prop :=
  ∀ q : Sel n, degree q ≤ d → moment a q = moment b q

theorem degree_blank (m : Nat) : degree (blank m) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

theorem hits_blank (a : Table n) : hits a (blank n) = width a := by
  induction a with
  | leaf m => rfl
  | fork a b ha hb => simp only [blank, hits, width, ha, hb]

theorem sameWidth {d : Nat} {a b : Table n} (h : Agree d a b) :
    width a = width b := by
  have e := h (blank n) (by rw [degree_blank]; exact Nat.zero_le _)
  simpa only [hits_blank] using e

theorem zeroSel (a : Table n) (q : Sel n) (e : degree q = 0) :
    hits a q = width a := by
  induction a with
  | leaf m => cases q; rfl
  | fork a b ha hb =>
    cases q with
    | off q => exact bothArgs Nat.add (ha q e) (hb q e)
    | on q => simp [degree] at e

theorem zeroWidth {a b : Table n} (ha : width a = 0) (hb : width b = 0) :
    a = b := by
  induction a with
  | leaf k =>
    cases b with
    | leaf l =>
      simp only [width] at ha hb
      rw [ha, hb]
  | fork a₀ a₁ ia ib =>
    cases b with
    | fork b₀ b₁ =>
      simp only [width] at ha hb
      exact bothArgs Table.fork (ia (by omega) (by omega)) (ib (by omega) (by omega))

theorem restrictCounts {a b c f : Table n} {d : Nat}
    (h : Agree (d+1) (.fork a b) (.fork c f)) :
    Agree d a c ∧ Agree d b f := by
  constructor
  · intro q e
    exact h (.on q) (Nat.succ_le_succ e)
  · intro q e
    have x := h (.on q) (Nat.succ_le_succ e)
    have y := h (.off q) (Nat.le.step e)
    simp only [hits] at x y
    omega

theorem restrictMoments {a b c f : Table n} {d : Nat}
    (h : MomentAgree (d+1) (.fork a b) (.fork c f)) :
    MomentAgree d a c ∧ MomentAgree d b f := by
  constructor <;> intro q e
  · have x := h (.on q) (Nat.succ_le_succ e)
    have y := h (.off q) (Nat.le.step e)
    simp only [moment] at x y
    omega
  · have x := h (.on q) (Nat.succ_le_succ e)
    have y := h (.off q) (Nat.le.step e)
    simp only [moment] at x y
    omega

theorem zeroMoment (a : Table n) (q : Sel n) (e : degree q = 0) :
    moment a q = (width a : Int) := by
  induction a with
  | leaf m => cases q; rfl
  | fork a b ha hb =>
    cases q with
    | off q =>
      change moment a q + moment b q = ((width a + width b : Nat) : Int)
      rw [ha q e, hb q e, Int.natCast_add]
    | on q => simp [degree] at e

def fuse : {n : Nat} → Table n → Table n → Table n
  | _, .leaf i, .leaf j => .leaf (i+j)
  | _, .fork a b, .fork c d => .fork (fuse a c) (fuse b d)

theorem fuse_hits (a b : Table n) (q : Sel n) :
    hits (fuse a b) q = hits a q + hits b q := by
  induction a with
  | leaf i => cases b; cases q; rfl
  | fork a₀ a₁ ia ib =>
    cases b with
    | fork b₀ b₁ =>
      cases q <;> simp only [fuse, hits, ia, ib] <;> omega

theorem fuse_moment (a b : Table n) (q : Sel n) :
    moment (fuse a b) q = moment a q + moment b q := by
  induction a with
  | leaf i => cases b; cases q; simp only [fuse, moment, Int.natCast_add]
  | fork a₀ a₁ ia ib =>
    cases b with
    | fork b₀ b₁ =>
      cases q <;> simp only [fuse, moment, ia, ib] <;> omega



/-- Truncations of the two observable systems are equivalent, degree for degree. -/
theorem moment_equiv {a b : Table n} {d : Nat} :
    MomentAgree d a b ↔ Agree d a b := by
  induction n generalizing d with
  | zero =>
    cases a; cases b
    constructor
    · intro h q hq
      cases q
      have he := h .base hq
      simp only [moment, hits] at he ⊢
      omega
    · intro h q hq
      cases q
      have he := h .base hq
      simp only [moment, hits] at he ⊢
      omega
  | succ n ih =>
    cases a with
    | fork a₀ a₁ =>
      cases b with
      | fork b₀ b₁ =>
        constructor
        · intro h q e
          cases q with
          | off q =>
            have hf : MomentAgree d (fuse a₀ a₁) (fuse b₀ b₁) := by
              intro t et
              rw [fuse_moment, fuse_moment]
              exact h (.off t) et
            have x := ih.mp hf q e
            rw [fuse_hits, fuse_hits] at x
            exact x
          | on q =>
            cases d with
            | zero => simp [degree] at e
            | succ d =>
              exact ih.mp (restrictMoments h).1 q (Nat.le_of_succ_le_succ e)
        · intro h q e
          cases q with
          | off q =>
            have hf : Agree d (fuse a₀ a₁) (fuse b₀ b₁) := by
              intro t et
              rw [fuse_hits, fuse_hits]
              exact h (.off t) et
            have x := ih.mpr hf q e
            rw [fuse_moment, fuse_moment] at x
            exact x
          | on q =>
            cases d with
            | zero => simp [degree] at e
            | succ d =>
              have e' : degree q ≤ d := Nat.le_of_succ_le_succ e
              have x := ih.mpr (restrictCounts h).1 q e'
              have y := ih.mpr (restrictCounts h).2 q e'
              simp only [moment, x, y]

theorem agreeByOneBranch {a b c f : Table n} {d : Nat}
    (h : Agree d (.fork a b) (.fork c f)) :
    (a = c → Agree d b f) ∧ (b = f → Agree d a c) := by
  constructor
  · intro ha q e
    have x := h (.off q) e
    simp only [hits, ha] at x
    omega
  · intro hb q e
    have x := h (.off q) e
    simp only [hits, hb] at x
    omega

/-- A surviving discrepancy after all degree-d observations needs at least
2^d columns on each side. -/
theorem discrepancyWidth {a b : Table n} {d : Nat} (h : Agree d a b)
    (ne : a ≠ b) : 2^d ≤ width a := by
  induction n generalizing d with
  | zero =>
    cases a; cases b
    have e := sameWidth h
    simp only [width] at e
    exact False.elim (ne (congrArg Table.leaf e))
  | succ n ih =>
    cases d with
    | zero =>
      have hw : width a ≠ 0 := by
        intro x
        exact ne (zeroWidth x ((sameWidth h).symm.trans x))
      simp only [Nat.pow_zero]
      omega
    | succ d =>
      cases a with
      | fork a₀ a₁ =>
        cases b with
        | fork b₀ b₁ =>
          by_cases l : a₀ = b₀
          · have r : a₁ ≠ b₁ := fun r => ne (bothArgs Table.fork l r)
            have y := ih ((agreeByOneBranch h).1 l) r
            simp only [width]
            omega
          by_cases r : a₁ = b₁
          · have x := ih ((agreeByOneBranch h).2 r) l
            simp only [width]
            omega
          have x := ih (restrictCounts h).1 l
          have y := ih (restrictCounts h).2 r
          rw [width, Nat.pow_succ]
          omega

theorem identifyByMoments {a b : Table n} {d : Nat}
    (h : MomentAgree d a b) (small : width a < 2^d) : a = b := by
  apply Classical.byContradiction
  intro ne
  have low := discrepancyWidth (moment_equiv.mp h) ne
  omega

/-- The local thinness condition used in the last-panel argument.
It suffices to check all unchanged rows in a cell, as made explicit below. -/
def Thin (q : Nat) : {n : Nat} → Table n → Prop
  | _, .leaf _ => True
  | _, .fork a b =>
      (width a < q ∨ width b < q) ∧ Thin q a ∧ Thin q b

theorem identifyThin {a b : Table n} {d : Nat}
    (h : Agree (d+1) a b) (thin : Thin (2^d) a) : a = b := by
  induction n with
  | zero =>
    cases a; cases b
    exact congrArg Table.leaf (sameWidth h)
  | succ n ih =>
    cases a with
    | fork a₀ a₁ =>
      cases b with
      | fork b₀ b₁ =>
        obtain ⟨small, p, q⟩ := thin
        cases small with
        | inl x =>
          have l : a₀ = b₀ := identifyByMoments (moment_equiv.mpr (restrictCounts h).1) x
          exact bothArgs Table.fork l (ih ((agreeByOneBranch h).1 l) q)
        | inr y =>
          have r : a₁ = b₁ := identifyByMoments (moment_equiv.mpr (restrictCounts h).2) y
          exact bothArgs Table.fork (ih ((agreeByOneBranch h).2 r) p) r


theorem hits_le (a : Table n) (q : Sel n) : hits a q ≤ width a := by
  induction a with
  | leaf k => cases q; exact Nat.le_refl k
  | fork a b ia ib =>
    cases q with
    | off q => exact Nat.add_le_add (ia q) (ib q)
    | on q =>
      have x := ia q
      simp only [hits, width]
      omega

/-- A surviving row is balanced at scale q if each sign occurs at least q times. -/
def Balanced (q : Nat) (a : Table n) : Prop :=
  ∃ s : Sel n, degree s = 1 ∧ q ≤ hits a s ∧ q + hits a s ≤ width a

theorem unbalancedThin (q : Nat) (a : Table n) (h : ¬ Balanced q a) :
    Thin q a := by
  induction a with
  | leaf k => exact True.intro
  | fork a b ia ib =>
    refine ⟨?_, ia ?_, ib ?_⟩
    · by_cases ha : width a < q
      · exact Or.inl ha
      right
      apply Classical.byContradiction
      intro hb
      apply h
      refine ⟨.on (blank _), ?_, ?_, ?_⟩
      · simp only [degree, degree_blank]
      · rw [hits, hits_blank]
        omega
      · rw [hits, hits_blank, width]
        omega
    · rintro ⟨s, es, l, r⟩
      have y := hits_le b s
      apply h
      refine ⟨.off s, es, ?_, ?_⟩ <;> simp only [hits, width] <;> omega
    · rintro ⟨s, es, l, r⟩
      have x := hits_le a s
      apply h
      refine ⟨.off s, es, ?_, ?_⟩ <;> simp only [hits, width] <;> omega

theorem width_fuse (a b : Table n) : width (fuse a b) = width a + width b := by
  have e := fuse_hits a b (blank n)
  simpa only [hits_blank] using e

theorem balanced_fuse {a : Table n} {q : Nat} (h : Balanced q a)
    (b : Table n) : Balanced q (fuse a b) := by
  obtain ⟨s, es, l, r⟩ := h
  have y := hits_le b s
  refine ⟨s, es, ?_, ?_⟩ <;> simp only [fuse_hits, width_fuse] <;> omega

/-- Track the ancestor of a final cell on the surviving nonpivot coordinates.
Fusing the chosen child and its siblings gives the parent. A balanced row in
the parent requires losing at least q columns to the siblings. -/
inductive Path (q : Nat) : Nat → Table n → Table n → Prop
  | here (a : Table n) : Path q 0 a a
  | step {steps : Nat} {child final : Table n} (others : Table n)
      (charge : Balanced q (fuse child others) → q ≤ width others)
      (rest : Path q steps child final) :
      Path q (steps+1) (fuse child others) final

theorem pathLoss {a b : Table n} {q steps : Nat}
    (path : Path q steps a b) (hb : Balanced q b) :
    Balanced q a ∧ width b + q*steps ≤ width a := by
  induction path with
  | here x => exact ⟨hb, by simp⟩
  | step others charge rest ih =>
    specialize ih hb
    have hp := balanced_fuse ih.1 others
    have hc := charge hp
    refine ⟨hp, ?_⟩
    rw [width_fuse, Nat.mul_succ]
    have hl := ih.2
    omega

/-- How many experiments, §3.6. Each cell consistent on moments through
degree d+1 is unique after the prescribed sequence of charged refinements.
Here steps = r-1 and d+1 = h. -/
theorem finalPanel {a b c : Table n} {d steps : Nat}
    (path : Path (2^d) steps a b)
    (budget : width a < (2^d)*(steps+2))
    (answers : MomentAgree (d+1) b c) : b = c := by
  have h := moment_equiv.mp answers
  by_cases small : Balanced (2^d) b
  · have loss := (pathLoss path small).2
    apply identifyByMoments answers
    rw [Nat.pow_succ]
    rw [Nat.mul_add] at budget
    omega
  exact identifyThin h (unbalancedThin _ _ small)

/-- Unnormalized saving. The accumulators i and j record prior negative
and positive weights. A test uses unit weight on each selected row. -/
def saving : {n : Nat} → Table n → Sel n → Nat → Nat → Nat
  | _, .leaf m, .base, i, j => m * min i j
  | _, .fork a b, .off q, i, j => saving a q i j + saving b q i j
  | _, .fork a b, .on q, i, j => saving a q (i+1) j + saving b q i (j+1)

theorem saturated (a : Table n) (q : Sel n) (i j : Nat)
    (enough : i + degree q ≤ j) : saving a q i (j+1) = saving a q i j := by
  induction a generalizing i j with
  | leaf m =>
    cases q
    simp only [degree] at enough
    simp only [saving, Nat.min_eq_left (show i ≤ j+1 by omega),
      Nat.min_eq_left (show i ≤ j by omega)]
  | fork a b ha hb =>
    cases q with
    | off q => exact bothArgs Nat.add (ha q i j enough) (hb q i j enough)
    | on q =>
      simp only [degree] at enough
      exact bothArgs Nat.add (ha q (i+1) j (by omega)) (hb q i (j+1) (by omega))

/-- A discrete derivative of saving evaluates a conjunction count. -/
theorem boundary (a : Table n) (q : Sel n) (i j : Nat)
    (edge : i + degree q = j+1) :
    saving a q i (j+1) = saving a q i j + hits a q := by
  induction a generalizing i j with
  | leaf m =>
    cases q
    simp only [degree, Nat.add_zero] at edge
    subst i
    simp [saving, hits, Nat.mul_succ]
  | fork a b ha hb =>
    cases q with
    | off q =>
      have ea := ha q i j edge
      have eb := hb q i j edge
      simp only [saving, hits]
      omega
    | on q =>
      simp only [degree] at edge
      have ea := ha q (i+1) j (by omega)
      have eb := saturated b q i (j+1) (by omega)
      simp only [saving, hits]
      omega

/-- It is enough to inspect two loads of the same anchor for each nonempty set. -/
def Panel (d : Nat) (a b : Table n) : Prop :=
  ∀ q : Sel n, degree q ≤ d → ∀ i, degree q = i+1 →
    saving a q 0 i = saving b q 0 i ∧ saving a q 0 (i+1) = saving b q 0 (i+1)

theorem panelCounts {a b : Table n} {d : Nat}
    (same : width a = width b) (h : Panel d a b) : Agree d a b := by
  intro q e
  cases hx : degree q with
  | zero => rw [zeroSel a q hx, zeroSel b q hx, same]
  | succ k =>
    obtain ⟨h₀,h₁⟩ := h q e k hx
    have la := boundary a q 0 k (by omega)
    have lb := boundary b q 0 k (by omega)
    omega

theorem panelSufficient {a b : Table n} {d : Nat}
    (same : width a = width b) (small : width a < 2^d) (h : Panel d a b) :
    a = b := identifyByMoments (moment_equiv.mpr (panelCounts same h)) small


/-! ## Exact uniform probes, including the half-bit separation
The alternating coefficient can be bounded without factorials. Its two
recursion branches add in the correct sign on the even parity lattice.
-/

def alt : Nat → Nat → Nat → Int
  | 0, i, j => (min i j : Nat)
  | m+1, i, j => alt m (i+1) j - alt m i (j+1)

def orient : Nat → Int → Int
  | 0, z => z
  | n+1, z => -orient n z

theorem orient_sub (n : Nat) (a b : Int) :
    orient n (a-b) = orient n a - orient n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [orient, ih]
    omega

theorem orient_abs (n : Nat) (v : Int) :
    orient n v = v ∨ orient n v = -v := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih => rw [orient]; omega

theorem alt_outside (m i j : Nat) (h : i + m + 2 ≤ j ∨ j + m + 2 ≤ i) :
    alt (m+2) i j = 0 := by
  induction m generalizing i j with
  | zero =>
    simp only [alt]
    omega
  | succ m ih =>
    rw [show m.succ+2 = (m+2)+1 by omega, alt, ih _ _ (by omega), ih _ _ (by omega)]
    rfl

theorem alt_inside (m a b i j : Nat) (hm : m = a+b) (h : i+a = j+b) :
    orient b (alt (m+2) i j) + 2 * ((min a b : Nat) : Int) + 2 ≤ 0 := by
  induction m generalizing a b i j with
  | zero =>
    have ea : a = 0 := by omega
    have eb : b = 0 := by omega
    subst a; subst b
    simp only [orient, alt]
    omega
  | succ m ih =>
    rw [show m.succ+2 = (m+2)+1 by omega, alt, orient_sub]
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        have e := ih 0 b i (j+1) (by omega) (by omega)
        rw [alt_outside m (i+1) j (by omega)]
        have z := orient_abs (b+1) 0
        rw [show orient (b+1) (alt (m+2) i (j+1)) = -orient b (alt (m+2) i (j+1)) from rfl]
        omega
    | succ a =>
      have e := ih a b (i+1) j (by omega) (by omega)
      cases b with
      | zero =>
        rw [alt_outside m i (j+1) (by omega)]
        have z := orient_abs 0 0
        omega
      | succ b =>
        have f := ih (a+1) b i (j+1) (by omega) (by omega)
        rw [show orient (b+1) (alt (m+2) i (j+1)) = -orient b (alt (m+2) i (j+1)) from rfl]
        omega

/-- Half-bit per instance spacing for a nonzero top discrepancy.
An odd degree takes one extra anchor instance. -/
theorem alt_spacing {r : Nat} (hr : 0 < r) :
    r + r%2 ≤ 2 * (alt r 0 (r%2)).natAbs := by
  by_cases small : r = 1
  · subst r; decide
  by_cases even : r%2 = 0
  · let k := (r-2)/2
    have ep : r = k+k+2 := by dsimp [k]; omega
    have h := alt_inside (k+k) k k 0 0 rfl rfl
    have s := orient_abs k (alt (k+k+2) 0 0)
    rw [even, ep]
    omega
  · have odd : r%2 = 1 := by omega
    let k := (r-3)/2
    have ep : r = (k+1)+k+2 := by dsimp [k]; omega
    have h := alt_inside ((k+1)+k) (k+1) k 0 1 rfl (by omega)
    have s := orient_abs k (alt ((k+1)+k+2) 0 1)
    rw [odd, ep]
    omega

theorem fuse_saving (a b : Table n) (q : Sel n) (i j : Nat) :
    saving (fuse a b) q i j = saving a q i j + saving b q i j := by
  induction a generalizing i j with
  | leaf x => cases b; cases q; simp only [fuse, saving, Nat.add_mul]
  | fork a₀ a₁ ia ib =>
    cases b with
    | fork b₀ b₁ =>
      cases q <;> simp only [fuse, saving, ia, ib] <;> omega

theorem coefficient (a b : Table n) (q : Sel n) (i j : Nat)
    (lower : ∀ s, degree s < degree q → hits a s = hits b s) :
    (saving a q i j : Int) - saving b q i j =
      ((hits a q : Int) - hits b q) * alt (degree q) i j := by
  induction n generalizing i j with
  | zero =>
    cases a; cases b; cases q
    simp only [saving, hits, degree, alt, Int.natCast_mul, Int.sub_mul]
  | succ n ih =>
    cases a with
    | fork a₀ a₁ =>
      cases b with
      | fork b₀ b₁ =>
        cases q with
        | off q =>
          have h := ih (fuse a₀ a₁) (fuse b₀ b₁) q i j (by
            intro s e
            rw [fuse_hits, fuse_hits]
            exact lower (.off s) e)
          rw [fuse_saving, fuse_saving, fuse_hits, fuse_hits] at h
          exact h
        | on q =>
          have h₀ := ih a₀ b₀ q (i+1) j (by
            intro s e
            exact lower (.on s) (Nat.succ_lt_succ e))
          have h₁ := ih a₁ b₁ q i (j+1) (by
            intro s e
            have h := lower (.off s) (Nat.lt_succ_of_lt e)
            have h' := lower (.on s) (Nat.succ_lt_succ e)
            simp only [hits] at h h'
            omega)
          have e := lower (.off q) (Nat.lt_succ_self (degree q))
          simp only [hits] at e
          have rev : (hits a₁ q : Int) - hits b₁ q =
              -((hits a₀ q : Int) - hits b₀ q) := by omega
          rw [rev, Int.neg_mul] at h₁
          simp only [saving, hits, degree, alt, Int.natCast_add, Int.mul_sub]
          omega


/-- If all uniform probes through order k differ strictly less than half
a bit per instance, every moment of rounded-up order at most k is fixed. -/
def CloseProbes (k : Nat) (a b : Table n) : Prop :=
  ∀ q : Sel n, 0 < degree q → degree q + degree q%2 ≤ k →
    2 * ((saving a q 0 (degree q%2) : Int) -
      saving b q 0 (degree q%2)).natAbs < degree q + degree q%2

theorem recover {a b : Table n} {d k : Nat} (same : width a = width b)
    (obs : CloseProbes k a b) (budget : d + d%2 ≤ k) : Agree d a b := by
  induction d with
  | zero =>
    intro q e
    have x : degree q = 0 := by omega
    rw [zeroSel a q x, zeroSel b q x, same]
  | succ d ih =>
    specialize ih (by omega)
    intro q e
    by_cases low : degree q ≤ d
    · exact ih q low
    have close := obs q (by omega) (by omega)
    rw [coefficient a b q 0 (degree q%2) (by
      intro s es
      exact ih s (by omega)), Int.natAbs_mul] at close
    have gap := alt_spacing (r := degree q) (by omega)
    apply Classical.byContradiction
    intro diff
    have hn : 1 ≤ ((hits a q : Int) - hits b q).natAbs := by omega
    have hp := Nat.mul_le_mul_right (alt (degree q) 0 (degree q%2)).natAbs hn
    rw [Nat.one_mul] at hp
    omega

theorem uniformIdentification {a b : Table n} {d : Nat}
    (same : width a = width b) (small : width a < 2^d)
    (obs : CloseProbes (d + d%2) a b) : a = b :=
  identifyByMoments (moment_equiv.mpr (recover same obs (Nat.le_refl _))) small

/-- Arbitrary nonnegative integer multiplicities. A use node contributes
w+1 copies, and the skip node contributes zero. -/
inductive Load : Nat → Type where
  | base : Load 0
  | skipRow {n : Nat} : Load n → Load (n+1)
  | useRow {n : Nat} : Nat → Load n → Load (n+1)

def sel : {n : Nat} → Load n → Sel n
  | _, .base => .base
  | _, .skipRow x => .off (sel x)
  | _, .useRow _ x => .on (sel x)

def weighted : {n : Nat} → Table n → Load n → Nat → Nat → Nat
  | _, .leaf m, .base, i, j => m * min i j
  | _, .fork a b, .skipRow x, i, j => weighted a x i j + weighted b x i j
  | _, .fork a b, .useRow w x, i, j =>
      weighted a x (i+w+1) j + weighted b x i (j+w+1)

def altW : {n : Nat} → Load n → Nat → Nat → Int
  | _, .base, i, j => (min i j : Nat)
  | _, .skipRow x, i, j => altW x i j
  | _, .useRow w x, i, j => altW x (i+w+1) j - altW x i (j+w+1)

theorem altW_symmetry (x : Load n) (i j : Nat) :
    (degree (sel x)%2 = 0 → altW x i j = altW x j i) ∧
    (degree (sel x)%2 = 1 → altW x i j = - altW x j i) := by
  induction x generalizing i j with
  | base =>
    simp only [sel, degree, altW]
    omega
  | skipRow x ih => exact ih i j
  | useRow w x ih =>
    obtain ⟨h₁,h₂⟩ := ih (i+w+1) j
    obtain ⟨h₃,h₄⟩ := ih i (j+w+1)
    simp only [sel, degree, altW]
    constructor <;> intro e <;> omega

theorem fuse_weighted (a b : Table n) (x : Load n) (i j : Nat) :
    weighted (fuse a b) x i j = weighted a x i j + weighted b x i j := by
  induction a generalizing i j with
  | leaf l => cases b; cases x; simp only [fuse, weighted, Nat.add_mul]
  | fork a₀ a₁ ia ib =>
    cases b with
    | fork b₀ b₁ =>
      cases x <;> simp only [fuse, weighted, ia, ib] <;> omega

theorem weightedCoefficient (a b : Table n) (x : Load n) (i j : Nat)
    (lower : ∀ s, degree s < degree (sel x) → hits a s = hits b s) :
    (weighted a x i j : Int) - weighted b x i j =
      ((hits a (sel x) : Int) - hits b (sel x)) * altW x i j := by
  induction n generalizing i j with
  | zero =>
    cases a; cases b; cases x
    simp only [weighted, hits, sel, altW, Int.natCast_mul, Int.sub_mul]
  | succ n ih =>
    cases a with
    | fork a₀ a₁ =>
      cases b with
      | fork b₀ b₁ =>
        cases x with
        | skipRow x =>
          have h := ih (fuse a₀ a₁) (fuse b₀ b₁) x i j (by
            intro s e
            rw [fuse_hits, fuse_hits]
            exact lower (.off s) e)
          rw [fuse_weighted, fuse_weighted, fuse_hits, fuse_hits] at h
          exact h
        | useRow w x =>
          have h₀ := ih a₀ b₀ x (i+w+1) j (by
            intro s e
            exact lower (.on s) (Nat.succ_lt_succ e))
          have h₁ := ih a₁ b₁ x i (j+w+1) (by
            intro s e
            have h := lower (.off s) (Nat.lt_succ_of_lt e)
            have h' := lower (.on s) (Nat.succ_lt_succ e)
            simp only [hits] at h h'
            omega)
          have e := lower (.off (sel x)) (Nat.lt_succ_self (degree (sel x)))
          simp only [hits] at e
          have rev : (hits a₁ (sel x) : Int) - hits b₁ (sel x) =
              -((hits a₀ (sel x) : Int) - hits b₀ (sel x)) := by omega
          rw [rev, Int.neg_mul] at h₁
          simp only [weighted, hits, sel, altW, Int.natCast_add, Int.mul_sub]
          omega

/-- A weighted separation with at most k names implies a half-bit uniform
separation of order at most k. In contrapositive form. The optional anchor
costs one name exactly when its multiplicity j is positive. -/
theorem noHiddenMixture {a b : Table n} {k : Nat}
    (same : width a = width b) (obs : CloseProbes k a b)
    (x : Load n) (j : Nat) (size : degree (sel x) + (if j = 0 then 0 else 1) ≤ k) :
    weighted a x 0 j = weighted b x 0 j := by
  have lower : ∀ s, degree s < degree (sel x) → hits a s = hits b s := by
    intro s es
    exact recover (d := degree s) same obs (by omega) s (Nat.le_refl _)
  have e := weightedCoefficient a b x 0 j lower
  by_cases h : degree (sel x) + degree (sel x)%2 ≤ k
  · have z := recover same obs h (sel x) (Nat.le_refl _)
    rw [z, Int.sub_self, Int.zero_mul] at e
    omega
  have j0 : j = 0 := by split at size <;> omega
  subst j
  have anti := (altW_symmetry x 0 0).2 (by omega)
  rw [show altW x 0 0 = 0 by omega, Int.mul_zero] at e
  omega


/-! ## Sharp obstruction and padding -/

/-- Two histograms of opposite parity. At zero coordinates one of the
parity classes consists of the single empty pattern. -/
def parityPair : (n : Nat) → Table n × Table n
  | 0 => (.leaf 1, .leaf 0)
  | k+1 =>
    let p := parityPair k
    (.fork p.1 p.2, .fork p.2 p.1)

def allRows : (n : Nat) → Sel n
  | 0 => .base
  | k+1 => .on (allRows k)

theorem degree_all (n : Nat) : degree (allRows n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [allRows, degree, ih]

theorem parityWidth (m : Nat) :
    width (parityPair (m+1)).1 = 2^m ∧ width (parityPair (m+1)).2 = 2^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [parityPair, Nat.pow_succ]
    simp only [width, ih.1, ih.2]
    constructor <;> omega

theorem parityDifference (m : Nat) :
    hits (parityPair m).1 (allRows m) = 1 ∧ hits (parityPair m).2 (allRows m) = 0 := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih => exact ih

theorem parityLower (m : Nat) (s : Sel m) (small : degree s < m) :
    hits (parityPair m).1 s = hits (parityPair m).2 s := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases s with
    | off s => rw [parityPair]; simp only [hits, Nat.add_comm]
    | on s =>
      have h : degree s < m := by simp only [degree] at small; omega
      exact ih s h

/-- Parity alternatives of equal size with arbitrary common padding.
At odd h, the first witness uses the additional anchor name. At even h,
it already exists on h names without the anchor. -/
theorem sharpPair (m : Nat) (padding : Table (m+1)) :
    ∃ a b : Table (m+1),
      width a = 2^m + width padding ∧ width b = 2^m + width padding ∧
      (∀ x : Load (m+1), ∀ j : Nat,
        degree (sel x) + (if j = 0 then 0 else 1) < m+1+(m+1)%2 →
        weighted a x 0 j = weighted b x 0 j) ∧
      m+1+(m+1)%2 ≤ 2 * ((saving a (allRows _) 0 ((m+1)%2) : Int) -
        saving b (allRows _) 0 ((m+1)%2)).natAbs := by
  let a := fuse (parityPair (m+1)).1 padding
  let b := fuse (parityPair (m+1)).2 padding
  have lower : ∀ s, degree s < m+1 → hits a s = hits b s := by
    intro s e
    simp only [a,b,fuse_hits,parityLower (m+1) s e]
  refine ⟨a, b, ?_, ?_, ?_, ?_⟩
  · rw [width_fuse, (parityWidth m).1]
  · rw [width_fuse, (parityWidth m).2]
  · intro x j e
    have h := weightedCoefficient a b x 0 j (by
      intro s es
      exact lower s (by omega))
    by_cases hs : degree (sel x) < m+1
    · rw [lower _ hs, Int.sub_self, Int.zero_mul] at h
      omega
    have j0 : j = 0 := by split at e <;> omega
    subst j
    have anti := (altW_symmetry x 0 0).2 (by omega)
    rw [show altW x 0 0 = 0 by omega, Int.mul_zero] at h
    omega
  · have delta : (hits a (allRows _) : Int) - hits b (allRows _) = 1 := by
      simp only [a,b,fuse_hits,(parityDifference (m+1)).1,(parityDifference (m+1)).2]
      omega
    rw [coefficient a b (allRows _) 0 ((m+1)%2) (by rw [degree_all]; exact lower),
      degree_all, delta, Int.one_mul]
    exact alt_spacing (Nat.succ_pos _)




/-! ## The smaller of the width and name thresholds -/

theorem exhaustive {a b : Table n} (h : Agree n a b) : a = b := by
  induction n with
  | zero =>
    cases a; cases b
    have e := sameWidth h
    simp only [width] at e
    exact congrArg Table.leaf e
  | succ n ih =>
    cases a with
    | fork a₀ a₁ =>
      cases b with
      | fork b₀ b₁ =>
        exact bothArgs Table.fork (ih (restrictCounts h).1) (ih (restrictCounts h).2)

/-- Each probe may have its own positive denominator. Recorded values
are total savings. Error below 1/4 per instance thus allows a total
error strictly below one quarter of the even size of that probe. -/
def Consistent (k : Nat) (a : Table n) (num : Sel n → Int) (den : Sel n → Nat) : Prop :=
  ∀ q : Sel n, 0 < degree q → degree q + degree q%2 ≤ k →
    4 * (num q - den q * (saving a q 0 (degree q%2) : Int)).natAbs <
      den q * (degree q + degree q%2)

theorem sharedRecord {a b : Table n} {k : Nat} {num : Sel n → Int} {den : Sel n → Nat}
    (ha : Consistent k a num den) (hb : Consistent k b num den) : CloseProbes k a b := by
  intro q pos size
  have ea := ha q pos size
  have eb := hb q pos size
  have scaled : 2 * ((den q : Int) *
      ((saving a q 0 (degree q%2) : Int) - saving b q 0 (degree q%2))).natAbs <
      den q * (degree q + degree q%2) := by
    rw [Int.mul_sub]
    omega
  rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_left_comm] at scaled
  exact Nat.lt_of_mul_lt_mul_left scaled

/-- Recovery at the smaller of the two even thresholds. There are n+1
names including the anchor. The customary width parameter is the least
d such that K < 2^d. -/
theorem noisyIdentification {a b : Table n} {d : Nat} {num : Sel n → Int} {den : Sel n → Nat}
    (same : width a = width b) (small : width a < 2^d)
    (ha : Consistent (min (d+d%2) (n+n%2)) a num den)
    (hb : Consistent (min (d+d%2) (n+n%2)) b num den) : a = b := by
  have obs := sharedRecord ha hb
  by_cases e : d + d%2 ≤ n + n%2
  · rw [Nat.min_eq_left e] at obs
    exact uniformIdentification same small obs
  · exact exhaustive (recover same obs (by omega))

end Distinctions.Identification
