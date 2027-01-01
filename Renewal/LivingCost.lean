module

public import LivingRing

@[expose] public section

/-!
# How many times must an empty station change its order?

Two costs are kept separate. A redraw changes the order of a newly
vacant station. A suspended obligation buys one unit of cut slack. A
mixed, perfectly functioning ring requires at least two redraws per
period of the occupied roles. This rate is attained for every size
with at least two occupied slots. If cut slack is allowed, the sum of
the two costs still grows linearly when activity remains mixed.

The counts measure service defects and changes of order. Assigning
energy, computation time or physical wear to either needs a separate
model.
-/
namespace LivingRing

/-- Charges on the half-open window starting at a with length k. -/
def charge (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => charge f a k + f (a+k)

def flips (w : Word) (t : Nat) := change (w t) (w (t+1))

theorem split_charge (f : Nat → Nat) (a i j : Nat) :
    charge f a (i+j) = charge f a i + charge f (a+i) j := by
  induction j with
  | zero => simp [charge]
  | succ j ih => rw [Nat.add_succ,charge,ih,charge,Nat.add_assoc,Nat.add_assoc]

theorem charge_move (f : Nat → Nat) (a k : Nat) :
    charge f (a+1) k + f a = charge f a k + f (a+k) := by
  have q := split_charge f a 1 k
  rw [Nat.add_comm 1 k,charge,show charge f a 1 = f a by simp [charge]] at q
  omega

theorem repeat_charge (f : Nat → Nat) (p : Nat) (r : ∀ t, f (t+p) = f t)
    (a k : Nat) : charge f a (p*k) = k * charge f 0 p := by
  have same (b : Nat) : charge f b p = charge f 0 p := by
    induction b with
    | zero => rfl
    | succ b ih =>
      have q := charge_move f b p
      rw [r,ih] at q
      omega
  induction k with
  | zero => simp [charge]
  | succ k ih => rw [Nat.mul_succ,split_charge,ih,same (a+p*k),Nat.succ_mul]

theorem low_charge (f : Nat → Nat) (p c : Nat)
    (bound : ∀ t, c ≤ charge f t p) (a k : Nat) :
    k*c ≤ charge f a (p*k) := by
  induction k with
  | zero => simp [charge]
  | succ k ih =>
    rw [Nat.mul_succ,split_charge,Nat.succ_mul]
    exact Nat.add_le_add ih (bound _)

theorem sign_triangle (a b c : Bool) : change a c ≤ change a b + change b c := by
  cases a <;> cases b <;> cases c <;> decide

theorem change_charge (w : Word) (a k : Nat) :
    change (w a) (w (a+k)) ≤ charge (flips w) a k := by
  induction k with
  | zero => simp [charge,change]
  | succ k ih =>
    rw [charge,← Nat.add_assoc]
    exact Nat.le_trans (sign_triangle _ _ _) (Nat.add_le_add_right ih _)

theorem periodic_mod {p : Nat} {w : Word} (r : repeats w p) (t : Nat) :
    w t = w (t%p) := by
  have mult (k : Nat) : w (t%p+p*k) = w (t%p) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,r,ih]
  simpa only [Nat.mod_add_div] using mult (t / p)

/-- Every mixed word pays for both leaving and returning to its
initial sign in each period. -/
theorem two_changes {p : Nat} {w : Word}
    (r : repeats w p) (hp : 0 < p) (m : mixed w) :
    2 ≤ charge (flips w) 0 p := by
  have different : ∃ t, w t ≠ w 0 := by
    obtain ⟨i,j,e⟩ := m
    by_cases a : w i = w 0
    · exact ⟨j,fun b => e (a.trans b.symm)⟩
    exact ⟨i,a⟩
  obtain ⟨t,d⟩ := different
  rw [periodic_mod r t] at d
  let k := t%p
  have small : k < p := Nat.mod_lt _ hp
  have first := change_charge w 0 k
  have last := change_charge w k (p-k)
  have eq := split_charge (flips w) 0 k (p-k)
  rw [Nat.add_sub_of_le (Nat.le_of_lt small),Nat.zero_add] at eq
  rw [Nat.zero_add] at first
  rw [Nat.add_sub_of_le (Nat.le_of_lt small),show w p = w 0 by simpa using r 0] at last
  have a : w k ≠ w 0 := d
  simp only [change,ite_eq_right a,ite_eq_right (Ne.symm a)] at first last
  omega

variable {n : Nat} {s : Orders}

theorem redraw_period (h : Retains n s) (p : perfect n s) (t : Nat) :
    redraw s (t+(n+1)) = redraw s t := by
  have e := (service_period h).mp p
  rw [redraw_on_success h p,redraw_on_success h p,e,
    show t+(n+1)+1=t+1+(n+1) by omega,e]

/-- Any starting age and any number of complete periods. -/
theorem redraw_lower (h : Retains n s) (p : perfect n s) (m : mixed (word s))
    (a k : Nat) : k*2 ≤ charge (redraw s) a ((n+1)*k) := by
  rw [repeat_charge _ _ (redraw_period h p)]
  apply Nat.mul_le_mul_left
  have eq : redraw s = flips (word s) := funext (redraw_on_success h p)
  rw [eq]
  exact two_changes ((service_period h).mp p) (by omega) m

/-- The single pulse pays exactly once on its way out and once back. -/
theorem pulse_changes (hn : 0 < n) : charge (flips (pulse n)) 0 (n+1) = 2 := by
  have interior (i : Nat) (hi : i ≤ n) (pos : 0 < i) : pulse n i = false := by
    simp [pulse,Nat.mod_eq_of_lt (show i<n+1 by omega),Nat.ne_of_gt pos]
  have one (i : Nat) (hi : i < n) : charge (flips (pulse n)) 0 (i+1) = 1 := by
    induction i with
    | zero => simp [charge,flips,interior 1 hn (by decide),change,pulse,Nat.ne_of_gt hn]
    | succ i ih =>
      rw [charge,ih (by omega),Nat.zero_add,flips,interior _ (by omega) (by omega),
        interior _ (by omega) (by omega)]
      rfl
  have a : charge (flips (pulse n)) 0 n = 1 := by
    simpa [Nat.sub_add_cancel hn] using one (n-1) (by omega)
  rw [charge,a,Nat.zero_add,flips,interior n (by omega) hn]
  simp [pulse,change]

theorem redraw_attained (hn : 0 < n) :
    ∃ a, Retains n a ∧ perfect n a ∧ mixed (word a) ∧
      ∀ t k, charge (redraw a) t ((n+1)*k) = k*2 := by
  obtain ⟨a,h,p,e⟩ := realize_word _ _ (pulse_repeats n)
  refine ⟨a,h,p,e.symm ▸ pulse_mixed hn,?_⟩
  intro t k
  have eq : redraw a = flips (word a) := funext (redraw_on_success h p)
  rw [repeat_charge _ _ (redraw_period h p),eq,e,pulse_changes hn]

/-- A disagreement between successive donors requires either a
redraw of the vacated site now or slack on the next pair of cuts. -/
theorem next_donor (s : Orders) {t k : Nat} (h : capacity n s (t+1) k) :
    flips (word s) t ≤ redraw s t + k := by
  have e := (capacity_iff _ _ _ _).mp h
  rw [show change (s (t+1) 1) (s (t+1) 0) = change (s (t+1) 0) (s (t+1) 1)
    by simp [change,eq_comm]] at e
  exact Nat.le_trans (sign_triangle _ _ _) (Nat.add_le_add_left e _)

theorem slack_span (k : Nat → Nat) (bound : ∀ t, capacity n s t (k t)) (a j : Nat) :
    change (word s a) (word s (a+j)) ≤
      charge (redraw s) a j + charge k (a+1) j := by
  apply Nat.le_trans (change_charge _ _ _)
  induction j with
  | zero => simp [charge]
  | succ j ih =>
    have step := next_donor s (bound (a+j+1))
    rw [charge,charge,charge,show a+1+j=a+j+1 by omega]
    omega

/-- At the start of each counted block, at least two occupied stations
have different orders. Their distance to the vacancy is at most n+1. -/
def occupiedSplit (n : Nat) (s : Orders) (t : Nat) :=
  ∃ i, i ≤ n ∧ s t (i+1) ≠ s t 1

theorem mixed_block (h : Retains n s) (k : Nat → Nat) (bound : ∀ t, capacity n s t (k t))
    (a : Nat) (d : occupiedSplit n s a) :
    1 ≤ charge (redraw s) a n + charge k (a+1) n := by
  obtain ⟨i,hi,d⟩ := d
  rw [read_slot h a i hi] at d
  have e := slack_span k bound a i
  have diff : word s a ≠ word s (a+i) := Ne.symm d
  simp only [change,ite_eq_right diff] at e
  have u := split_charge (redraw s) a i (n-i)
  have v := split_charge k (a+1) i (n-i)
  rw [Nat.add_sub_of_le hi] at u v
  omega

/-- Persistent spatial disagreement has a linear cost even if the two
banks may sometimes exceed capacity. Redraws are billed from a and
slack from a+1, so no round of either kind is charged twice. -/
theorem continuing_split (h : Retains n s) (k : Nat → Nat) (bound : ∀ t, capacity n s t (k t))
    (a b : Nat) (d : ∀ j, j < b → occupiedSplit n s (a+n*j)) :
    b ≤ charge (redraw s) a (n*b) + charge k (a+1) (n*b) := by
  induction b with
  | zero => exact Nat.zero_le _
  | succ b ih =>
    have prev := ih (fun j hj => d j (by omega))
    have now := mixed_block h k bound _ (d b (by omega))
    rw [Nat.mul_succ,split_charge,split_charge k,show a+1+n*b=a+n*b+1 by omega]
    omega

end LivingRing
