module

public import RoomCut

@[expose] public section

/-!
# From endpoint menus to the cost of nonhexagonal faces

The service model has one job per dart. Recipients distinguish slots.
The face decomposition and Euler count are hypotheses. Work counts
the lengths of both offers, before dividing by twice the job count.
-/
namespace RoomShape
open Seed RoomCut

def off (m : Int) := if m = 6 then (0:Int) else m
def beyond (h m : Int) := if m > 2*h then (1:Int) else 0

variable {I V : Type} [DecidableEq V] {g : Market I V}

structure Service (g : Market I V) where
  bodies : Int
  chi : Int
  faces : List Int
  length : I → Int
  darts : ∀ f : Int → Int,
    S g.jobs (fun i => f (length i)) = S faces (fun m => m*f m)
  cubic : (g.jobs.length:Int) = 3*bodies
  euler : 2*(faces.length:Int) = bodies + 2*chi
  connected : chi ≤ 2
  a : I → Int
  b : I → Int
  left : I → V
  right : I → V
  first : ∀ i, g.allowed i (left i)
  second : ∀ i, g.allowed i (right i)
  winding : ∀ i, left i = right i → length i ≤ a i + b i

variable (s : Service g)
def work := S g.jobs (fun i => s.a i + s.b i)
def spare (g : Market I V) := S g.sites g.seats - g.jobs.length
def cap (h : Int) := ∀ i ∈ g.jobs, s.a i ≤ h ∧ s.b i ≤ h

omit [DecidableEq V] in
theorem total : S s.faces (fun m => m) = 3*s.bodies := by
  have t := s.darts (fun _ => 1)
  simp only [Int.mul_one] at t
  rw [sum_const,Int.mul_one,s.cubic] at t
  exact t.symm

/-- Every job on a circuit longer than twice the allowed range
uses at least one extra possible endpoint. -/
theorem long_faces (ok : fits g) {h : Int} (reach : cap s h) :
    S s.faces (fun m => m*beyond h m) ≤ spare g := by
  rw [← s.darts]
  have r := sum_le g.jobs (f := fun i => beyond h (s.length i)) (g := extra g) (by
    intro i hi
    by_cases e : s.left i = s.right i
    · have := s.winding i e
      have t := reach i hi
      simpa [beyond,show ¬s.length i > 2*h by omega] using option_lower g i
    · have := different g i _ _ (s.first i) (s.second i) e
      dsimp [beyond]; split <;> omega)
  have := budget g ok
  unfold spare
  omega

theorem range_two (ok : fits g) (reach : cap s 2) :
    s.bodies ≤ 8 + spare g := by
  have t := sum_le s.faces (f := fun m => m) (g := fun m => 4 + m*beyond 2 m)
    (by intro m _; dsimp [beyond]; split <;> simp <;> omega)
  rw [sum_add,sum_const,total] at t
  have := long_faces s ok reach
  have := s.euler
  have := s.connected
  omega

theorem range_three (ok : fits g) (reach : cap s 3) :
    S s.faces off ≤ 60 + 6*spare g := by
  have t := sum_le s.faces (f := off)
    (g := fun m => (30 - 5*m) + 6*(m*beyond 3 m))
    (by intro m _; dsimp [off,beyond]; split <;> split <;> simp <;> omega)
  rw [sum_add,sum_sub,sum_const,sum_mul,sum_mul,total] at t
  have := long_faces s ok reach
  have := s.euler
  have := s.connected
  omega

theorem square_cost (ok : fits g) (full : spare g = 0) :
    S s.faces (fun m => m*m) ≤ work s := by
  have t := s.darts (fun m => m)
  rw [← t]
  apply sum_le
  intro i hi
  exact s.winding i (saturated g ok (by unfold spare at full; omega)
    hi (s.first i) (s.second i))

theorem min_cost (ok : fits g) (full : spare g = 0) :
    18*s.bodies - 30*s.chi ≤ work s := by
  have t := sum_le s.faces (f := fun m => 11*m - 30) (g := fun m => m*m) (by
    intro m _
    have p : 0 ≤ (m-5)*(m-6) := by
      by_cases h : m ≤ 5
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact Int.mul_nonneg (by omega) (by omega)
    simp only [Int.sub_mul,Int.mul_sub] at p
    omega)
  rw [sum_sub,sum_mul,sum_const,total] at t
  have := square_cost s ok full
  have := s.euler
  omega

/-- Equality holds at each of 5, 6 and 7. The linear term in m−6
cancels against Euler curvature when summed over all faces. -/
theorem tight_face (m : Int) : off m ≤ 6*(m*m) - 71*m + 210 := by
  by_cases e : m = 6
  · subst m; decide
  have p : 0 ≤ (m-5)*(m-7) := by
    by_cases h : m ≤ 5
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  simp only [Int.sub_mul,Int.mul_sub] at p
  simp only [off,ite_eq_right e]
  omega

theorem stability (ok : fits g) (full : spare g = 0) :
    S s.faces off ≤ 6*(work s - 18*s.bodies) + 210*s.chi := by
  have t := sum_le s.faces (f := off) (g := fun m => 6*(m*m) - 71*m + 210)
    (fun m _ => tight_face m)
  rw [sum_add,sum_sub,sum_mul,sum_mul,sum_const,total] at t
  have := square_cost s ok full
  have := s.euler
  omega


def penalty (m : Int) := m*m - (11*m - 30)

theorem penalty_sign (m : Int) : 0 ≤ penalty m ∧ (penalty m = 0 → m = 5 ∨ m = 6) := by
  by_cases h : m = 5 ∨ m = 6
  · rcases h with rfl | rfl <;> decide
  have p : 0 < (m-5)*(m-6) := by
    by_cases k : m < 5
    · have t := Int.mul_pos (show 0 < 5-m by omega) (show 0 < 6-m by omega)
      simp only [Int.sub_mul,Int.mul_sub] at t ⊢
      omega
    · exact Int.mul_pos (by omega) (by omega)
  simp only [Int.sub_mul,Int.mul_sub] at p
  unfold penalty
  omega

/-- At the inventory minimum, every face has length 5 or 6, and
the pentagon count is exactly twelve. -/
theorem twelve (ok : fits g) (full : spare g = 0)
    (best : work s = 18*s.bodies - 60) :
    s.chi = 2 ∧ (∀ m ∈ s.faces, m = 5 ∨ m = 6) ∧
      S s.faces (fun m => if m = 5 then 1 else 0) = 12 := by
  have d := min_cost s ok full
  have h := s.connected
  have r := s.euler
  have low := square_cost s ok full
  have c : s.chi = 2 := by omega
  have p : S s.faces penalty ≤ 0 := by
    unfold penalty
    rw [sum_sub,sum_sub,sum_mul,sum_const,total]
    omega
  have only : ∀ m ∈ s.faces, m = 5 ∨ m = 6 := by
    intro m hm
    have a := (member_bound s.faces penalty (fun x => (penalty_sign x).1)).2 m hm
    have b := (penalty_sign m).1
    exact (penalty_sign m).2 (by omega)
  refine ⟨c,only,?_⟩
  let f : Int → Int := fun m => if m = 5 then 1 else 0
  have e : ∀ m ∈ s.faces, f m = 6 - m := by
    intro m hm
    rcases only m hm with rfl | rfl <;> decide
  have l := sum_le s.faces (f := f) (g := fun m => 6-m) (fun m hm => by rw [e m hm]; omega)
  have u := sum_le s.faces (g := f) (f := fun m => 6-m) (fun m hm => by rw [e m hm]; omega)
  rw [sum_sub,sum_const,total] at l u
  change S s.faces f = 12
  omega

end RoomShape
