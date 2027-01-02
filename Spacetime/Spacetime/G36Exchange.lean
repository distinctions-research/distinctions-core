module

public import Spacetime.Triangles

/-!
G36, Two §2. A path certificate for two separated launches.
Each site is a two-bit occupation mask (up 1, down 2). We track the
nine sites from −2 through 6. The other five sites of the 14-site ring
are fixed to up, empty, up, empty, up. No hop uses the seam.
A witness is the ordered pair of vertex sequences from the two ends,
both including the common midpoint. No sign or spectral inference here.
-/
@[expose] public section
namespace G36.Exchange
abbrev State := List Nat
abbrev Route := List State

def occupancy (v : State) := v.map (fun n => if n == 3 then 2 else if n == 0 then 0 else 1)

-- Move exactly one spin into a site missing it.
def send (a b c d : Nat) : Bool :=
  [1,2].any fun bit => (a &&& bit) == bit && (b &&& bit) == 0 &&
    c + bit == a && d == b + bit

def hop : State → State → Bool
  | a::b::xs, c::d::ys =>
    ((send a b c d || send b a d c) && xs == ys) ||
    (a == c && hop (b::xs) (d::ys))
  | _, _ => false

def words : List State :=
  [[0,1,2,1,0,1,1,1,1],
   [0,1,2,1,0,1,1,2,0],
   [0,1,2,1,0,1,2,1,0],
   [0,2,1,1,0,1,1,1,1],
   [0,2,1,1,0,1,1,2,0],
   [0,2,1,1,0,1,2,1,0],
   [0,2,1,1,1,0,1,1,1],
   [1,1,1,1,0,1,1,1,1],
   [1,1,1,1,0,1,1,2,0],
   [1,1,1,1,0,1,2,1,0],
   [1,1,1,1,1,0,1,1,1],
   [1,1,2,0,1,0,1,1,1]]

def checkHalf (start : State) (p : Route) : Bool :=
  p.length == 7 && p.head? == some start &&
  (p.all fun v => v.all (· < 4) && words.contains (occupancy v)) &&
  (p.zipWith hop p.tail).all id

def v0 : State := [0,1,3,2,0,1,1,1,2]
def v1 : State := [0,1,3,2,0,1,1,2,1]
def v2 : State := [0,1,3,2,0,1,1,3,0]
def v3 : State := [0,1,3,2,0,1,3,1,0]
def v4 : State := [0,2,3,1,0,1,1,1,2]
def v5 : State := [0,2,3,1,0,1,1,2,1]
def v6 : State := [0,2,3,1,0,1,1,3,0]
def v7 : State := [0,2,3,1,0,1,3,1,0]
def v8 : State := [0,3,1,2,0,1,1,1,2]
def v9 : State := [0,3,1,2,0,1,1,2,1]
def v10 : State := [0,3,1,2,0,1,1,3,0]
def v11 : State := [0,3,1,2,0,1,3,1,0]
def v12 : State := [0,3,1,2,1,0,1,1,2]
def v13 : State := [0,3,1,2,1,0,1,2,1]
def v14 : State := [0,3,2,1,0,1,1,1,2]
def v15 : State := [0,3,2,1,0,1,1,2,1]
def v16 : State := [0,3,2,1,0,1,1,3,0]
def v17 : State := [0,3,2,1,0,1,3,1,0]
def v18 : State := [0,3,2,1,1,0,1,1,2]
def v19 : State := [0,3,2,1,1,0,1,2,1]
def v20 : State := [1,2,1,2,0,1,1,1,2]
def v21 : State := [1,2,1,2,0,1,1,2,1]
def v22 : State := [1,2,1,2,0,1,1,3,0]
def v23 : State := [1,2,1,2,0,1,3,1,0]
def v24 : State := [1,2,1,2,1,0,1,1,2]
def v25 : State := [1,2,1,2,1,0,1,2,1]
def v26 : State := [1,2,2,1,0,1,1,1,2]
def v27 : State := [1,2,2,1,0,1,1,2,1]
def v28 : State := [1,2,2,1,0,1,1,3,0]
def v29 : State := [1,2,2,1,0,1,3,1,0]
def v30 : State := [1,2,2,1,1,0,1,1,2]
def v31 : State := [1,2,2,1,1,0,1,2,1]
def v32 : State := [1,2,3,0,1,0,1,1,2]
def v33 : State := [1,2,3,0,1,0,1,2,1]
def v34 : State := [2,1,1,2,0,1,1,1,2]
def v35 : State := [2,1,1,2,0,1,1,2,1]
def v36 : State := [2,1,1,2,0,1,1,3,0]
def v37 : State := [2,1,1,2,0,1,3,1,0]
def v38 : State := [2,1,1,2,1,0,1,1,2]
def v39 : State := [2,1,1,2,1,0,1,2,1]
def v40 : State := [2,1,2,1,0,1,1,1,2]
def v41 : State := [2,1,2,1,0,1,1,2,1]
def v42 : State := [2,1,2,1,0,1,1,3,0]
def v43 : State := [2,1,2,1,0,1,3,1,0]
def v44 : State := [2,1,2,1,1,0,1,1,2]
def v45 : State := [2,1,2,1,1,0,1,2,1]
def v46 : State := [2,1,3,0,1,0,1,1,2]
def v47 : State := [2,1,3,0,1,0,1,2,1]

def left : List Route := [
  [v7,v17,v16,v15,v19,v31,v33],
  [v7,v17,v16,v15,v27,v31,v33],
  [v7,v17,v16,v28,v27,v31,v33],
  [v7,v17,v29,v28,v27,v31,v33],
  [v7,v6,v16,v15,v19,v31,v33],
  [v7,v6,v16,v15,v27,v31,v33],
  [v7,v6,v16,v28,v27,v31,v33],
  [v7,v6,v5,v15,v19,v31,v33],
  [v7,v6,v5,v15,v27,v31,v33],
  [v7,v17,v16,v14,v18,v30,v32],
  [v7,v17,v16,v14,v26,v30,v32],
  [v7,v17,v16,v28,v26,v30,v32],
  [v7,v17,v29,v28,v26,v30,v32],
  [v7,v6,v16,v14,v18,v30,v32],
  [v7,v6,v16,v14,v26,v30,v32],
  [v7,v6,v16,v28,v26,v30,v32],
  [v7,v6,v4,v14,v18,v30,v32],
  [v7,v6,v4,v14,v26,v30,v32],
  [v7,v17,v16,v15,v19,v45,v47],
  [v7,v17,v16,v15,v41,v45,v47],
  [v7,v17,v16,v42,v41,v45,v47],
  [v7,v17,v43,v42,v41,v45,v47],
  [v7,v6,v16,v15,v19,v45,v47],
  [v7,v6,v16,v15,v41,v45,v47],
  [v7,v6,v16,v42,v41,v45,v47],
  [v7,v6,v5,v15,v19,v45,v47],
  [v7,v6,v5,v15,v41,v45,v47],
  [v7,v17,v16,v14,v18,v44,v46],
  [v7,v17,v16,v14,v40,v44,v46],
  [v7,v17,v16,v42,v40,v44,v46],
  [v7,v17,v43,v42,v40,v44,v46],
  [v7,v6,v16,v14,v18,v44,v46],
  [v7,v6,v16,v14,v40,v44,v46],
  [v7,v6,v16,v42,v40,v44,v46],
  [v7,v6,v4,v14,v18,v44,v46],
  [v7,v6,v4,v14,v40,v44,v46]]

def right : List Route := [
  [v3,v11,v10,v9,v13,v25,v33],
  [v3,v11,v10,v9,v21,v25,v33],
  [v3,v11,v10,v22,v21,v25,v33],
  [v3,v11,v23,v22,v21,v25,v33],
  [v3,v2,v10,v9,v13,v25,v33],
  [v3,v2,v10,v9,v21,v25,v33],
  [v3,v2,v10,v22,v21,v25,v33],
  [v3,v2,v1,v9,v13,v25,v33],
  [v3,v2,v1,v9,v21,v25,v33],
  [v3,v11,v10,v8,v12,v24,v32],
  [v3,v11,v10,v8,v20,v24,v32],
  [v3,v11,v10,v22,v20,v24,v32],
  [v3,v11,v23,v22,v20,v24,v32],
  [v3,v2,v10,v8,v12,v24,v32],
  [v3,v2,v10,v8,v20,v24,v32],
  [v3,v2,v10,v22,v20,v24,v32],
  [v3,v2,v0,v8,v12,v24,v32],
  [v3,v2,v0,v8,v20,v24,v32],
  [v3,v11,v10,v9,v13,v39,v47],
  [v3,v11,v10,v9,v35,v39,v47],
  [v3,v11,v10,v36,v35,v39,v47],
  [v3,v11,v37,v36,v35,v39,v47],
  [v3,v2,v10,v9,v13,v39,v47],
  [v3,v2,v10,v9,v35,v39,v47],
  [v3,v2,v10,v36,v35,v39,v47],
  [v3,v2,v1,v9,v13,v39,v47],
  [v3,v2,v1,v9,v35,v39,v47],
  [v3,v11,v10,v8,v12,v38,v46],
  [v3,v11,v10,v8,v34,v38,v46],
  [v3,v11,v10,v36,v34,v38,v46],
  [v3,v11,v37,v36,v34,v38,v46],
  [v3,v2,v10,v8,v12,v38,v46],
  [v3,v2,v10,v8,v34,v38,v46],
  [v3,v2,v10,v36,v34,v38,v46],
  [v3,v2,v0,v8,v12,v38,v46],
  [v3,v2,v0,v8,v34,v38,v46]]

def x : State := [0,2,3,1,0,1,3,1,0]
def y : State := [0,1,3,2,0,1,3,1,0]

def joins := (left ×ˢ right).filter fun z => z.1.getLast? == z.2.getLast?

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem checkLeft : left.all (checkHalf x) = true := by decide +kernel
theorem checkRight : right.all (checkHalf y) = true := by decide +kernel

theorem distinct : joins.Nodup := by
  have l : left.Nodup := by decide +kernel
  have r : right.Nodup := by decide +kernel
  exact List.Nodup.filter _ (l.product r)

theorem count : joins.length = 324 := by decide +kernel

noncomputable section
/-- Two unordered price tables. Nearest 01 and second 00,11 are free. -/
structure Price where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  i : ℝ

def near (p : Price) : Nat → Nat → ℝ
  | 0,0 => p.a
  | 0,1 | 1,0 => 0
  | 0,2 | 2,0 => p.b
  | 1,1 => p.c
  | 1,2 | 2,1 => p.d
  | _,_ => p.e

def far (p : Price) : Nat → Nat → ℝ
  | 0,0 | 1,1 => 0
  | 0,1 | 1,0 => p.f
  | 0,2 | 2,0 => p.g
  | 1,2 | 2,1 => p.h
  | _,_ => p.i

def price (p : Price) (v : State) : ℝ :=
  let w := v ++ [1,0,1,0,1]
  (w.zipWith (near p) (w.drop 1 ++ w.take 1)).sum +
  (w.zipWith (far p) (w.drop 2 ++ w.take 2)).sum

def launch (p : Price) := 2 * (p.d + p.g)

/-- The two single-launch equalities suffice even for signed prices. -/
theorem shell (p : Price)
    (split : p.c+p.d+p.b+2*p.f+2*p.h = launch p)
    (middle : 4*p.c+2*p.f = launch p) (v : State) (hv : v ∈ words) :
    price p v = 2 * launch p := by
  unfold launch at split middle ⊢
  simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [price, near, far]
    linarith only [split, middle]

/-- Exact criterion for the displayed family. Two of the intermediate
occupations recover both single-launch equations. -/
theorem shell_iff (p : Price) :
    (∀ v ∈ words, price p v = 2 * launch p) ↔
    p.c+p.d+p.b+2*p.f+2*p.h = launch p ∧ 4*p.c+2*p.f = launch p := by
  refine ⟨fun all => ?_, fun h => shell p h.1 h.2⟩
  have m := all [0,1,2,1,0,1,1,1,1] (by decide)
  have s := all [0,1,2,1,0,1,1,2,0] (by decide)
  simp [price, near, far, launch] at m s
  unfold launch
  constructor <;> linarith only [m,s]

def Valid (p : Price) (start : State) (q : Route) : Prop :=
  q.length = 7 ∧ q.head? = some start ∧
  (∀ v ∈ q, price p (occupancy v) = 2 * launch p) ∧
  (q.zipWith hop q.tail).all id = true

theorem sound (p : Price)
    (split : p.c+p.d+p.b+2*p.f+2*p.h = launch p)
    (middle : 4*p.c+2*p.f = launch p)
    {a : State} {q : Route} (hq : checkHalf a q = true) : Valid p a q := by
  simp only [checkHalf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at hq
  exact ⟨hq.1.1.1, hq.1.1.2, fun v hv => shell p split middle _ (hq.1.2 v hv).2,
    List.all_eq_true.mpr hq.2⟩

theorem certificate (p : Price)
    (split : p.c+p.d+p.b+2*p.f+2*p.h = launch p)
    (middle : 4*p.c+2*p.f = launch p) :
    joins.Nodup ∧ joins.length = 324 ∧
    ∀ z ∈ joins, Valid p x z.1 ∧ Valid p y z.2 ∧ z.1.getLast? = z.2.getLast? := by
  refine ⟨distinct, count, ?_⟩
  rintro ⟨u,v⟩ hz
  obtain ⟨h, eq⟩ := List.mem_filter.mp hz
  obtain ⟨hu,hv⟩ := List.mem_product.mp h
  exact ⟨sound p split middle (List.all_eq_true.mp checkLeft _ hu),
    sound p split middle (List.all_eq_true.mp checkRight _ hv), beq_iff_eq.mp eq⟩
end
end G36.Exchange
