module

public import Std

@[expose] public section

/-!
# ReturnHome X. Exact singlet contractions

We use computational-basis coefficients over any commutative ring. The
numerator D = I − SWAP avoids all division. Where h + h = 1 we use P = hD.
The oriented singlet E has entries E(0,1)=1, E(1,0)=-1, E(0,0)=E(1,1)=0.
The common normalization of E cancels in the transport and re-pairing laws.
A coefficient function can depend arbitrarily on every spectator bit.
-/
namespace ReturnHome.Singlet

set_option maxHeartbeats 1800000
abbrev Config (I : Type) := I → Bool
abbrev State (I R : Type) := Config I → R

variable {I R : Type} [DecidableEq I]

/-- Overwrite two bits, leaving the full spectator string untouched. -/
def put (i j : I) (u v : Bool) (x : Config I) : Config I :=
  fun k => if k = i then u else if k = j then v else x k
def clear (i j : I) := put i j false false
def swap (i j : I) (x : Config I) := put i j (x j) (x i) x

theorem swap_flip (i j : I) (x : Config I) : swap i j x = swap j i x := by
  funext k
  unfold swap put
  grind

@[simp] theorem swap_same (i : I) (x : Config I) : swap i i x = x := by
  funext k
  unfold swap put
  grind

@[simp] theorem swap_swap (i j : I) (x : Config I) :
    swap i j (swap i j x) = x := by
  funext k
  unfold swap put
  grind

theorem put_twice (i j : I) (s t u v : Bool) (x : Config I) :
    put i j s t (put i j u v x) = put i j s t x := by
  funext k
  unfold put
  grind

theorem put_same (i j : I) (x : Config I) : put i j (x i) (x j) x = x := by
  funext k
  unfold put
  grind

theorem disjoint_swaps {a b c d : I} (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (x : Config I) :
    swap a b (swap c d x) = swap c d (swap a b x) := by
  funext k
  unfold swap put
  grind

theorem through {a b c : I} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (x : Config I) :
    swap a b (swap b c (swap a b x)) = swap a c x := by
  funext k
  unfold swap put
  grind

variable [Lean.Grind.CommRing R]

/-- Alternating coefficient, with v the amplitude on the free bits. -/
def wedge (u v : Bool) (r : R) : R :=
  match u,v with
  | false,true => r
  | true,false => -r
  | _,_ => 0

def S (i j : I) (f : State I R) (x : Config I) := f (swap i j x)
def D (i j : I) (f : State I R) (x : Config I) := f x - S i j f x
def P (h : R) (i j : I) (f : State I R) (x : Config I) := h * D i j f x

/-- Embed the spectator state f with a singlet on i,j. Only the
i=j=0 slice of f is used. This convention does not trace out a job. -/
def bond (i j : I) (f : State I R) (x : Config I) :=
  wedge (x i) (x j) (f (clear i j x))

/-- The remaining tensor after contraction of i,j against the singlet. -/
def extract (i j : I) (f : State I R) (x : Config I) :=
  f (put i j false true x) - f (put i j true false x)

/-- Every jump factors, whatever the entanglement of the input. -/
theorem factor (a b : I) (f : State I R) :
    D a b f = bond a b (extract a b f) := by
  funext x
  have e := put_same a b x
  unfold D S bond extract clear swap
  rw [put_twice,put_twice]
  cases ha : x a <;> cases hb : x b <;>
    rw [ha,hb] at e <;> simp only [wedge] <;> rw [e] <;> grind

theorem double (a b : I) (f : State I R) (x : Config I) :
    D a b (D a b f) x = D a b f x + D a b f x := by
  simp only [D,S,swap_swap]
  grind

theorem antisymmetric (a b : I) (f : State I R) (x : Config I) :
    S a b (D a b f) x = - D a b f x := by
  simp only [D,S,swap_swap]
  grind

theorem symmetric_dark (a b : I) (f : State I R) :
    D a b f = (fun _ => 0) ↔ S a b f = f := by
  constructor
  · intro h
    funext x
    have e := congrFun h x
    simp only [D] at e
    grind
  · intro h
    funext x
    rw [D,h]
    grind

theorem disjoint {a b c d : I} (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (f : State I R) :
    D a b (D c d f) = D c d (D a b f) := by
  funext x
  simp only [D,S,disjoint_swaps ac ad bc bd]
  grind

theorem repeat_bond {a b : I} (ab : a ≠ b) (f : State I R) (x : Config I) :
    D a b (bond a b f) x = bond a b f x + bond a b f x := by
  simp only [D,S,bond,clear,swap,put_twice]
  have ha : put a b (x b) (x a) x a = x b := by simp [put]
  have hb : put a b (x b) (x a) x b = x a := by simp [put,Ne.symm ab]
  rw [ha,hb]
  cases x a <;> cases x b <;> simp only [wedge] <;> grind

theorem turn_bond (a b : I) (f : State I R) (x : Config I) :
    bond b a f x = -bond a b f x := by
  have e : clear b a x = clear a b x := by
    funext k
    unfold clear put
    grind
  simp only [bond,e]
  cases x a <;> cases x b <;> simp only [wedge] <;> grind

/-- Transport a free tensor leg c to a. The outside coefficient function
on the right sees its c argument filled by the bit at a. -/
theorem transfer {a b c : I} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (f : State I R) (x : Config I) :
    D b c (bond a b f) x = -bond b c (S a c f) x := by
  have first : x a = x c → clear a b x = swap a c (clear b c x) := by
    intro eq
    funext i
    unfold clear swap put
    grind
  have second : x a = x b → clear a b (swap b c x) = swap a c (clear b c x) := by
    intro eq
    funext i
    unfold clear swap put
    grind
  have equal : x b = x c → swap b c x = x := by
    intro eq
    unfold swap
    rw [← eq]
    simpa only [eq] using put_same b c x
  have ha : swap b c x a = x a := by simp [swap,put,ab,ac]
  have hb : swap b c x b = x c := by simp [swap,put]
  simp only [D,S,bond,ha,hb]
  cases e : x a <;> cases g : x b <;> cases k : x c <;>
    simp only [wedge] <;> grind

/-- A second singlet on c,d is transported intact to a,d. The coefficient
f on the remaining sites is unchanged, even if it is entangled. -/
theorem re_pair {a b c d : I} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (_bd : b ≠ d) (cd : c ≠ d) (f : State I R) (x : Config I) :
    D b c (bond a b (bond c d f)) x = -bond b c (bond a d f) x := by
  rw [transfer ab bc ac]
  have hc : swap a c (clear b c x) c = clear b c x a := by
    simp [swap,put,Ne.symm ac]
  have hd : swap a c (clear b c x) d = clear b c x d := by
    simp [swap,put,Ne.symm ad,Ne.symm cd]
  have clearAll :
      clear c d (swap a c (clear b c x)) = clear a d (clear b c x) := by
    funext k
    unfold clear swap put
    grind
  simp only [bond,S,hc,hd,clearAll]

theorem transfer_back {a b c : I} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (f : State I R) (x : Config I) :
    D a b (bond b c (S a c f)) x = -bond a b f x := by
  have h := transfer (Ne.symm bc) (Ne.symm ab) (Ne.symm ac) (S a c f) x
  have g : S c a (S a c f) = f := by
    funext z
    simp only [S,swap_flip c a,swap_swap]
  rw [g,turn_bond a b] at h
  simp only [D,S,turn_bond b c,swap_flip b a] at h ⊢
  grind

/-- The exact three-site Temperley-Lieb relation in numerator form. -/
theorem sandwich {a b c : I} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (f : State I R) :
    D a b (D b c (D a b f)) = D a b f := by
  funext x
  rw [factor a b f]
  have h := transfer_back ab bc ac (extract a b f) x
  rw [D,S] at h ⊢
  rw [transfer ab bc ac,transfer ab bc ac]
  grind

/-- A disjoint jump commutes through a singlet factor. -/
theorem untouched {a b c d : I} (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (f : State I R) :
    D c d (bond a b f) = bond a b (D c d f) := by
  funext x
  have e : clear a b (swap c d x) = swap c d (clear a b x) := by
    funext k
    unfold clear swap put
    grind
  have ha : swap c d x a = x a := by simp [swap,put,ac,ad]
  have hb : swap c d x b = x b := by simp [swap,put,bc,bd]
  simp only [D,S,bond,e,ha,hb]
  cases x a <;> cases x b <;> simp only [wedge] <;> grind

/-! ## Normalized jump operators -/
theorem twice_P {h : R} (half : h+h=1) (a b : I) (f : State I R) (x : Config I) :
    P h a b f x + P h a b f x = D a b f x := by
  have e := congrArg (fun z => z * D a b f x) half
  unfold P
  grind

theorem idempotent {h : R} (half : h+h=1) (a b : I) (f : State I R) :
    P h a b (P h a b f) = P h a b f := by
  funext x
  have e := double a b f x
  have t := twice_P half a b f x
  simp only [P,D,S] at e t ⊢
  grind

theorem P_dark {h : R} (half : h+h=1) (a b : I) (f : State I R) :
    P h a b f = (fun _ => 0) ↔ S a b f = f := by
  rw [← symmetric_dark]
  constructor
  · intro e
    funext x
    rw [← twice_P half,e]
    grind
  · intro e
    funext x
    rw [P,e]
    grind

theorem P_bond {h : R} (half : h+h=1) {a b : I} (ab : a ≠ b) (f : State I R) :
    P h a b (bond a b f) = bond a b f := by
  funext x
  rw [P,repeat_bond ab]
  have e := congrArg (fun z => z * bond a b f x) half
  grind

theorem P_transfer (h : R) {a b c : I} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (f : State I R) (x : Config I) :
    P h b c (bond a b f) x = -h * bond b c (S a c f) x := by
  rw [P,transfer ab bc ac]
  grind

theorem P_re_pair (h : R) {a b c d : I} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (f : State I R) (x : Config I) :
    P h b c (bond a b (bond c d f)) x = -h * bond b c (bond a d f) x := by
  rw [P,re_pair ab ac ad bc bd cd]
  grind

theorem P_sandwich (h : R) {a b c : I} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (f : State I R) (x : Config I) :
    P h a b (P h b c (P h a b f)) x = h*h * P h a b f x := by
  have e := congrFun (sandwich ab bc ac f) x
  simp only [P,D,S] at e ⊢
  grind

theorem P_disjoint (h : R) {a b c d : I} (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (f : State I R) :
    P h a b (P h c d f) = P h c d (P h a b f) := by
  funext x
  simp only [P,D,S,disjoint_swaps ac ad bc bd]
  grind

/-! ## A firing on an overlapping pair acts as a scaled permutation -/

theorem P_image (h : R) (a b : I) (f : State I R) :
    P h a b f = bond a b (fun x => h * extract a b f x) := by
  funext x
  rw [P,factor]
  simp only [bond]
  cases x a <;> cases x b <;> simp only [wedge] <;> grind

theorem landed_iff {h : R} (half : h+h=1) {a b : I} (ab : a ≠ b) (f : State I R) :
    P h a b f = f ↔ ∃ g, f = bond a b g := by
  constructor
  · intro fix
    exact ⟨_,fix.symm.trans (P_image _ _ _ _)⟩
  · rintro ⟨g,rfl⟩
    exact P_bond half ab _

theorem swap_bond {a b c : I} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (f : State I R) :
    S a c (bond a b f) = bond c b (S a c f) := by
  funext x
  have eq : clear a b (swap a c x) = swap a c (clear c b x) := by
    funext i
    unfold clear swap put
    grind
  have ea : swap a c x a = x c := by simp [swap,put]
  have eb : swap a c x b = x b := by simp [swap,put,Ne.symm ab,bc]
  simp only [S,bond,ea,eb,eq]

/-- On the entire range of the first jump, the second jump equals
h times an honest permutation of the full amplitude array. The minus sign
in transfer is exactly the reversal of the ordered singlet. -/
theorem scaled_swap (h : R) {a b c : I} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (f : State I R) (x : Config I) :
    P h b c (P h a b f) x = h * P h a b f (swap a c x) := by
  change _ = h * S a c (P h a b f) x
  rw [P_image h a b f,P_transfer h ab bc ac,swap_bond ab bc ac,turn_bond b c]
  grind

theorem swap_on_range {h : R} {a b c : I} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    {f : State I R} (landed : P h a b f = f) (x : Config I) :
    P h b c f x = h * f (swap a c x) := by
  simpa only [landed] using scaled_swap h ab bc ac f x

theorem P_flip (h : R) (a b : I) (f : State I R) : P h a b f = P h b a f := by
  funext x
  simp only [P,D,S,swap_flip a b]

/-! ## Squared weight and arbitrary spectator bits

A finite list of configurations represents the sum. For a complete list
without repetitions, closure under any bit permutation follows from
bijectivity. We state precisely the permutation property actually used.
Conjugation only needs to commute with scaling by h.
-/

abbrev ConjugatesHalf (conj : R → R) (h : R) := ∀ z, conj (h*z) = h*conj z
def density (conj : R → R) (f : State I R) (x : Config I) := conj (f x) * f x
def weight (conj : R → R) (xs : List (Config I)) (f : State I R) :=
  (xs.map (density conj f)).foldr (· + ·) 0

theorem density_overlap {h : R} (half : h+h=1) (conj : R → R)
    (pres : ConjugatesHalf conj h)
    {a b c : I} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    {f : State I R} (landed : P h a b f = f) (x : Config I) :
    4 * density conj (P h b c f) x = density conj f (swap a c x) := by
  have scale : 4*h*h = 1 := by
    have e := congrArg (fun z => z*z) half
    grind
  unfold density
  rw [swap_on_range ab bc ac landed,pres]
  have e := congrArg (fun z => z * (conj (f (swap a c x)) * f (swap a c x))) scale
  grind

omit [DecidableEq I] in
theorem weight_perm (conj : R → R) {xs ys : List (Config I)} (p : xs.Perm ys)
    (f : State I R) : weight conj xs f = weight conj ys f := by
  induction p with
  | nil => rfl
  | cons _ _ ih =>
    simp only [weight,List.map_cons,List.foldr_cons] at ih ⊢
    rw [ih]
  | swap =>
    simp only [weight,List.map_cons,List.foldr_cons]
    grind
  | trans _ _ l r => exact l.trans r

theorem quarter_weight {h : R} (half : h+h=1) (conj : R → R)
    (pres : ConjugatesHalf conj h)
    {a b c : I} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    {f : State I R} (landed : P h a b f = f)
    (xs : List (Config I)) (p : (xs.map (swap a c)).Perm xs) :
    4 * weight conj xs (P h b c f) = weight conj xs f := by
  have sum (ys : List (Config I)) :
      4 * weight conj ys (P h b c f) = weight conj (ys.map (swap a c)) f := by
    induction ys with
    | nil => simp only [weight,List.map_nil,List.foldr_nil]; grind
    | cons x ys ih =>
      have point := density_overlap half conj pres ab bc ac landed x
      simp only [weight,List.map_cons,List.foldr_cons] at ih ⊢
      grind
  exact (sum xs).trans (weight_perm conj p f)

theorem swap_closed (a b : I) (xs : List (Config I))
    (nd : xs.Nodup) (all : ∀ x : Config I, x ∈ xs) :
    (xs.map (swap a b)).Perm xs := by
  have uniq (ys : List (Config I)) (h : ys.Nodup) : (ys.map (swap a b)).Nodup := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      obtain ⟨absent,tail⟩ := List.nodup_cons.mp h
      refine List.nodup_cons.mpr ⟨?_,ih tail⟩
      intro mem
      obtain ⟨z,hz,e⟩ := List.mem_map.mp mem
      have eq := congrArg (swap a b) e
      simp only [swap_swap] at eq
      exact absent (eq ▸ hz)
  apply (List.perm_ext_iff_of_nodup (uniq xs nd) nd).mpr
  exact fun x => ⟨fun _ => all x,fun _ => List.mem_map.mpr ⟨_,all _,swap_swap a b x⟩⟩

/-! ## The whole contact response moves, including untested pairs -/
def transpose (a b i : I) := if i = a then b else if i = b then a else i

theorem lookup_swap (a b i : I) (x : Config I) :
    swap a b x i = x (transpose a b i) := by
  unfold swap put transpose
  grind

theorem transpose_twice (a b i : I) : transpose a b (transpose a b i) = i := by
  unfold transpose
  grind

theorem conjugate_swap (a b i j : I) (x : Config I) :
    swap a b (swap (transpose a b i) (transpose a b j) x) =
      swap i j (swap a b x) := by
  have inj : Function.Injective (transpose a b) := by
    intro s t h
    have eq := congrArg (transpose a b) h
    simpa only [transpose_twice] using eq
  funext k
  simp only [lookup_swap]
  by_cases ki : k = i
  · subst k
    simp [transpose]
  by_cases kj : k = j
  · subst k
    have neq := mt (@inj j i) ki
    rw [show transpose i j j = i by simp [transpose,ki]]
    exact (congrArg x (show transpose (transpose a b i) (transpose a b j) (transpose a b j) =
      transpose a b i by unfold transpose at *; grind))
  have nki := mt (@inj k i) ki
  have nkj := mt (@inj k j) kj
  have h₁ : transpose (transpose a b i) (transpose a b j) (transpose a b k) = transpose a b k := by
    simp only [transpose,ki,kj] at *
    grind
  rw [h₁,show transpose i j k = k by simp [transpose,ki,kj]]

/-- Conditional on the first bond and next overlap, every possible next
jump response transforms with the same permuted labels and scale. -/
theorem all_pairs {h : R} {a b c : I} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    {f : State I R} (landed : P h a b f = f) (i j : I) (x : Config I) :
    P h (transpose a c i) (transpose a c j) (P h b c f) x =
      h * P h i j f (swap a c x) := by
  have e := swap_on_range ab bc ac landed
  change h * (P h b c f x - P h b c f (swap (transpose a c i) (transpose a c j) x)) = _
  rw [e,e,conjugate_swap]
  simp only [P,D,S]
  grind

theorem quarter_permuted {h : R} (half : h+h=1) (conj : R → R)
    (pres : ConjugatesHalf conj h)
    (xs : List (Config I)) (nd : xs.Nodup) (all : ∀ x : Config I, x ∈ xs)
    (a c : I) {f g : State I R} (eq : ∀ x, g x = h * f (swap a c x)) :
    4 * weight conj xs g = weight conj xs f := by
  have scale : 4*h*h = 1 := by
    have e := congrArg (fun z => z*z) half
    grind
  have point (x : Config I) : 4 * density conj g x = density conj f (swap a c x) := by
    unfold density
    rw [eq,pres]
    have e := congrArg (fun z => z * (conj (f (swap a c x)) * f (swap a c x))) scale
    grind
  have sum (ys : List (Config I)) :
      4 * weight conj ys g = weight conj (ys.map (swap a c)) f := by
    induction ys with
    | nil => simp only [weight,List.map_nil,List.foldr_nil]; grind
    | cons x ys ih =>
      have here := point x
      simp only [weight,List.map_cons,List.foldr_cons] at ih ⊢
      grind
  exact (sum xs).trans (weight_perm conj (swap_closed _ _ _ nd all) f)

theorem next_weights {h : R} (half : h+h=1) (conj : R → R)
    (pres : ConjugatesHalf conj h)
    (xs : List (Config I)) (nd : xs.Nodup) (all : ∀ x : Config I, x ∈ xs)
    {a b c : I} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    {f : State I R} (landed : P h a b f = f) (i j : I) :
    4 * weight conj xs (P h (transpose a c i) (transpose a c j) (P h b c f)) =
      weight conj xs (P h i j f) :=
  quarter_permuted half conj pres xs nd all a c (all_pairs ab bc ac landed i j)

/-! ## All subsequent click words -/
def clicks (h : R) : List (I × I) → State I R → State I R
  | [], f => f
  | (i,j)::tail, f => clicks h tail (P h i j f)
def rename (a b : I) (e : I × I) := (transpose a b e.1,transpose a b e.2)

theorem equivariant {h : R} {a c : I} {f g : State I R}
    (eq : ∀ x, g x = h * f (swap a c x)) (w : List (I × I)) (x : Config I) :
    clicks h (w.map (rename a c)) g x = h * clicks h w f (swap a c x) := by
  induction w generalizing f g with
  | nil => exact eq x
  | cons edge w ih =>
    obtain ⟨i,j⟩ := edge
    simp only [List.map_cons,rename,clicks]
    apply ih
    intro z
    simp only [P,D,S,eq,conjugate_swap]
    grind

/-- Every finite later record has the same squared weight after relabeling
and removal of the single overlap factor. No restriction is put on w. -/
theorem word_weights {h : R} (half : h+h=1) (conj : R → R)
    (pres : ConjugatesHalf conj h)
    (xs : List (Config I)) (nd : xs.Nodup) (all : ∀ x : Config I, x ∈ xs)
    {a b c : I} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    {f : State I R} (landed : P h a b f = f) (w : List (I × I)) :
    4 * weight conj xs (clicks h (w.map (rename a c)) (P h b c f)) =
      weight conj xs (clicks h w f) :=
  quarter_permuted half conj pres xs nd all a c (equivariant (swap_on_range ab bc ac landed) w)

/-- A forbidden continuation is carried to precisely the renamed
forbidden continuation. This form needs no metric on coefficients. -/
theorem word_dark {h : R} (half : h+h=1) {a b c : I}
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    {f : State I R} (landed : P h a b f = f) (w : List (I × I)) :
    clicks h (w.map (rename a c)) (P h b c f) = (fun _ => 0) ↔
    clicks h w f = (fun _ => 0) := by
  have cov := equivariant (swap_on_range ab bc ac landed) w
  constructor
  · intro zero
    funext x
    have z := cov (swap a c x)
    rw [zero,swap_swap] at z
    have e := congrArg (fun t => t * clicks h w f x) half
    grind
  · intro zero
    funext x
    rw [cov,zero]
    grind

/-- The occupied dimer relation itself is transported exactly. -/
theorem word_fixed {h : R} (half : h+h=1) {a b c : I}
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    {f : State I R} (landed : P h a b f = f) (w : List (I × I)) :
    clicks h (w.map (rename a c)) (P h b c f) = P h b c f ↔
    clicks h w f = f := by
  have cov := equivariant (swap_on_range ab bc ac landed) w
  have move := swap_on_range ab bc ac landed
  constructor
  · intro unchanged
    funext x
    have z := cov (swap a c x)
    rw [unchanged,move,swap_swap] at z
    have e := congrArg (fun t => t * (clicks h w f x - f x)) half
    grind
  · intro unchanged
    funext x
    rw [cov,unchanged,move]

/-! ## Graph laws -/

def quiet (f : State I R) (a b : I) := S a b f = f

omit [Lean.Grind.CommRing R] in
theorem quiet_flip {a b : I} {f : State I R} (e : quiet f a b) : quiet f b a := by
  funext x
  simpa only [S,swap_flip a b] using congrFun e x

omit [Lean.Grind.CommRing R] in
theorem quiet_trans {a b c : I} {f : State I R} (ab : quiet f a b)
    (bc : quiet f b c) : quiet f a c := by
  by_cases eq : a = c
  · subst c
    funext x
    simp [S]
  by_cases left : a = b
  · exact left.symm ▸ bc
  by_cases right : b = c
  · exact right ▸ ab
  funext x
  change f (swap a c x) = f x
  rw [← through left right eq]
  calc
    _ = f (swap b c (swap a b x)) := congrFun ab _
    _ = f (swap a b x) := congrFun bc _
    _ = f x := congrFun ab _

/-- Reachability in the undirected graph generated by the offered pairs. -/
inductive Linked (E : I → I → Prop) : I → I → Prop
  | refl (i : I) : Linked E i i
  | edge {a b : I} : E a b → Linked E a b
  | flip {a b : I} : Linked E a b → Linked E b a
  | chain {a b c : I} : Linked E a b → Linked E b c → Linked E a c

theorem quiet_component {h : R} (half : h+h=1) (E : I → I → Prop) (f : State I R) :
    (∀ i j, E i j → P h i j f = (fun _ => 0)) ↔
    (∀ i j, Linked E i j → S i j f = f) := by
  constructor
  · intro dark i j p
    induction p with
    | refl => funext x; simp [S]
    | edge e => exact (P_dark half _ _ _).mp (dark _ _ e)
    | flip _ ih => exact quiet_flip ih
    | chain _ _ l r => exact quiet_trans l r
  · intro agree i j e
    exact (P_dark half i j f).mpr (agree i j (.edge e))

theorem closed_bits {h : R} {a b : I} {f : State I R} (fix : P h a b f = f)
    {x : Config I} (same : x a = x b) : f x = 0 := by
  have e : swap a b x = x := by
    unfold swap
    rw [← same]
    simpa only [same] using put_same a b x
  have g := congrFun fix x
  simp only [P,D,S,e] at g
  grind

theorem opposite_coefficient {h : R} {a b : I} {f : State I R}
    (fix : P h a b f = f) (x : Config I) : f (swap a b x) = -f x := by
  have e := congrFun fix x
  have e' := congrFun fix (swap a b x)
  simp only [P,D,S,swap_swap] at e e'
  grind

/-- No nonzero tensor can be a singlet on two different incident pairs.
Only the two possible values of a spin bit are used here. -/
theorem exclusive {h : R} {a b c : I} (ab : a ≠ b) (ac : a ≠ c)
    {f : State I R} (first : P h a b f = f) (second : P h b c f = f) :
    f = (fun _ => 0) := by
  funext x
  by_cases left : x a = x b
  · exact closed_bits first left
  by_cases right : x b = x c
  · exact closed_bits second right
  have bits : x a = x c := by
    cases ha : x a <;> cases hb : x b <;> cases hc : x c <;> grind
  have same : swap b c x a = swap b c x b := by simp [swap,put,ab,ac,bits]
  have z := closed_bits first same
  have g := opposite_coefficient second x
  grind

theorem live_overlap {h : R} (half : h+h=1)
    {a b c : I} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) {f : State I R}
    (first : P h a b f = f) (nz : f ≠ (fun _ => 0)) :
    P h b c f ≠ (fun _ => 0) := by
  intro dark
  apply nz
  funext x
  have e := swap_on_range ab bc ac first (swap a c x)
  rw [dark,swap_swap] at e
  have g := congrArg (fun t => t * f x) half
  grind

/-! ## Unrecorded evolution
The matrix kernel below has row index x and column index y. P is real
symmetric in the physical specialization. Multiplication on the right
therefore uses the same two-term action on the column variable.
-/
abbrev Kernel (I R : Type) := Config I → Config I → R

def leftP (h : R) (a b : I) (ρ : Kernel I R) (x y : Config I) :=
  h * (ρ x y - ρ (swap a b x) y)
def rightP (h : R) (a b : I) (ρ : Kernel I R) (x y : Config I) :=
  h * (ρ x y - ρ x (swap a b y))
def dissipator (h : R) (a b : I) (ρ : Kernel I R) (x y : Config I) :=
  rightP h a b (leftP h a b ρ) x y - h * (leftP h a b ρ x y + rightP h a b ρ x y)

/-- At h=1/2 the unrecorded generator is identical to that of random
swaps at rate 1/4. This equality does not identify the two click records. -/
theorem random_swap {h : R} (half : h+h=1) (a b : I) (ρ : Kernel I R)
    (x y : Config I) :
    4 * dissipator h a b ρ x y = ρ (swap a b x) (swap a b y) - ρ x y := by
  have scale : 4*h*h = 1 := by
    have e := congrArg (fun z => z*z) half
    grind
  have e := congrArg (fun z => z * (ρ (swap a b x) (swap a b y) - ρ x y)) scale
  simp only [dissipator,rightP,leftP]
  grind

#print axioms factor
#print axioms transfer
#print axioms re_pair
#print axioms untouched
#print axioms P_image
#print axioms landed_iff
#print axioms P_bond
#print axioms P_transfer
#print axioms P_re_pair
#print axioms P_dark
#print axioms P_disjoint
#print axioms idempotent
#print axioms P_sandwich
#print axioms scaled_swap
#print axioms quarter_weight
#print axioms next_weights
#print axioms equivariant
#print axioms word_weights
#print axioms word_dark
#print axioms word_fixed
#print axioms quiet_component
#print axioms exclusive
#print axioms live_overlap
#print axioms random_swap

end ReturnHome.Singlet
