module

public import Spacetime.WorkerRetry

/-!
# A cyclic worker configuration

Site zero generates the whole space under the generator and the bit at
loads 1,3. We use sparse integer columns and clear denominators locally.
Every step is an equality on all sixty coordinates, checked by reduction.
-/

@[expose] public section
noncomputable section
namespace Workers.Cyclic
open Matrix

abbrev Vec := Site → ℤ
def column (v : Vec) : Site → ℂ := fun i => v i
def unit (i : Site) : Vec := fun j => if j = i then 1 else 0
def project (v : Vec) : Vec := fun i => if changes i then v i else 0
def row (xs : List (ℕ × ℤ)) : Vec := fun i => (xs.lookup i.val).getD 0
def Fixed (E : Sq) (c : ℂ) (v : Vec) := E *ᵥ column v = c • column v

theorem single (i : Site) : column (unit i) = Pi.single i (1 : ℂ) := by
  ext j
  simp [column, unit, Pi.single_apply]

theorem times (v : Vec) : H 1 3 *ᵥ column v = (1 / 20 : ℂ) • column (action 1 3 v) := by
  funext i
  have t := applied 1 3 (fun j => (v j : ℝ)) i
  rw [action_cast] at t
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, col, of_apply, Complex.ofReal_intCast,
    Pi.smul_apply, smul_eq_mul, column] using t

theorem selects (v : Vec) : bit *ᵥ column v = column (project v) := by
  ext i
  simp [bit, Matrix.mulVec_diagonal, column, label, project, ite_mul]

variable {E : Sq} {c : ℂ} {x y z : Vec}

theorem scale {t : ℂ} (d : t ≠ 0)
    (h : E *ᵥ (t • column x) = c • (t • column x)) : Fixed E c x := by
  rw [Matrix.mulVec_smul, smul_comm c t] at h
  exact smul_right_injective _ d h

theorem Fixed.step (h : Fixed E c x) (eq : E * H 1 3 = H 1 3 * E)
    (d : ℤ) (nz : d ≠ 0) (test : ∀ i, action 1 3 x i = d * z i) : Fixed E c z := by
  have l : column (action 1 3 x) = (d : ℂ) • column z := by
    ext i
    simp [column, test]
  have t : Fixed E c (action 1 3 x) := by
    apply scale (t := 1 / 20) (by norm_num)
    rw [← times, Matrix.mulVec_mulVec, eq, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul]
  apply scale (t := d) (by exact_mod_cast nz)
  rw [← l]
  exact t

theorem Fixed.mask (h : Fixed E c x) (eq : E * bit = bit * E)
    (d : ℤ) (nz : d ≠ 0) (test : ∀ i, project x i = d * z i) : Fixed E c z := by
  have l : column (project x) = (d : ℂ) • column z := by
    ext i
    simp [column, test]
  apply scale (t := d) (by exact_mod_cast nz)
  rw [← l, ← selects, Matrix.mulVec_mulVec, eq, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul]

theorem Fixed.combine (hx : Fixed E c x) (hy : Fixed E c y) (p q d : ℤ)
    (nz : d ≠ 0) (test : ∀ i, p * x i + q * y i = d * z i) : Fixed E c z := by
  have l : (d : ℂ) • column z = (p : ℂ) • column x + (q : ℂ) • column y := by
    ext i
    simp only [column, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact_mod_cast (test i).symm
  apply scale (t := d) (by exact_mod_cast nz)
  rw [l, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hx, hy, smul_add,
    smul_comm c (p : ℂ), smul_comm c (q : ℂ)]

/- Each row lists (coordinate, coefficient) pairs. Unlisted entries vanish. -/
private def r1 := row [(0,11), (12,-10)]
private def r3 := row [(0,10), (12,-31), (21,5), (22,5), (37,10)]
private def r4 := row [(12,31), (21,-5), (22,-5), (37,-10)]
private def r5 := row [(21,1), (22,1), (37,2)]
private def r6 := row [(12,30), (13,10), (21,-21), (22,-21), (37,-44), (41,5), (44,5), (47,10), (48,10), (49,10)]
private def r7 := row [(13,10), (21,-21), (22,-21), (37,-44), (41,5), (44,5), (47,10), (48,10), (49,10)]
private def r8 := row [(13,10), (37,-2), (41,5), (44,5), (47,10), (48,10), (49,10)]
private def r9 := row [(44,1), (47,2), (49,2)]
private def r10 := row [(13,10), (37,-2), (41,5), (48,10)]
private def r11 := row [(20,5), (21,5), (22,20), (29,20), (35,5), (36,5), (37,10), (38,10), (39,20), (44,-32), (47,-64), (49,-58), (54,20), (55,5), (56,10), (57,5), (58,10)]
private def r12 := row [(20,5), (22,15), (29,20), (35,5), (36,5), (38,10), (39,20), (44,-32), (47,-64), (49,-58), (54,20), (55,5), (56,10), (57,5), (58,10)]
private def r13 := row [(20,5), (22,15), (29,20), (35,5), (36,5), (38,10), (39,20), (49,6), (54,20), (55,5), (56,10), (57,5), (58,10)]
private def r14 := row [(49,6), (54,20), (56,10), (57,5)]
private def r15 := row [(20,1), (22,3), (29,4), (35,1), (36,1), (38,2), (39,4), (55,1), (58,2)]
private def r16 := row [(29,60), (37,30), (38,30), (44,25), (45,25), (47,200), (48,50), (49,-124), (54,-240), (56,-60), (57,-60), (58,30)]
private def r17 := row [(29,60), (37,30), (38,30), (45,25), (47,150), (48,50), (49,-174), (54,-240), (56,-60), (57,-60), (58,30)]
private def r18 := row [(29,60), (37,30), (38,30), (45,25), (47,150), (48,50), (49,-102), (56,60), (58,30)]
private def r19 := row [(47,25), (49,-17), (56,10)]
private def r20 := row [(47,25), (49,-23), (54,-20), (57,-5)]
private def r21 := row [(29,12), (37,6), (38,6), (45,5), (48,10), (58,6)]
private def r22 := row [(22,250), (29,-170), (37,-85), (38,-85), (39,250), (47,-800), (48,50), (49,543), (54,250), (56,-175), (58,-85)]
private def r23 := row [(22,500), (29,-340), (37,-170), (38,-170), (39,500), (47,-975), (48,100), (49,511), (56,-350), (57,-125), (58,-170)]
private def r24 := row [(22,500), (29,-340), (37,-170), (38,-170), (39,500), (47,-100), (48,100), (49,-84), (57,-125), (58,-170)]
private def r25 := row [(22,500), (29,-340), (37,-170), (38,-170), (39,500), (47,-725), (48,100), (49,491), (54,500), (58,-170)]
private def r26 := row [(47,725), (49,-491), (54,-500)]
private def r27 := row [(22,50), (29,-34), (37,-17), (38,-17), (39,50), (48,10), (58,-17)]
private def r28 := row [(20,17), (22,151), (35,17), (36,17), (37,-34), (39,168), (48,20), (55,17)]
private def r29 := row [(22,60), (39,60), (45,17), (48,46)]
private def r30 := row [(47,100), (49,84), (57,125)]
private def r31 := row [(22,7250), (29,-4910), (37,-2455), (38,-2455), (39,7250), (47,-28200), (49,14239), (54,13250), (56,-2455), (58,-2455)]
private def r32 := row [(22,2900), (29,-1964), (37,-982), (38,-982), (39,2900), (47,-3595), (49,491), (56,-982), (58,-982)]
private def r33 := row [(22,7250), (29,-4910), (37,-2455), (38,-2455), (39,7250), (47,-2850), (49,-2946), (58,-2455)]
private def r34 := row [(22,250), (39,250), (47,-24225), (48,-12275), (49,-25041)]
private def r35 := row [(20,125), (22,-125), (35,125), (36,125), (37,-250), (47,119700), (48,60800), (49,123732), (55,125)]
private def r36 := row [(45,25), (47,8550), (48,4400), (49,8838)]
private def r37 := row [(29,10), (37,5), (38,5), (47,-1425), (48,-725), (49,-1473), (58,5)]
private def r38 := row [(47,475), (49,491)]
private def r39 := row [(44,491), (47,32)]
private def r40 := row [(20,5), (22,-5), (35,5), (36,5), (37,-10), (48,2432), (55,5)]
private def r41 := row [(47,12), (54,-5)]
private def r42 := row [(45,1), (48,176)]
private def r43 := row [(47,2035), (56,491)]
private def r44 := row [(47,368), (57,2455)]
private def r45 := row [(29,2), (37,1), (38,1), (48,-145), (58,1)]
private def r46 := row [(22,10), (39,10), (48,-491)]
private def r47 := row [(22,60), (39,60), (47,-217), (54,90)]
private def r48 := row [(22,60), (39,60), (47,-1)]
private def r49 := row [(47,1), (48,-2946)]
private def r50 := row [(44,1), (48,192)]
private def r51 := row [(48,35352), (54,-5)]
private def r52 := row [(48,12210), (56,1)]
private def r53 := row [(48,2208), (57,5)]
private def r54 := row [(48,2850), (49,1)]
private def r57 := row [(13,10), (37,-2), (41,5)]
private def r58 := row [(20,1), (22,-1), (35,1), (36,1), (37,-2), (55,1)]
private def r63 := row [(29,2), (37,1), (38,1), (58,1)]
private def r64 := row [(22,1), (39,1)]
private def r67 := row [(23,10), (37,5), (38,5), (48,-29), (56,5), (58,5)]
private def r68 := row [(23,10), (37,5), (38,5), (48,-29), (58,5)]
private def r69 := row [(23,2), (37,1), (38,1), (58,1)]
private def r70 := row [(23,1), (29,-1)]
private def r71 := row [(25,5), (27,5), (35,5), (36,5), (45,-32), (55,5), (57,5)]
private def r72 := row [(25,1), (27,1), (35,1), (36,1), (55,1), (57,1)]
private def r73 := row [(25,1), (27,1), (35,1), (36,1), (55,1)]
private def r74 := row [(11,10), (17,-5), (18,-5), (23,-18), (29,19), (48,10), (49,-10)]
private def r75 := row [(11,10), (17,-5), (18,-5), (23,1), (48,10), (49,-10)]
private def r76 := row [(11,10), (17,-5), (18,-5), (23,1), (48,10)]
private def r77 := row [(11,10), (17,-5), (18,-5), (23,1)]
private def r79 := row [(11,10), (18,-5), (23,1)]
private def r80 := row [(4,5), (5,5), (17,-32), (28,5), (29,5), (32,5), (35,5)]
private def r81 := row [(4,5), (5,5), (17,-32), (23,5), (28,5), (32,5), (35,5)]
private def r82 := row [(4,1), (5,1), (23,1), (28,1), (32,1), (35,1)]
private def r84 := row [(5,1), (23,1), (28,1), (32,1), (35,1)]
private def r85 := row [(4,12), (15,-5), (17,-5)]
private def r86 := row [(4,12), (15,-5)]
private def r88 := row [(12,5), (13,5), (19,10), (22,-21), (39,-19), (47,20)]
private def r89 := row [(13,5), (19,10), (22,-21), (39,-19), (47,20)]
private def r90 := row [(19,20), (22,-42), (37,2), (39,-38), (41,-5), (47,40)]
private def r91 := row [(19,20), (22,-4), (37,2), (41,-5), (47,40)]
private def r92 := row [(19,20), (22,-4), (37,2), (41,-5)]
private def r94 := row [(22,4), (37,-2), (41,5)]
private def r95 := row [(13,5), (22,-2)]
private def r96 := row [(6,10), (19,-29), (27,10), (39,10)]
private def r97 := row [(6,10), (19,-29), (22,-10), (27,10)]
private def r98 := row [(6,1), (22,-1), (27,1)]
private def r100 := row [(22,1), (27,-1)]
private def r101 := row [(22,1), (25,1), (35,1), (36,1), (55,1)]
private def r102 := row [(12,5), (13,5), (19,-10), (22,-21), (27,22), (42,-5), (45,-5), (47,10)]
private def r103 := row [(13,5), (19,-10), (22,-21), (27,22), (42,-5), (45,-5), (47,10)]
private def r104 := row [(19,10), (22,19), (27,-22), (42,5), (45,5), (47,-10)]
private def r105 := row [(19,10), (22,19), (27,-22), (42,5), (47,-10)]
private def r106 := row [(19,10), (22,19), (27,-22), (42,5)]
private def r107 := row [(22,19), (27,-22), (42,5)]
private def r108 := row [(22,3), (42,-5)]
private def r111 := row [(21,1), (37,2)]
private def r113 := row [(20,1), (35,1), (36,1), (37,-2), (55,1)]
private def r115 := row [(25,1), (35,1), (36,1), (55,1)]
private def r116 := row [(37,2), (41,-5)]
private def r118 := row [(3,10), (13,-28), (21,5), (22,5), (38,10)]
private def r119 := row [(3,10), (13,-28), (22,5), (37,-10), (38,10)]
private def r120 := row [(3,2), (22,1), (37,-2), (38,2)]
private def r121 := row [(3,2), (22,1), (23,-4), (37,-4), (58,-2)]
private def r122 := row [(3,1), (23,-2), (37,-2), (58,-1)]
private def r123 := row [(4,5), (5,5), (15,-32), (24,5), (25,5), (32,5), (35,5)]
private def r124 := row [(4,5), (5,5), (15,-32), (24,5), (32,5), (36,-5), (55,-5)]
private def r125 := row [(5,5), (15,-32), (24,5), (32,5), (36,-5), (55,-5)]
private def r126 := row [(15,32), (23,5), (24,-5), (28,5), (35,5), (36,5), (55,5)]
private def r127 := row [(23,1), (24,-1), (28,1), (35,1), (36,1), (55,1)]
private def r128 := row [(25,5), (27,5), (32,5), (33,5), (42,-31), (50,5), (51,5)]
private def r129 := row [(27,5), (32,5), (33,5), (35,-5), (36,-5), (42,-31), (50,5), (51,5), (55,-5)]
private def r130 := row [(32,5), (33,5), (35,-5), (36,-5), (42,-31), (50,5), (51,5), (55,-5)]
private def r131 := row [(32,1), (33,1), (35,-1), (36,-1), (50,1), (51,1), (55,-1)]
private def r133 := row [(32,1), (33,1), (35,-1), (36,-1), (51,1), (55,-1)]
private def r134 := row [(41,5), (42,5), (50,-11)]
private def r135 := row [(37,2), (42,5), (50,-11)]
private def r136 := row [(37,2), (50,-11)]
private def r139 := row [(20,1), (35,1), (36,1), (55,1)]
private def r140 := row [(23,2), (38,1), (58,1)]
private def r142 := row [(3,1), (23,-2), (58,-1)]
private def r143 := row [(11,20), (13,10), (23,-36), (38,-19), (48,30), (49,10), (58,-9)]
private def r144 := row [(11,20), (23,-36), (38,-19), (48,30), (49,10), (58,-9)]
private def r145 := row [(11,20), (23,-36), (38,-19), (48,30), (58,-9)]
private def r146 := row [(11,20), (23,-36), (38,-19), (58,-9)]
private def r147 := row [(11,10), (23,1), (58,5)]
private def r148 := row [(18,1), (58,1)]
private def r149 := row [(3,8), (11,20), (13,-10), (23,-36), (48,25), (49,5), (58,-9)]
private def r150 := row [(3,8), (11,20), (23,-36), (48,25), (49,5), (58,-9)]
private def r151 := row [(3,8), (11,20), (23,-36), (48,25), (58,-9)]
private def r152 := row [(3,8), (11,20), (23,-36), (58,-9)]
private def r153 := row [(3,8), (23,-38), (58,-19)]
private def r154 := row [(23,2), (58,1)]
private def r156 := row [(11,10), (23,-9)]
private def r158 := row [(18,1), (23,-2)]
private def r159 := row [(1,25), (2,25), (11,-200), (23,131), (31,25), (34,25), (48,-45)]
private def r160 := row [(1,25), (2,25), (11,-200), (23,131), (31,25), (34,25)]
private def r161 := row [(1,25), (2,25), (23,-49), (31,25), (34,25)]
private def r163 := row [(1,25), (23,-49), (31,25), (34,25)]
private def r164 := row [(2,11), (10,-5), (11,-5)]
private def r165 := row [(2,22), (10,-10), (23,-9)]
private def r166 := row [(10,10), (23,9)]
private def r171 := row [(5,1), (28,1), (32,1), (35,1)]
private def r172 := row [(24,1), (28,-1), (35,-1), (36,-1), (55,-1)]
private def r175 := row [(1,1), (31,1), (34,1)]
private def r176 := row [(1,5), (2,5), (10,-31), (20,10), (31,5), (34,5)]
private def r177 := row [(1,5), (2,5), (10,-31), (31,5), (34,5), (35,-10), (36,-10), (55,-10)]
private def r178 := row [(2,5), (10,-31), (35,-10), (36,-10), (55,-10)]
private def r179 := row [(10,31), (35,10), (36,10), (55,10)]
private def r180 := row [(35,1), (36,1), (55,1)]
private def r183 := row [(24,1), (28,-1)]
private def r184 := row [(32,1), (33,1), (51,1)]
private def r185 := row [(15,5), (16,5), (25,-22), (42,5), (45,5)]
private def r186 := row [(15,5), (16,5), (25,-22), (42,5)]
private def r187 := row [(15,1), (16,1), (42,1)]
private def r188 := row [(16,1), (42,1)]
private def r190 := row [(1,11), (10,-15), (11,-15), (31,21), (34,22), (43,-10), (46,-10)]
private def r191 := row [(1,11), (10,-15), (31,21), (34,22), (43,-10), (46,-10)]
private def r192 := row [(10,15), (31,-10), (34,-11), (43,10), (46,10)]
private def r193 := row [(31,10), (34,11), (43,-10), (46,-10)]
private def r195 := row [(31,10), (34,11), (43,-10)]
private def r196 := row [(26,5), (28,5), (34,10), (46,-29), (59,10)]
private def r197 := row [(26,1), (28,1), (34,2), (59,2)]
private def r199 := row [(26,1), (28,1), (34,2)]
private def r200 := row [(8,5), (9,5), (18,-29), (28,5), (29,5), (33,5), (36,5)]
private def r201 := row [(8,5), (9,5), (18,-29), (28,5), (33,5), (36,5)]
private def r202 := row [(8,5), (9,5), (18,-29), (28,5), (32,-5), (36,5), (51,-5)]
private def r203 := row [(8,1), (9,1), (28,1), (32,-1), (36,1), (51,-1)]
private def r204 := row [(8,1), (9,1), (28,1), (32,-1), (35,-1), (51,-1), (55,-1)]
private def r206 := row [(8,1), (28,1), (32,-1), (35,-1), (51,-1), (55,-1)]
private def r207 := row [(10,105), (11,105), (26,-50), (28,-50), (31,-310), (34,-242), (43,380), (46,110), (53,-100)]
private def r208 := row [(10,105), (26,-50), (28,-50), (31,-310), (34,-242), (43,380), (46,110), (53,-100)]
private def r209 := row [(26,25), (28,25), (31,155), (34,121), (43,-190), (46,-55), (53,50)]
private def r210 := row [(26,25), (28,25), (31,-35), (34,-88), (46,-55), (53,50)]
private def r211 := row [(26,25), (28,25), (31,-35), (34,-88), (53,50)]
private def r212 := row [(31,35), (34,138), (53,-50)]
private def r213 := row [(10,865), (11,865), (31,-735), (34,-3036), (43,-150), (46,1380), (53,400)]
private def r214 := row [(10,865), (31,-735), (34,-3036), (43,-150), (46,1380), (53,400)]
private def r215 := row [(31,735), (34,3036), (43,150), (46,-1380), (53,-400)]
private def r216 := row [(31,885), (34,3201), (46,-1380), (53,-400)]
private def r217 := row [(31,885), (34,3201), (53,-400)]
private def r218 := row [(31,605), (34,2097)]
private def r219 := row [(1,605), (34,-1492)]
private def r220 := row [(34,2863), (43,1210)]
private def r221 := row [(34,2019), (53,-6050)]
private def r222 := row [(1,6655), (10,4435), (11,4435), (34,-32824), (46,14920)]
private def r223 := row [(1,6655), (10,4435), (34,-32824), (46,14920)]
private def r224 := row [(10,4435), (34,-16412), (46,14920)]
private def r225 := row [(34,11), (46,-10)]
private def r229 := row [(26,1), (28,1)]
private def r232 := row [(14,10), (17,5), (18,5), (26,-19), (28,-19), (43,10), (46,10)]
private def r233 := row [(14,10), (18,5), (26,-19), (28,-19), (43,10), (46,10)]
private def r234 := row [(14,10), (26,-19), (28,-19), (43,10), (46,10)]
private def r235 := row [(14,10), (26,-19), (28,-19), (46,10)]
private def r236 := row [(14,10), (26,-19), (28,-19)]
private def r238 := row [(7,5), (14,-16), (26,5), (30,5)]
private def r239 := row [(7,5), (14,-16), (28,-5), (30,5)]
private def r240 := row [(7,1), (28,-1), (30,1)]
private def r242 := row [(28,1), (30,-1)]
private def r243 := row [(14,10), (17,-5), (18,-5), (28,19), (30,-21), (40,10), (43,-5), (46,-5)]
private def r244 := row [(14,10), (18,-5), (28,19), (30,-21), (40,10), (43,-5), (46,-5)]
private def r245 := row [(14,10), (28,19), (30,-21), (40,10), (43,-5), (46,-5)]
private def r246 := row [(14,10), (28,19), (30,-21), (40,10), (46,-5)]
private def r247 := row [(14,10), (28,19), (30,-21), (40,10)]
private def r248 := row [(28,19), (30,-21), (40,10)]
private def r249 := row [(28,1), (40,-5)]
private def r252 := row [(5,1), (32,1), (35,1)]
private def r255 := row [(8,1), (32,-1), (35,-1), (51,-1), (55,-1)]
private def r257 := row [(24,10), (30,10), (40,-31), (52,10)]
private def r258 := row [(30,10), (40,-31), (52,10)]
private def r259 := row [(40,31), (52,-10)]
private def r261 := row [(15,5), (16,5), (17,5), (18,5), (32,-21), (33,-18), (41,15), (42,15), (51,-11)]
private def r262 := row [(15,5), (16,5), (18,5), (32,-21), (33,-18), (41,15), (42,15), (51,-11)]
private def r263 := row [(16,5), (18,5), (32,-21), (33,-18), (41,15), (42,15), (51,-11)]
private def r264 := row [(16,5), (18,5), (32,-21), (33,-18), (42,15), (51,-11)]
private def r265 := row [(16,5), (18,5), (32,-21), (33,-18), (51,-11)]
private def r266 := row [(16,5), (18,5), (32,-3), (51,7)]
private def r267 := row [(16,5), (32,-3), (51,7)]
private def r268 := row [(32,3), (51,-7)]
private def r269 := row [(32,10), (33,7)]
private def r270 := row [(8,7), (32,-10), (35,-7), (55,-7)]
private def r271 := row [(15,15), (17,15), (32,-63), (41,-20), (42,-20), (51,77)]
private def r272 := row [(15,15), (32,-63), (41,-20), (42,-20), (51,77)]
private def r273 := row [(32,63), (41,20), (42,20), (51,-77)]
private def r274 := row [(32,63), (42,20), (51,-77)]
private def r275 := row [(32,9), (51,-11)]
private def r277 := row [(5,1), (35,1)]
private def r279 := row [(8,1), (35,-1), (55,-1)]
private def r281 := row [(5,12), (15,-10), (17,-10), (35,22), (44,-5), (45,-5)]
private def r282 := row [(5,12), (15,-10), (17,-10), (35,22), (45,-5)]
private def r283 := row [(5,6), (15,-5), (17,-5), (35,11)]
private def r284 := row [(5,6), (15,-5), (35,11)]
private def r285 := row [(15,1), (35,-1)]
private def r288 := row [(36,1), (55,1)]
private def r289 := row [(8,1), (55,-1)]
private def r290 := row [(8,9), (16,-5), (18,-5), (44,5), (45,5), (55,-12)]
private def r291 := row [(8,9), (16,-5), (18,-5), (45,5), (55,-12)]
private def r292 := row [(8,9), (16,-5), (18,-5), (55,-12)]
private def r293 := row [(8,9), (16,-5), (55,-12)]
private def r294 := row [(8,3), (55,-4)]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem all_sites (W : E * H 1 3 = H 1 3 * E) (P : E * bit = bit * E)
    (h0 : Fixed E c (unit 0)) : ∀ i, Fixed E c (unit i) := by
  have h1 : Fixed E c (r1) := h0.step W 2 (by decide) (by decide +kernel)
  have h2 : Fixed E c (unit 12) := h1.combine h0 1 (-11) (-10) (by decide) (by decide +kernel)
  have h3 : Fixed E c (r3) := h2.step W (-2) (by decide) (by decide +kernel)
  have h4 : Fixed E c (r4) := h3.combine h0 1 (-10) (-1) (by decide) (by decide +kernel)
  have h5 : Fixed E c (r5) := h4.combine h2 1 (-31) (-5) (by decide) (by decide +kernel)
  have h6 : Fixed E c (r6) := h5.step W (-2) (by decide) (by decide +kernel)
  have h7 : Fixed E c (r7) := h6.combine h2 1 (-30) 1 (by decide) (by decide +kernel)
  have h8 : Fixed E c (r8) := h7.combine h5 1 21 1 (by decide) (by decide +kernel)
  have h9 : Fixed E c (r9) := h8.mask P 5 (by decide) (by decide +kernel)
  have h10 : Fixed E c (r10) := h8.combine h9 1 (-5) 1 (by decide) (by decide +kernel)
  have h11 : Fixed E c (r11) := h9.step W (-2) (by decide) (by decide +kernel)
  have h12 : Fixed E c (r12) := h11.combine h5 1 (-5) 1 (by decide) (by decide +kernel)
  have h13 : Fixed E c (r13) := h12.combine h9 1 32 1 (by decide) (by decide +kernel)
  have h14 : Fixed E c (r14) := h13.mask P 1 (by decide) (by decide +kernel)
  have h15 : Fixed E c (r15) := h13.combine h14 1 (-1) 5 (by decide) (by decide +kernel)
  have h16 : Fixed E c (r16) := h14.step W (-2) (by decide) (by decide +kernel)
  have h17 : Fixed E c (r17) := h16.combine h9 1 (-25) 1 (by decide) (by decide +kernel)
  have h18 : Fixed E c (r18) := h17.combine h14 1 12 1 (by decide) (by decide +kernel)
  have h19 : Fixed E c (r19) := h18.mask P 6 (by decide) (by decide +kernel)
  have h20 : Fixed E c (r20) := h14.combine h19 1 (-1) (-1) (by decide) (by decide +kernel)
  have h21 : Fixed E c (r21) := h18.combine h19 1 (-6) 5 (by decide) (by decide +kernel)
  have h22 : Fixed E c (r22) := h19.step W (-2) (by decide) (by decide +kernel)
  have h23 : Fixed E c (r23) := h22.combine h20 (-2) (-25) (-1) (by decide) (by decide +kernel)
  have h24 : Fixed E c (r24) := h23.combine h19 1 35 1 (by decide) (by decide +kernel)
  have h25 : Fixed E c (r25) := h20.combine h24 (-25) 1 1 (by decide) (by decide +kernel)
  have h26 : Fixed E c (r26) := h25.mask P (-1) (by decide) (by decide +kernel)
  have h27 : Fixed E c (r27) := h26.combine h25 1 1 10 (by decide) (by decide +kernel)
  have h28 : Fixed E c (r28) := h15.combine h27 (-17) (-2) (-1) (by decide) (by decide +kernel)
  have h29 : Fixed E c (r29) := h21.combine h27 (-17) (-6) (-5) (by decide) (by decide +kernel)
  have h30 : Fixed E c (r30) := h24.combine h27 (-1) 10 1 (by decide) (by decide +kernel)
  have h31 : Fixed E c (r31) := h26.step W (-2) (by decide) (by decide +kernel)
  have h32 : Fixed E c (r32) := h31.combine h26 (-2) (-53) (-5) (by decide) (by decide +kernel)
  have h33 : Fixed E c (r33) := h32.combine h19 5 491 2 (by decide) (by decide +kernel)
  have h34 : Fixed E c (r34) := h33.combine h27 (-17) 2455 (-2) (by decide) (by decide +kernel)
  have h35 : Fixed E c (r35) := h28.combine h34 125 (-84) 17 (by decide) (by decide +kernel)
  have h36 : Fixed E c (r36) := h29.combine h34 25 (-6) 17 (by decide) (by decide +kernel)
  have h37 : Fixed E c (r37) := h27.combine h34 5 (-1) (-17) (by decide) (by decide +kernel)
  have h38 : Fixed E c (r38) := h35.mask P 252 (by decide) (by decide +kernel)
  have h39 : Fixed E c (r39) := h9.combine h38 491 (-2) 1 (by decide) (by decide +kernel)
  have h40 : Fixed E c (r40) := h35.combine h38 1 (-252) 25 (by decide) (by decide +kernel)
  have h41 : Fixed E c (r41) := h26.combine h38 1 1 100 (by decide) (by decide +kernel)
  have h42 : Fixed E c (r42) := h36.combine h38 1 (-18) 25 (by decide) (by decide +kernel)
  have h43 : Fixed E c (r43) := h19.combine h38 491 17 10 (by decide) (by decide +kernel)
  have h44 : Fixed E c (r44) := h30.combine h38 491 (-84) 25 (by decide) (by decide +kernel)
  have h45 : Fixed E c (r45) := h37.combine h38 1 3 5 (by decide) (by decide +kernel)
  have h46 : Fixed E c (r46) := h34.combine h38 1 51 25 (by decide) (by decide +kernel)
  have h47 : Fixed E c (r47) := h41.step W (-4) (by decide) (by decide +kernel)
  have h48 : Fixed E c (r48) := h47.combine h41 (-1) (-18) (-1) (by decide) (by decide +kernel)
  have h49 : Fixed E c (r49) := h48.combine h46 1 (-6) (-1) (by decide) (by decide +kernel)
  have h50 : Fixed E c (r50) := h39.combine h49 1 (-32) 491 (by decide) (by decide +kernel)
  have h51 : Fixed E c (r51) := h41.combine h49 1 (-12) 1 (by decide) (by decide +kernel)
  have h52 : Fixed E c (r52) := h43.combine h49 1 (-2035) 491 (by decide) (by decide +kernel)
  have h53 : Fixed E c (r53) := h44.combine h49 1 (-368) 491 (by decide) (by decide +kernel)
  have h54 : Fixed E c (r54) := h38.combine h49 1 (-475) 491 (by decide) (by decide +kernel)
  have h55 : Fixed E c (unit 44) := h50.mask P 1 (by decide) (by decide +kernel)
  have h56 : Fixed E c (unit 48) := h55.combine h50 1 (-1) (-192) (by decide) (by decide +kernel)
  have h57 : Fixed E c (r57) := h10.combine h56 1 (-10) 1 (by decide) (by decide +kernel)
  have h58 : Fixed E c (r58) := h40.combine h56 1 (-2432) 5 (by decide) (by decide +kernel)
  have h59 : Fixed E c (unit 54) := h51.combine h56 1 (-35352) (-5) (by decide) (by decide +kernel)
  have h60 : Fixed E c (unit 45) := h42.combine h56 1 (-176) 1 (by decide) (by decide +kernel)
  have h61 : Fixed E c (unit 56) := h52.combine h56 1 (-12210) 1 (by decide) (by decide +kernel)
  have h62 : Fixed E c (unit 57) := h53.combine h56 1 (-2208) 5 (by decide) (by decide +kernel)
  have h63 : Fixed E c (r63) := h45.combine h56 1 145 1 (by decide) (by decide +kernel)
  have h64 : Fixed E c (r64) := h46.combine h56 1 491 10 (by decide) (by decide +kernel)
  have h65 : Fixed E c (unit 49) := h54.combine h56 1 (-2850) 1 (by decide) (by decide +kernel)
  have h66 : Fixed E c (unit 47) := h49.combine h56 1 2946 1 (by decide) (by decide +kernel)
  have h67 : Fixed E c (r67) := h56.step W (-2) (by decide) (by decide +kernel)
  have h68 : Fixed E c (r68) := h67.combine h61 1 (-5) 1 (by decide) (by decide +kernel)
  have h69 : Fixed E c (r69) := h68.combine h56 1 29 5 (by decide) (by decide +kernel)
  have h70 : Fixed E c (r70) := h63.combine h69 1 (-1) (-2) (by decide) (by decide +kernel)
  have h71 : Fixed E c (r71) := h60.step W (-2) (by decide) (by decide +kernel)
  have h72 : Fixed E c (r72) := h71.combine h60 1 32 5 (by decide) (by decide +kernel)
  have h73 : Fixed E c (r73) := h72.combine h62 1 (-1) 1 (by decide) (by decide +kernel)
  have h74 : Fixed E c (r74) := h70.step W (-2) (by decide) (by decide +kernel)
  have h75 : Fixed E c (r75) := h74.combine h70 (-1) (-19) (-1) (by decide) (by decide +kernel)
  have h76 : Fixed E c (r76) := h75.combine h65 1 10 1 (by decide) (by decide +kernel)
  have h77 : Fixed E c (r77) := h76.combine h56 1 (-10) 1 (by decide) (by decide +kernel)
  have h78 : Fixed E c (unit 17) := h77.mask P (-5) (by decide) (by decide +kernel)
  have h79 : Fixed E c (r79) := h77.combine h78 1 5 1 (by decide) (by decide +kernel)
  have h80 : Fixed E c (r80) := h78.step W (-2) (by decide) (by decide +kernel)
  have h81 : Fixed E c (r81) := h80.combine h70 (-1) (-5) (-1) (by decide) (by decide +kernel)
  have h82 : Fixed E c (r82) := h81.combine h78 1 32 5 (by decide) (by decide +kernel)
  have h83 : Fixed E c (unit 4) := h82.mask P 1 (by decide) (by decide +kernel)
  have h84 : Fixed E c (r84) := h83.combine h82 1 (-1) (-1) (by decide) (by decide +kernel)
  have h85 : Fixed E c (r85) := h83.step W 2 (by decide) (by decide +kernel)
  have h86 : Fixed E c (r86) := h85.combine h78 1 5 1 (by decide) (by decide +kernel)
  have h87 : Fixed E c (unit 15) := h86.combine h83 1 (-12) (-5) (by decide) (by decide +kernel)
  have h88 : Fixed E c (r88) := h64.step W (-2) (by decide) (by decide +kernel)
  have h89 : Fixed E c (r89) := h88.combine h2 1 (-5) 1 (by decide) (by decide +kernel)
  have h90 : Fixed E c (r90) := h89.combine h57 2 (-1) 1 (by decide) (by decide +kernel)
  have h91 : Fixed E c (r91) := h90.combine h64 1 38 1 (by decide) (by decide +kernel)
  have h92 : Fixed E c (r92) := h91.combine h66 1 (-40) 1 (by decide) (by decide +kernel)
  have h93 : Fixed E c (unit 19) := h92.mask P 20 (by decide) (by decide +kernel)
  have h94 : Fixed E c (r94) := h93.combine h92 20 (-1) 1 (by decide) (by decide +kernel)
  have h95 : Fixed E c (r95) := h57.combine h94 1 (-1) 2 (by decide) (by decide +kernel)
  have h96 : Fixed E c (r96) := h93.step W (-2) (by decide) (by decide +kernel)
  have h97 : Fixed E c (r97) := h96.combine h64 1 (-10) 1 (by decide) (by decide +kernel)
  have h98 : Fixed E c (r98) := h97.combine h93 1 29 10 (by decide) (by decide +kernel)
  have h99 : Fixed E c (unit 6) := h98.mask P 1 (by decide) (by decide +kernel)
  have h100 : Fixed E c (r100) := h99.combine h98 1 (-1) 1 (by decide) (by decide +kernel)
  have h101 : Fixed E c (r101) := h73.combine h100 (-1) (-1) (-1) (by decide) (by decide +kernel)
  have h102 : Fixed E c (r102) := h100.step W (-2) (by decide) (by decide +kernel)
  have h103 : Fixed E c (r103) := h102.combine h2 1 (-5) 1 (by decide) (by decide +kernel)
  have h104 : Fixed E c (r104) := h103.combine h95 1 (-1) (-1) (by decide) (by decide +kernel)
  have h105 : Fixed E c (r105) := h104.combine h60 1 (-5) 1 (by decide) (by decide +kernel)
  have h106 : Fixed E c (r106) := h105.combine h66 1 10 1 (by decide) (by decide +kernel)
  have h107 : Fixed E c (r107) := h106.combine h93 1 (-10) 1 (by decide) (by decide +kernel)
  have h108 : Fixed E c (r108) := h107.combine h100 (-1) 22 1 (by decide) (by decide +kernel)
  have h109 : Fixed E c (unit 42) := h108.mask P (-5) (by decide) (by decide +kernel)
  have h110 : Fixed E c (unit 22) := h109.combine h108 (-5) (-1) (-3) (by decide) (by decide +kernel)
  have h111 : Fixed E c (r111) := h5.combine h110 1 (-1) 1 (by decide) (by decide +kernel)
  have h112 : Fixed E c (unit 13) := h95.combine h110 1 2 5 (by decide) (by decide +kernel)
  have h113 : Fixed E c (r113) := h58.combine h110 1 1 1 (by decide) (by decide +kernel)
  have h114 : Fixed E c (unit 39) := h64.combine h110 1 (-1) 1 (by decide) (by decide +kernel)
  have h115 : Fixed E c (r115) := h101.combine h110 1 (-1) 1 (by decide) (by decide +kernel)
  have h116 : Fixed E c (r116) := h94.combine h110 1 (-4) (-1) (by decide) (by decide +kernel)
  have h117 : Fixed E c (unit 27) := h100.combine h110 1 (-1) (-1) (by decide) (by decide +kernel)
  have h118 : Fixed E c (r118) := h112.step W (-2) (by decide) (by decide +kernel)
  have h119 : Fixed E c (r119) := h118.combine h111 1 (-5) 1 (by decide) (by decide +kernel)
  have h120 : Fixed E c (r120) := h119.combine h112 1 28 5 (by decide) (by decide +kernel)
  have h121 : Fixed E c (r121) := h120.combine h69 1 (-2) 1 (by decide) (by decide +kernel)
  have h122 : Fixed E c (r122) := h121.combine h110 1 (-1) 2 (by decide) (by decide +kernel)
  have h123 : Fixed E c (r123) := h87.step W (-2) (by decide) (by decide +kernel)
  have h124 : Fixed E c (r124) := h123.combine h115 1 (-5) 1 (by decide) (by decide +kernel)
  have h125 : Fixed E c (r125) := h124.combine h83 1 (-5) 1 (by decide) (by decide +kernel)
  have h126 : Fixed E c (r126) := h125.combine h84 1 (-5) (-1) (by decide) (by decide +kernel)
  have h127 : Fixed E c (r127) := h126.combine h87 1 (-32) 5 (by decide) (by decide +kernel)
  have h128 : Fixed E c (r128) := h109.step W (-2) (by decide) (by decide +kernel)
  have h129 : Fixed E c (r129) := h128.combine h115 1 (-5) 1 (by decide) (by decide +kernel)
  have h130 : Fixed E c (r130) := h129.combine h117 1 (-5) 1 (by decide) (by decide +kernel)
  have h131 : Fixed E c (r131) := h130.combine h109 1 31 5 (by decide) (by decide +kernel)
  have h132 : Fixed E c (unit 50) := h131.mask P 1 (by decide) (by decide +kernel)
  have h133 : Fixed E c (r133) := h131.combine h132 1 (-1) 1 (by decide) (by decide +kernel)
  have h134 : Fixed E c (r134) := h132.step W (-2) (by decide) (by decide +kernel)
  have h135 : Fixed E c (r135) := h134.combine h116 (-1) (-1) (-1) (by decide) (by decide +kernel)
  have h136 : Fixed E c (r136) := h135.combine h109 1 (-5) 1 (by decide) (by decide +kernel)
  have h137 : Fixed E c (unit 37) := h136.combine h132 1 11 2 (by decide) (by decide +kernel)
  have h138 : Fixed E c (unit 21) := h111.combine h137 1 (-2) 1 (by decide) (by decide +kernel)
  have h139 : Fixed E c (r139) := h113.combine h137 1 2 1 (by decide) (by decide +kernel)
  have h140 : Fixed E c (r140) := h69.combine h137 1 (-1) 1 (by decide) (by decide +kernel)
  have h141 : Fixed E c (unit 41) := h116.combine h137 1 (-2) (-5) (by decide) (by decide +kernel)
  have h142 : Fixed E c (r142) := h122.combine h137 1 2 1 (by decide) (by decide +kernel)
  have h143 : Fixed E c (r143) := h140.step W (-2) (by decide) (by decide +kernel)
  have h144 : Fixed E c (r144) := h143.combine h112 1 (-10) 1 (by decide) (by decide +kernel)
  have h145 : Fixed E c (r145) := h144.combine h65 1 (-10) 1 (by decide) (by decide +kernel)
  have h146 : Fixed E c (r146) := h145.combine h56 1 (-30) 1 (by decide) (by decide +kernel)
  have h147 : Fixed E c (r147) := h146.combine h140 1 19 2 (by decide) (by decide +kernel)
  have h148 : Fixed E c (r148) := h147.combine h79 1 (-1) 5 (by decide) (by decide +kernel)
  have h149 : Fixed E c (r149) := h142.step W 2 (by decide) (by decide +kernel)
  have h150 : Fixed E c (r150) := h149.combine h112 1 10 1 (by decide) (by decide +kernel)
  have h151 : Fixed E c (r151) := h150.combine h65 1 (-5) 1 (by decide) (by decide +kernel)
  have h152 : Fixed E c (r152) := h151.combine h56 1 (-25) 1 (by decide) (by decide +kernel)
  have h153 : Fixed E c (r153) := h152.combine h147 1 (-2) 1 (by decide) (by decide +kernel)
  have h154 : Fixed E c (r154) := h153.combine h142 1 (-8) (-11) (by decide) (by decide +kernel)
  have h155 : Fixed E c (unit 38) := h140.combine h154 1 (-1) 1 (by decide) (by decide +kernel)
  have h156 : Fixed E c (r156) := h147.combine h154 1 (-5) 1 (by decide) (by decide +kernel)
  have h157 : Fixed E c (unit 3) := h142.combine h154 1 1 1 (by decide) (by decide +kernel)
  have h158 : Fixed E c (r158) := h148.combine h154 1 (-1) 1 (by decide) (by decide +kernel)
  have h159 : Fixed E c (r159) := h156.step W (-4) (by decide) (by decide +kernel)
  have h160 : Fixed E c (r160) := h159.combine h56 1 45 1 (by decide) (by decide +kernel)
  have h161 : Fixed E c (r161) := h160.combine h156 1 20 1 (by decide) (by decide +kernel)
  have h162 : Fixed E c (unit 2) := h161.mask P 25 (by decide) (by decide +kernel)
  have h163 : Fixed E c (r163) := h161.combine h162 1 (-25) 1 (by decide) (by decide +kernel)
  have h164 : Fixed E c (r164) := h162.step W 2 (by decide) (by decide +kernel)
  have h165 : Fixed E c (r165) := h164.combine h156 2 1 1 (by decide) (by decide +kernel)
  have h166 : Fixed E c (r166) := h165.combine h162 1 (-22) (-1) (by decide) (by decide +kernel)
  have h167 : Fixed E c (unit 10) := h166.mask P 10 (by decide) (by decide +kernel)
  have h168 : Fixed E c (unit 23) := h167.combine h166 10 (-1) (-9) (by decide) (by decide +kernel)
  have h169 : Fixed E c (unit 29) := h70.combine h168 1 (-1) (-1) (by decide) (by decide +kernel)
  have h170 : Fixed E c (unit 11) := h156.combine h168 1 9 10 (by decide) (by decide +kernel)
  have h171 : Fixed E c (r171) := h84.combine h168 1 (-1) 1 (by decide) (by decide +kernel)
  have h172 : Fixed E c (r172) := h127.combine h168 1 (-1) (-1) (by decide) (by decide +kernel)
  have h173 : Fixed E c (unit 18) := h158.combine h168 1 2 1 (by decide) (by decide +kernel)
  have h174 : Fixed E c (unit 58) := h154.combine h168 1 (-2) 1 (by decide) (by decide +kernel)
  have h175 : Fixed E c (r175) := h163.combine h168 1 49 25 (by decide) (by decide +kernel)
  have h176 : Fixed E c (r176) := h167.step W (-2) (by decide) (by decide +kernel)
  have h177 : Fixed E c (r177) := h176.combine h139 1 (-10) 1 (by decide) (by decide +kernel)
  have h178 : Fixed E c (r178) := h177.combine h175 1 (-5) 1 (by decide) (by decide +kernel)
  have h179 : Fixed E c (r179) := h178.combine h162 1 (-5) (-1) (by decide) (by decide +kernel)
  have h180 : Fixed E c (r180) := h179.combine h167 1 (-31) 10 (by decide) (by decide +kernel)
  have h181 : Fixed E c (unit 20) := h139.combine h180 1 (-1) 1 (by decide) (by decide +kernel)
  have h182 : Fixed E c (unit 25) := h115.combine h180 1 (-1) 1 (by decide) (by decide +kernel)
  have h183 : Fixed E c (r183) := h172.combine h180 1 1 1 (by decide) (by decide +kernel)
  have h184 : Fixed E c (r184) := h133.combine h180 1 1 1 (by decide) (by decide +kernel)
  have h185 : Fixed E c (r185) := h182.step W (-2) (by decide) (by decide +kernel)
  have h186 : Fixed E c (r186) := h185.combine h60 1 (-5) 1 (by decide) (by decide +kernel)
  have h187 : Fixed E c (r187) := h186.combine h182 1 22 5 (by decide) (by decide +kernel)
  have h188 : Fixed E c (r188) := h187.combine h87 1 (-1) 1 (by decide) (by decide +kernel)
  have h189 : Fixed E c (unit 16) := h188.combine h109 1 (-1) 1 (by decide) (by decide +kernel)
  have h190 : Fixed E c (r190) := h175.step W 2 (by decide) (by decide +kernel)
  have h191 : Fixed E c (r191) := h190.combine h170 1 15 1 (by decide) (by decide +kernel)
  have h192 : Fixed E c (r192) := h191.combine h175 1 (-11) (-1) (by decide) (by decide +kernel)
  have h193 : Fixed E c (r193) := h192.combine h167 1 (-15) (-1) (by decide) (by decide +kernel)
  have h194 : Fixed E c (unit 46) := h193.mask P (-10) (by decide) (by decide +kernel)
  have h195 : Fixed E c (r195) := h193.combine h194 1 10 1 (by decide) (by decide +kernel)
  have h196 : Fixed E c (r196) := h194.step W (-2) (by decide) (by decide +kernel)
  have h197 : Fixed E c (r197) := h196.combine h194 1 29 5 (by decide) (by decide +kernel)
  have h198 : Fixed E c (unit 59) := h197.mask P 2 (by decide) (by decide +kernel)
  have h199 : Fixed E c (r199) := h197.combine h198 1 (-2) 1 (by decide) (by decide +kernel)
  have h200 : Fixed E c (r200) := h173.step W (-2) (by decide) (by decide +kernel)
  have h201 : Fixed E c (r201) := h200.combine h169 1 (-5) 1 (by decide) (by decide +kernel)
  have h202 : Fixed E c (r202) := h201.combine h184 1 (-5) 1 (by decide) (by decide +kernel)
  have h203 : Fixed E c (r203) := h202.combine h173 1 29 5 (by decide) (by decide +kernel)
  have h204 : Fixed E c (r204) := h203.combine h180 1 (-1) 1 (by decide) (by decide +kernel)
  have h205 : Fixed E c (unit 9) := h204.mask P 1 (by decide) (by decide +kernel)
  have h206 : Fixed E c (r206) := h204.combine h205 1 (-1) 1 (by decide) (by decide +kernel)
  have h207 : Fixed E c (r207) := h195.step W (-2) (by decide) (by decide +kernel)
  have h208 : Fixed E c (r208) := h207.combine h170 1 (-105) 1 (by decide) (by decide +kernel)
  have h209 : Fixed E c (r209) := h208.combine h167 1 (-105) (-2) (by decide) (by decide +kernel)
  have h210 : Fixed E c (r210) := h209.combine h195 (-1) 19 (-1) (by decide) (by decide +kernel)
  have h211 : Fixed E c (r211) := h210.combine h194 1 55 1 (by decide) (by decide +kernel)
  have h212 : Fixed E c (r212) := h211.combine h199 1 (-25) (-1) (by decide) (by decide +kernel)
  have h213 : Fixed E c (r213) := h212.step W (-2) (by decide) (by decide +kernel)
  have h214 : Fixed E c (r214) := h213.combine h170 1 (-865) 1 (by decide) (by decide +kernel)
  have h215 : Fixed E c (r215) := h214.combine h167 1 (-865) (-1) (by decide) (by decide +kernel)
  have h216 : Fixed E c (r216) := h215.combine h195 (-1) (-15) (-1) (by decide) (by decide +kernel)
  have h217 : Fixed E c (r217) := h216.combine h194 1 1380 1 (by decide) (by decide +kernel)
  have h218 : Fixed E c (r218) := h217.combine h212 (-1) 8 (-1) (by decide) (by decide +kernel)
  have h219 : Fixed E c (r219) := h175.combine h218 605 (-1) 1 (by decide) (by decide +kernel)
  have h220 : Fixed E c (r220) := h195.combine h218 121 (-2) (-1) (by decide) (by decide +kernel)
  have h221 : Fixed E c (r221) := h212.combine h218 121 (-7) 1 (by decide) (by decide +kernel)
  have h222 : Fixed E c (r222) := h219.step W 2 (by decide) (by decide +kernel)
  have h223 : Fixed E c (r223) := h222.combine h170 1 (-4435) 1 (by decide) (by decide +kernel)
  have h224 : Fixed E c (r224) := h223.combine h219 1 (-11) 1 (by decide) (by decide +kernel)
  have h225 : Fixed E c (r225) := h224.combine h167 1 (-4435) (-1492) (by decide) (by decide +kernel)
  have h226 : Fixed E c (unit 34) := h225.combine h194 1 10 11 (by decide) (by decide +kernel)
  have h227 : Fixed E c (unit 1) := h219.combine h226 1 1492 605 (by decide) (by decide +kernel)
  have h228 : Fixed E c (unit 43) := h220.combine h226 1 (-2863) 1210 (by decide) (by decide +kernel)
  have h229 : Fixed E c (r229) := h199.combine h226 1 (-2) 1 (by decide) (by decide +kernel)
  have h230 : Fixed E c (unit 53) := h221.combine h226 1 (-2019) (-6050) (by decide) (by decide +kernel)
  have h231 : Fixed E c (unit 31) := h218.combine h226 1 (-2097) 605 (by decide) (by decide +kernel)
  have h232 : Fixed E c (r232) := h229.step W (-2) (by decide) (by decide +kernel)
  have h233 : Fixed E c (r233) := h232.combine h78 1 (-5) 1 (by decide) (by decide +kernel)
  have h234 : Fixed E c (r234) := h233.combine h173 1 (-5) 1 (by decide) (by decide +kernel)
  have h235 : Fixed E c (r235) := h234.combine h228 1 (-10) 1 (by decide) (by decide +kernel)
  have h236 : Fixed E c (r236) := h235.combine h194 1 (-10) 1 (by decide) (by decide +kernel)
  have h237 : Fixed E c (unit 14) := h236.combine h229 1 19 10 (by decide) (by decide +kernel)
  have h238 : Fixed E c (r238) := h237.step W (-4) (by decide) (by decide +kernel)
  have h239 : Fixed E c (r239) := h238.combine h229 1 (-5) 1 (by decide) (by decide +kernel)
  have h240 : Fixed E c (r240) := h239.combine h237 1 16 5 (by decide) (by decide +kernel)
  have h241 : Fixed E c (unit 7) := h240.mask P 1 (by decide) (by decide +kernel)
  have h242 : Fixed E c (r242) := h241.combine h240 1 (-1) 1 (by decide) (by decide +kernel)
  have h243 : Fixed E c (r243) := h242.step W 2 (by decide) (by decide +kernel)
  have h244 : Fixed E c (r244) := h243.combine h78 1 5 1 (by decide) (by decide +kernel)
  have h245 : Fixed E c (r245) := h244.combine h173 1 5 1 (by decide) (by decide +kernel)
  have h246 : Fixed E c (r246) := h245.combine h228 1 5 1 (by decide) (by decide +kernel)
  have h247 : Fixed E c (r247) := h246.combine h194 1 5 1 (by decide) (by decide +kernel)
  have h248 : Fixed E c (r248) := h247.combine h237 1 (-10) 1 (by decide) (by decide +kernel)
  have h249 : Fixed E c (r249) := h248.combine h242 (-1) 21 2 (by decide) (by decide +kernel)
  have h250 : Fixed E c (unit 40) := h249.mask P (-5) (by decide) (by decide +kernel)
  have h251 : Fixed E c (unit 28) := h250.combine h249 (-5) (-1) (-1) (by decide) (by decide +kernel)
  have h252 : Fixed E c (r252) := h171.combine h251 1 (-1) 1 (by decide) (by decide +kernel)
  have h253 : Fixed E c (unit 24) := h183.combine h251 1 1 1 (by decide) (by decide +kernel)
  have h254 : Fixed E c (unit 26) := h229.combine h251 1 (-1) 1 (by decide) (by decide +kernel)
  have h255 : Fixed E c (r255) := h206.combine h251 1 (-1) 1 (by decide) (by decide +kernel)
  have h256 : Fixed E c (unit 30) := h242.combine h251 1 (-1) (-1) (by decide) (by decide +kernel)
  have h257 : Fixed E c (r257) := h250.step W (-2) (by decide) (by decide +kernel)
  have h258 : Fixed E c (r258) := h257.combine h253 1 (-10) 1 (by decide) (by decide +kernel)
  have h259 : Fixed E c (r259) := h258.combine h256 1 (-10) (-1) (by decide) (by decide +kernel)
  have h260 : Fixed E c (unit 52) := h259.combine h250 1 (-31) (-10) (by decide) (by decide +kernel)
  have h261 : Fixed E c (r261) := h184.step W (-2) (by decide) (by decide +kernel)
  have h262 : Fixed E c (r262) := h261.combine h78 1 (-5) 1 (by decide) (by decide +kernel)
  have h263 : Fixed E c (r263) := h262.combine h87 1 (-5) 1 (by decide) (by decide +kernel)
  have h264 : Fixed E c (r264) := h263.combine h141 1 (-15) 1 (by decide) (by decide +kernel)
  have h265 : Fixed E c (r265) := h264.combine h109 1 (-15) 1 (by decide) (by decide +kernel)
  have h266 : Fixed E c (r266) := h265.combine h184 1 18 1 (by decide) (by decide +kernel)
  have h267 : Fixed E c (r267) := h266.combine h173 1 (-5) 1 (by decide) (by decide +kernel)
  have h268 : Fixed E c (r268) := h267.combine h189 1 (-5) (-1) (by decide) (by decide +kernel)
  have h269 : Fixed E c (r269) := h184.combine h268 (-7) (-1) (-1) (by decide) (by decide +kernel)
  have h270 : Fixed E c (r270) := h255.combine h268 (-7) 1 (-1) (by decide) (by decide +kernel)
  have h271 : Fixed E c (r271) := h268.step W (-2) (by decide) (by decide +kernel)
  have h272 : Fixed E c (r272) := h271.combine h78 1 (-15) 1 (by decide) (by decide +kernel)
  have h273 : Fixed E c (r273) := h272.combine h87 1 (-15) (-1) (by decide) (by decide +kernel)
  have h274 : Fixed E c (r274) := h273.combine h141 1 (-20) 1 (by decide) (by decide +kernel)
  have h275 : Fixed E c (r275) := h274.combine h109 1 (-20) 7 (by decide) (by decide +kernel)
  have h276 : Fixed E c (unit 32) := h275.combine h268 (-7) 11 (-30) (by decide) (by decide +kernel)
  have h277 : Fixed E c (r277) := h252.combine h276 1 (-1) 1 (by decide) (by decide +kernel)
  have h278 : Fixed E c (unit 33) := h269.combine h276 1 (-10) 7 (by decide) (by decide +kernel)
  have h279 : Fixed E c (r279) := h270.combine h276 1 10 7 (by decide) (by decide +kernel)
  have h280 : Fixed E c (unit 51) := h268.combine h276 1 (-3) (-7) (by decide) (by decide +kernel)
  have h281 : Fixed E c (r281) := h277.step W 2 (by decide) (by decide +kernel)
  have h282 : Fixed E c (r282) := h281.combine h55 1 5 1 (by decide) (by decide +kernel)
  have h283 : Fixed E c (r283) := h282.combine h60 1 5 2 (by decide) (by decide +kernel)
  have h284 : Fixed E c (r284) := h283.combine h78 1 5 1 (by decide) (by decide +kernel)
  have h285 : Fixed E c (r285) := h284.combine h277 1 (-6) (-5) (by decide) (by decide +kernel)
  have h286 : Fixed E c (unit 35) := h285.combine h87 1 (-1) (-1) (by decide) (by decide +kernel)
  have h287 : Fixed E c (unit 5) := h277.combine h286 1 (-1) 1 (by decide) (by decide +kernel)
  have h288 : Fixed E c (r288) := h180.combine h286 1 (-1) 1 (by decide) (by decide +kernel)
  have h289 : Fixed E c (r289) := h279.combine h286 1 1 1 (by decide) (by decide +kernel)
  have h290 : Fixed E c (r290) := h289.step W 2 (by decide) (by decide +kernel)
  have h291 : Fixed E c (r291) := h290.combine h55 1 (-5) 1 (by decide) (by decide +kernel)
  have h292 : Fixed E c (r292) := h291.combine h60 1 (-5) 1 (by decide) (by decide +kernel)
  have h293 : Fixed E c (r293) := h292.combine h173 1 5 1 (by decide) (by decide +kernel)
  have h294 : Fixed E c (r294) := h293.combine h189 1 5 3 (by decide) (by decide +kernel)
  have h295 : Fixed E c (unit 55) := h294.combine h289 1 (-3) (-1) (by decide) (by decide +kernel)
  have h296 : Fixed E c (unit 36) := h288.combine h295 1 (-1) 1 (by decide) (by decide +kernel)
  have h297 : Fixed E c (unit 8) := h289.combine h295 1 1 1 (by decide) (by decide +kernel)
  intro i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h227
  | ⟨2, _⟩ => exact h162
  | ⟨3, _⟩ => exact h157
  | ⟨4, _⟩ => exact h83
  | ⟨5, _⟩ => exact h287
  | ⟨6, _⟩ => exact h99
  | ⟨7, _⟩ => exact h241
  | ⟨8, _⟩ => exact h297
  | ⟨9, _⟩ => exact h205
  | ⟨10, _⟩ => exact h167
  | ⟨11, _⟩ => exact h170
  | ⟨12, _⟩ => exact h2
  | ⟨13, _⟩ => exact h112
  | ⟨14, _⟩ => exact h237
  | ⟨15, _⟩ => exact h87
  | ⟨16, _⟩ => exact h189
  | ⟨17, _⟩ => exact h78
  | ⟨18, _⟩ => exact h173
  | ⟨19, _⟩ => exact h93
  | ⟨20, _⟩ => exact h181
  | ⟨21, _⟩ => exact h138
  | ⟨22, _⟩ => exact h110
  | ⟨23, _⟩ => exact h168
  | ⟨24, _⟩ => exact h253
  | ⟨25, _⟩ => exact h182
  | ⟨26, _⟩ => exact h254
  | ⟨27, _⟩ => exact h117
  | ⟨28, _⟩ => exact h251
  | ⟨29, _⟩ => exact h169
  | ⟨30, _⟩ => exact h256
  | ⟨31, _⟩ => exact h231
  | ⟨32, _⟩ => exact h276
  | ⟨33, _⟩ => exact h278
  | ⟨34, _⟩ => exact h226
  | ⟨35, _⟩ => exact h286
  | ⟨36, _⟩ => exact h296
  | ⟨37, _⟩ => exact h137
  | ⟨38, _⟩ => exact h155
  | ⟨39, _⟩ => exact h114
  | ⟨40, _⟩ => exact h250
  | ⟨41, _⟩ => exact h141
  | ⟨42, _⟩ => exact h109
  | ⟨43, _⟩ => exact h228
  | ⟨44, _⟩ => exact h55
  | ⟨45, _⟩ => exact h60
  | ⟨46, _⟩ => exact h194
  | ⟨47, _⟩ => exact h66
  | ⟨48, _⟩ => exact h56
  | ⟨49, _⟩ => exact h65
  | ⟨50, _⟩ => exact h132
  | ⟨51, _⟩ => exact h280
  | ⟨52, _⟩ => exact h260
  | ⟨53, _⟩ => exact h230
  | ⟨54, _⟩ => exact h59
  | ⟨55, _⟩ => exact h295
  | ⟨56, _⟩ => exact h61
  | ⟨57, _⟩ => exact h62
  | ⟨58, _⟩ => exact h174
  | ⟨59, _⟩ => exact h198
  | ⟨n+60, h⟩ => omega

theorem scalar (W : E * H 1 3 = H 1 3 * E) (P : E * bit = bit * E)
    (h : E *ᵥ Pi.single (0 : Site) 1 = c • (Pi.single (0 : Site) 1 : Site → ℂ)) :
    E = c • (1 : Sq) := by
  have f := all_sites W P (c := c) (by rw [Fixed, single]; exact h)
  ext i j
  have a := f j
  rw [Fixed, single] at a
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using congrFun a i

end Workers.Cyclic
