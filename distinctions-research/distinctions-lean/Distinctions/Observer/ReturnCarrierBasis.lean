module

public import Distinctions.Observer.ReturnCarrierSlides

@[expose] public section

/-!
# How three columns determine all eight

Any product of exchange pulses commutes with global bit reversal and
with the linear map sending each one-excitation vector to vacuum.
These two symmetries propagate an identity on the three one-excitation
columns to every other input. Neither symmetry is an extra physical gate.
-/

noncomputable section
namespace Distinctions.Observer.ReturnCarrier
open Complex Real Port

def invertBits : Gate := rewire fun w => (!w.1,!w.2.1,!w.2.2)
abbrev emptyWord : Word := (false,false,false)
abbrev fullWord : Word := (true,true,true)

def toVacuum : Gate where
  toFun v w := if w = emptyWord then v first + v second + v third else 0
  map_add' u v := by
    funext w
    simp only [Pi.add_apply]
    split <;> abel
  map_smul' c v := by
    funext w
    simp only [Pi.smul_apply, RingHom.id_apply]
    split <;> simp [mul_add]
  cont := by
    apply continuous_pi
    intro w
    by_cases h : w = emptyWord
    · simp only [h, if_true]
      exact ((continuous_apply first).add (continuous_apply second)).add (continuous_apply third)
    · simp only [if_neg h]
      exact continuous_const

def SymmetricTest (T : Gate) := Commute T A ∧ Commute T B ∧ Commute T C

theorem inversion : SymmetricTest invertBits := by
  refine ⟨?_,?_,?_⟩ <;> unfold Commute SemiconjBy <;> ext v w <;> rfl

theorem vacuum : SymmetricTest toVacuum := by
  refine ⟨?_,?_,?_⟩ <;> unfold Commute SemiconjBy <;> ext v ⟨a,b,c⟩ <;>
    cases a <;> cases b <;> cases c <;>
    simp [toVacuum, emptyWord, first, second, third, A, B, C, rewire] <;> abel

theorem central : SymmetricTest K := ⟨withA,withB,withC⟩

theorem decomposition (v : State) :
    v = v first • f.light + v second • s.light + v third • t.light +
      v emptyWord • toVacuum f.light +
      v (false,true,true) • invertBits f.light +
      v (true,false,true) • invertBits s.light +
      v (true,true,false) • invertBits t.light +
      v fullWord • invertBits (toVacuum f.light) := by
  funext ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    simp [Port.light, Port.word, first, second, third, emptyWord, fullWord,
      invertBits, rewire, toVacuum]

theorem propagate {U V : Gate}
    (cu : ∀ T, SymmetricTest T → Commute T U)
    (cv : ∀ T, SymmetricTest T → Commute T V)
    (h : ∀ i : Port, U i.light = V i.light) : U = V := by
  have lift {v : State} (T : Gate) (test : SymmetricTest T) (e : U v = V v) :
      U (T v) = V (T v) := by
    rw [← ContinuousLinearMap.mul_apply, (cu T test).symm.eq, ContinuousLinearMap.mul_apply,
      e, ← ContinuousLinearMap.mul_apply, (cv T test).eq, ContinuousLinearMap.mul_apply]
  apply ContinuousLinearMap.ext
  intro v
  rw [decomposition v]
  simp only [map_add, map_smul, h, lift _ vacuum (h f), lift _ inversion (h f),
    lift _ inversion (h s), lift _ inversion (h t), lift _ inversion (lift _ vacuum (h f))]

end Distinctions.Observer.ReturnCarrier
