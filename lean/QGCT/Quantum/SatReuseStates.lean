module

public import QGCT.Quantum.SatReuseCapacity

/-!
# Orthogonal unit witnesses on disjoint input cells
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatReuse

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n k m : ℕ} {C : Circuit signature n 1}

variable (h : 3*m ≤ k)

def norm (z : BitString m) := Real.sqrt (energy (packet h z) univ)

def state (z : BitString m) (x : BitString (k+1)) := packet h z x / norm h z

lemma packet_pos (z : BitString m) : 0 < energy (packet h z) univ :=
  nonzero h ⟨z,by simp⟩

lemma norm_pos (z : BitString m) : 0 < norm h z :=
  Real.sqrt_pos.mpr (packet_pos h z)

lemma state_unit (z : BitString m) : energy (state h z) univ = 1 := by
  have hs : norm h z ^ 2 = energy (packet h z) univ :=
    Real.sq_sqrt (packet_pos h z).le
  simp only [energy,state,div_pow,← sum_div]
  exact (div_eq_iff (pow_ne_zero 2 (norm_pos h z).ne')).mpr (by rw [one_mul,hs];rfl)

theorem state_disjoint {z z' : BitString m} (hz : z ≠ z') (x : BitString (k+1)) :
    state h z x * state h z' x = 0 := by
  rw [state,state,div_mul_div_comm,packet_disjoint h hz,zero_div]

lemma state_global (z : BitString m) : quotient (graph h) (state h z) = m := by
  let f := fun t => (if t = z then (1:ℝ) else 0) / norm h z
  exact price h (f:=f) ⟨z,by simp [f,(norm_pos h z).ne']⟩

lemma state_channel (z : BitString m) : quotient (channel h z) (state h z) = m := by
  refine Eq.trans ?_ (state_global h z)
  have he : scaleBy (channel h z) (state h z) = scaleBy (graph h) (state h z) := by
    funext x y
    by_cases hx : tag h x = z <;> by_cases hy : tag h y = z <;>
      simp [channel,scaleBy,state,packet,hx,hy]
  rw [quotient,quotient,he]

/-- m of the tag classes suffice, with a constant eigenvalue across
all classes. -/
def oneHot (m : ℕ) : Fin m ↪ BitString m where
  toFun i j := decide (j = i)
  inj' := by
    intro i j he
    simpa using congrFun he i

theorem cubic :
    (∑ i : Fin m, quotient (channel h (oneHot m i)) (state h (oneHot m i)) ^ 2) = (m:ℝ)^3 := by
  simp only [state_channel,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring


end QGCT.Quantum.SatReuse
