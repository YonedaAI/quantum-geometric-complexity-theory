module

public import QGCT.Gap.MycIteration

/-!
# A submodular gate price from the dual vertex weights

Sum the truncated path charges with their integer weights and
add a one-time activation charge of a−b. The first gate can only
gain on a stable set of weight at most b. Subsequent gates can
gain at most the full weight a.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Fan

variable {V : Type} [Fintype V] {G : V → V → Prop} {a b n : ℕ} {S T : Pool n}

namespace Diagram

variable (D : Diagram G n) (R : Ratio G a b)

def score (S : Pool n) := ∑ v, R.w v * Fan.charge (D.path v) S

theorem score_free (hs : initial S) : D.score R S = 0 := by
  apply Finset.sum_eq_zero
  intro v _
  rw [Fan.charge,drops_free (D.path v).chain hs.2]
  simp

theorem first_score (hs : initial S) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S) :
    D.score R (insert (applyGate o v) S) ≤ b := by
  refine le_trans ?_ (R.stable _ (D.stable hs o v hv))
  apply Finset.sum_le_sum
  intro i _
  apply Nat.mul_le_mul_left
  have hh : Fan.charge (D.path i) (insert (applyGate o v) S) ≤ 1 := by
    have ht := Fan.charge_step (D.path i) S o v hv
    simpa [Fan.charge,drops_free (D.path i).chain hs.2] using ht
  by_cases hi : i ∈ D.gain (insert (applyGate o v) S)
  · simpa only [present,hi,ite_true] using hh
  simp only [present,hi,ite_false]
  exact le_of_not_gt hi

theorem score_square (S T : Pool n) :
    D.score R (S ∪ T) + D.score R (S ∩ T) ≤ D.score R S + D.score R T := by
  unfold score
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add,← mul_add]
  exact Nat.mul_le_mul_left _ (Fan.charge_square _ _ _)

theorem score_step (S : Pool n) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S) :
    D.score R (insert (applyGate o v) S) ≤ D.score R S + a := by
  unfold score
  have hh (i : V) := Nat.mul_le_mul_left (R.w i) (Fan.charge_step (D.path i) S o v hv)
  simpa only [mul_add,mul_one,Finset.sum_add_distrib,R.total] using
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i))

def price : SubmodPrice n a where
  value S := D.score R S + activation (a-b+1) S
  mono _ _ h := Nat.add_le_add
    (Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Fan.charge_mono _ h)))
    (activation_mono _ h)
  free := by rw [D.score_free R (initial_inputs n)]; simp [activation,initial_inputs]
  submod S T := by
    rw [add_add_add_comm,add_add_add_comm (D.score R S)]
    exact Nat.add_le_add (D.score_square R S T) (activation_square _ _ _)
  step S o v hv := by
    by_cases hs : initial S
    · have hh := D.first_score R hs o v hv
      have := R.order
      unfold activation
      split_ifs <;> omega
    have hh := D.score_step R S o v hv
    unfold activation
    split_ifs <;> omega

theorem invariant : ProfileInvariant 2 (D.price R).value := by
  intro S T h
  have he (U : Pool n) : (D.price R).value (hull 2 U) = (D.price R).value U := by
    simp only [price,score,Fan.charge,drops_hull,activation,initial_hull]
  rw [← he S,profile_eq_iff.mp h,he]

theorem numerator (h : D.Full S) : (D.price R).value S + b = 3*a := by
  simp only [price,score,h.2,← Finset.sum_mul,R.total,activation,h.1,ite_false]
  have := R.order
  omega

end Diagram

end QGCT.Gap.Slices.Colors
