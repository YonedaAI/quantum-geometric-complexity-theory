module

public import QGCT.Catalog.SATCoinProduct
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Randomized
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.AcceptCount
public import CslibFrontier.Foundations.Analysis.ENNRealFraction

/-!
# The closed fair-coin semantics of CSLib

A good path outputs the exact singleton Boolean answer. The dyadic
success probability in the machine definition is the fraction of
these paths. All malformed outputs are counted as errors.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Coins

open Parity

variable {P : MultiTapePTM k Bool Q} {q j a : ℕ}

open Cslib.Probability
open scoped ENNReal

def good (P : MultiTapePTM k Bool Q) (p q T : ℕ) (z : Point d) :=
  univ.filter (fun u : BitString T => result P p q z u = [target z])

def chance (P : MultiTapePTM k Bool Q) (T : ℕ) (x : List Bool) :=
  ProbComp.eval (P.runClosed T x) [indicator sat.language x]

theorem probability (P : MultiTapePTM k Bool Q) (p q T : ℕ) (z : Point d) :
    chance P T (input p q z) = ((good P p q T z).card : ℝ≥0∞) / 2^T := by
  rw [chance,Parity.target_eq,P.eval_runClosed_eq_map_coins,BitString.uniformList_map_apply]
  simp only [P.runClosedCoins_eq_output_stepCoins]
  rfl

theorem credit_sum (P : MultiTapePTM k Bool Q) (p q T : ℕ) (z : Point d) :
    ∑ u : BitString T, credit P p q z u =
      2 * ((good P p q T z).card : ℝ) - 2^T := by
  have he (u : BitString T) : credit P p q z u =
      2*(if result P p q z u = [target z] then (1:ℝ) else 0)-1 := by
    unfold credit
    split <;> norm_num
  simp only [he,sum_sub_distrib,← mul_sum,sum_boole,sum_const,card_univ,nsmul_eq_mul,
    mul_one,BitString.card,good]
  push_cast
  rfl

theorem path_margin (P : MultiTapePTM k Bool Q) (p q T : ℕ) (z : Point d) :
    2/3 ≤ chance P T (input p q z) ↔
    (2:ℝ)^T ≤ 3*∑ u : BitString T, credit P p q z u := by
  rw [probability,credit_sum,ForMathlib.ENNReal.two_div_three_le_natCast_div_two_pow_iff]
  have he : 2 * 2^T ≤ 3*(good P p q T z).card ↔
      (2:ℝ) * 2^T ≤ 3*((good P p q T z).card : ℝ) := by norm_cast
  rw [he]
  constructor <;> intro h <;> linarith

theorem sufficient (h : ∀ z : Point d, 2/3 ≤ chance P T (input p q z)) :
    volume d T ≤ 3*surplus P d p q T := by
  have hs := sum_le_sum (s := univ) fun z _ => (path_margin P p q T z).mp (h z)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at hs
  exact hs


end Coins

end QGCT.Catalog.Split
