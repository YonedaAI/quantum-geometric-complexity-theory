module

public import QGCT.Catalog.SATWitnessFrame

/-!
# Acceptance events on ordinary and table-indexed coins

A verifier may produce malformed words. Only the singleton true
answer receives acceptance mass. Rejection probability at least two
thirds bounds that mass by one third.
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

namespace Witness

open Parity

variable {r j a g q : ℕ}

open Coins

variable {P : MultiTapePTM k Bool Q} {w : List Bool} {v : ℝ}

open Cslib.Probability
open scoped ENNReal

def ticket (p : Prop) : ℝ := if p then 1 else 0

def chanceOf (F : BitString T → Prop) := (∑ u, ticket (F u)) / (2:ℝ)^T

theorem chance_eq (F : BitString T → Prop) :
    chanceOf F = (↑(univ.filter F).card : ℝ) / 2^T := by
  simp only [chanceOf,ticket,sum_boole]

theorem chance_nonneg (F : BitString T → Prop) : 0 ≤ chanceOf F := by
  unfold chanceOf
  exact div_nonneg (sum_nonneg fun u _ => by unfold ticket; split <;> norm_num) (by positivity)

theorem chance_mono {F G : BitString T → Prop} (h : ∀ u, F u → G u) :
    chanceOf F ≤ chanceOf G := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) (by positivity)
  unfold ticket
  by_cases hu : F u
  · simp [hu,h u hu]
  simp only [hu,ite_false]
  split <;> norm_num

theorem table_chance (P : MultiTapePTM k Bool Q) (x : List Bool) (b : ℕ)
    (F : BitString T → Prop) :
    ∑ σ : Coins.Table T, ticket (F (draw P b (P.toNTM.initCfg x) σ)) =
      (Fintype.card (Coins.Table T) : ℝ) * chanceOf F := by
  have hs := sum_draw P b (P.toNTM.initCfg x) (fun _ : BitString T => (1:ℝ))
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,BitString.card] at hs
  push_cast at hs
  rw [sum_draw P b (P.toNTM.initCfg x) (fun u => ticket (F u)),hs,chanceOf]
  field_simp

def answer (P : MultiTapePTM k Bool Q) (x : List Bool) (u : BitString T) :=
  (P.stepCoins (List.ofFn u) (P.toNTM.initCfg x)).output

def rate (P : MultiTapePTM k Bool Q) (T : ℕ) (x : List Bool) (b : Bool) :=
  chanceOf (fun u : BitString T => answer P x u = [b])

theorem sufficient (P : MultiTapePTM k Bool Q) (T : ℕ) (x : List Bool) (b : Bool) :
    (2/3 : ℝ≥0∞) ≤ ProbComp.eval (P.runClosed T x) [b] ↔ (2/3 : ℝ) ≤ rate P T x b := by
  rw [P.eval_runClosed_eq_map_coins,BitString.uniformList_map_apply,
    ForMathlib.ENNReal.two_div_three_le_natCast_div_two_pow_iff]
  simp only [P.runClosedCoins_eq_output_stepCoins,rate,chance_eq]
  rw [div_le_div_iff₀ (by norm_num) (by positivity),mul_comm _ (3:ℝ)]
  norm_cast
  apply iff_of_eq
  congr 4

theorem disjoint (P : MultiTapePTM k Bool Q) (T : ℕ) (x : List Bool) :
    rate P T x true + rate P T x false ≤ 1 := by
  unfold rate chanceOf
  rw [← add_div,← sum_add_distrib,div_le_iff₀ (by positivity),one_mul]
  have hl (u : BitString T) :
      ticket (answer P x u = [true]) + ticket (answer P x u = [false]) ≤ 1 := by
    unfold ticket
    by_cases h : answer P x u = [true]
    · simp [h]
    simp only [h,ite_false,zero_add]
    split <;> norm_num
  have hs := sum_le_sum (s := univ) (fun u _ => hl u)
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,BitString.card,
    Nat.cast_pow,Nat.cast_ofNat] using hs


end Witness

end QGCT.Catalog.Split
