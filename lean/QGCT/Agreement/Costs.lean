module

public import QGCT.Agreement.Signal

/-!
# Shared circuit costs of the quadratic sign and parity labels
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Agreement

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Masking QGCT.Masking.Rigidity QGCT.Masking.Coherent
open QGCT.Moments QGCT.Voting

variable {n m k d : ℕ} {I : Type*} [Fintype I]

open Interpolation

def cost (d k : ℕ) := d*d + 6*(d*d+1) + k*(6*(d+1)) + 4

theorem features_cost (d : ℕ) : poolCost (coordinates (features (d := d))) ≤ d*d := by
  let v (i : Fin (d*d)) (x : BitString d) := features x i
  have hh (i : Fin (d*d)) : Moments.size (v i) ≤ 1 := by
    have hx (i : Fin d) : (fun x : BitString d => x i) ∈ inputs d := ⟨i,rfl⟩
    exact ((Synthesis.of_mem (hx (finProdFinEquiv.symm i).1)).and
      (Synthesis.of_mem (hx (finProdFinEquiv.symm i).2))).complexity_le
  apply (range_cost v).trans
  simpa only [Moments.size,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using
    sum_le_sum (s := univ) (fun i _ => hh i)

theorem xor_size (f g : BooleanFunction n) :
    Moments.size (fun x => f x ^^ g x) ≤ Moments.size f + Moments.size g + 4 := by
  have hc (u : BooleanFunction n) :
      Synthesis interpretation (inputs n) {u} (Moments.size u) := by
    rw [Moments.size,← optimalPrice_singleton]
    exact pool_synthesis _ _
  exact ((hc f).xor (hc g)).complexity_le

def predict (W : Fin k → BitString d) (w : BitString (d*d)) (a : BooleanFunction k)
    (x : BitString d) : Bool := Amplifier.character w (features x) ^^ a (project W x)

theorem predict_size (W : Fin k → BitString d) (w : BitString (d*d)) (a : BooleanFunction k) :
    Moments.size (predict W w a) ≤ cost d k + Moments.size a := by
  apply (xor_size (Amplifier.character w ∘ features) (a ∘ project W)).trans
  have hx : Moments.size (Amplifier.character w) ≤ 6*(d*d+1) :=
    Amplifier.character_small le_rfl _
  apply (Nat.add_le_add_right (Nat.add_le_add (project_size _ _) (project_size _ _)) _).trans
  unfold cost
  have hf := features_cost d
  have hp := project_linear W
  omega

theorem predict_sign (W : Fin k → BitString d) (w : BitString (d*d)) (a : BooleanFunction k)
    (x : BitString d) :
    sign (predict W w a x) = (chi (features x) w:ℝ) * sign (a (project W x)) := by
  have hh : ∀ u v : Bool, sign (u ^^ v) = sign u * sign v := by
    intro u v
    cases u <;> cases v <;> norm_num [sign]
  rw [predict,hh,Amplifier.character_sign,chi_comm]

theorem predict_comp {r : ℕ} (R : Fin d → BitString n) (hn : 16 ≤ n) (hr : d ≤ r * Sparse.width n)
    (W : Fin k → BitString d) (w : BitString (d*d)) (a : BooleanFunction k) :
    Moments.size (predict W w a ∘ project R) ≤ r*(9*n) + cost d k + Moments.size a := by
  apply (project_size _ _).trans
  rw [Nat.add_assoc]
  exact Nat.add_le_add (packed R hn hr) (predict_size W w a)
end QGCT.Agreement
