module

public import QGCT.Quantum.SatWeaveLength

/-!
# Formula projections at every sufficiently large input length
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

variable {e : BitString n → BitString L}

lemma formula_projection (hp : Projection e) (F : Formula signature L) :
    ∃ G : Formula signature n, G.leafSize ≤ F.leafSize ∧
      ∀ x, G.eval interpretation x = F.eval interpretation (e x) := by
  induction F with
  | input i =>
    obtain ⟨G,hg,he⟩ := input_formula hp i
    refine ⟨G,hg.trans ?_,he⟩
    rw [Formula.leafSize_input]
    unfold inputCost
    split <;> decide
  | gate op args ih =>
    choose F hF he using ih
    refine ⟨.gate op F,?_,fun x => ?_⟩
    · rw [Formula.leafSize_gate,Formula.leafSize_gate]
      exact sum_le_sum fun i _ => hF i
    rw [Formula.eval_gate,Formula.eval_gate]
    exact congrArg _ (funext fun i => he i x)

lemma formula_monotone {f : BooleanFunction n} {g : BooleanFunction L}
    (hp : Projection e) (he : ∀ x, g (e x) = f x) : formulaSize f ≤ formulaSize g := by
  obtain ⟨F,hf,hs⟩ := exists_computes_leafSize_eq g
  obtain ⟨G,hG,h⟩ := formula_projection hp F
  have hg : G.Computes interpretation f := fun x => (h x).trans ((hf _).trans (he x))
  exact (formulaSize_le hg).trans (hG.trans_eq hs)

abbrev extent (b : ℕ) := 2^b + b*(2^b/b)
abbrev slice (L : ℕ) := Prefix.sat.language.slice L

lemma fitted {B : ℕ} (h : 6000*2^B+740 ≤ L) :
    ∃ b, B ≤ b ∧ 6000*2^b+740 ≤ L ∧ L ≤ 13000*2^b := by
  have hx : ∃ i : ℕ, L < 6000*2^i+740 := ⟨L,by have := Nat.lt_two_pow_self (n:=L);omega⟩
  let i := Nat.find hx
  have hi : L < 6000*2^i+740 := Nat.find_spec hx
  have hb : B < i := by
    by_contra! hu
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hu
    omega
  let b := i-1
  have he := Nat.find_min hx (show b < i by unfold b;omega)
  rw [show i = b+1 by unfold b;omega,pow_succ] at hi
  have hp : 0 < 2^b := by positivity
  exact ⟨b,by unfold b;omega,by omega,by omega⟩

open Filter

theorem dense (B : ℕ) :
    ∀ᶠ L in atTop, ∃ b, B ≤ b ∧ 2 ≤ extent b ∧ extent b ≤ L ∧ L ≤ 13000*2^b ∧
      ∃ e : BitString (extent b) → BitString L, Projection e ∧
        ∀ x, slice L (e x) = andreev b (2^b/b) x := by
  filter_upwards [eventually_ge_atTop (6000*2^(max B 64)+740)] with L hL
  obtain ⟨b,hb,hl,hu⟩ := fitted hL
  have hh := Nat.mul_div_le (2^b) b
  have hh' := Nat.lt_two_pow_self (n:=b)
  exact ⟨b,by omega,by unfold extent;omega,by unfold extent;omega,hu,project_at (by omega) hl⟩

end QGCT.Quantum.SatWeave
