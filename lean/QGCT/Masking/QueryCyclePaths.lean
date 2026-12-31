module

public import QGCT.Masking.QueryCycleAmplitudes

/-!
# An explicit bound from the initial vector and intervening gates

The XOR oracle can at most double the total amplitude budget. Each
intervening gate contributes its column one-norm. The final test may
be any binary effect, even a dense one.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical

namespace Coherent.Cycles

variable {n t : ℕ} {L : ℝ} {Z : Type*} [Fintype Z]

def reverse (i : (BitString n × Z) × Bool) : (BitString n × Z) × Bool := (i.1,!i.2)

omit [Fintype Z] in
theorem reverse_inv : Function.Involutive (reverse (n := n) (Z := Z)) := by
  intro i
  simp [reverse]

theorem StateBudget.query {p : BooleanFunction n → Space n Z} (h : StateBudget t L p) :
    StateBudget (t+1) (2*L) (fun f => bitOracle Z f (p f)) := by
  obtain ⟨w,hw,hb⟩ := h
  refine ⟨fun i => w (reverse i) + w i,?_,?_⟩
  · have he : ∑ i, w (reverse i) = ∑ i, w i :=
      Equiv.sum_comp (reverse_inv.toPerm _) _
    rw [sum_add_distrib,he,two_mul]
    exact add_le_add hw hw
  rintro ⟨⟨a,z⟩,b⟩
  convert (hb ((a,z),!b)).choose (hb ((a,z),b)) a using 1
  · rfl
  funext f
  cases h : f a <;> simp [h]

def pathMass (x : Space n Z) (B : ℕ → ℝ) (t : ℕ) :=
  (∑ i, ‖x i‖) * ∏ j ∈ range t, (2*B j)

def Controlled (U : Gates n Z) (B : ℕ → ℝ) (t : ℕ) :=
  ∀ j < t, 0 ≤ B j ∧ Columns (U j).toLinearEquiv.toLinearMap (B j)

theorem state (x : Space n Z) (U : Gates n Z) (B : ℕ → ℝ) (ht : Controlled U B t) :
    StateBudget t (pathMass x B t) (fun f => queryRun x U (bitOracle Z f) t) := by
  induction t with
  | zero =>
    rw [pathMass,range_zero,prod_empty,mul_one]
    exact StateBudget.const n x
  | succ t ih =>
    have hh := ih (fun j hj => ht j (Nat.lt_succ_of_lt hj))
    have hb := ht t (Nat.lt_succ_self _)
    rw [show pathMass x B (t+1) = 2*pathMass x B t * B t by
      rw [pathMass,pathMass,prod_range_succ];ring]
    exact hh.query.map hb.1 hb.2

theorem budget (E : Experiment n t) {B : ℕ → ℝ} (h : Controlled E.U B t) :
    AcceptanceBudget E (pathMass E.x B t ^ 2) :=
  (state E.x E.U B h).effect E.symm E.effect

theorem exists_budget (E : Experiment n t) : ∃ a, AcceptanceBudget E a := by
  let I := (BitString n × E.Z) × Bool
  let B := fun _ : ℕ => (Fintype.card I : ℝ)
  have hb : Controlled E.U B t := by
    intro j _
    refine ⟨Nat.cast_nonneg _,fun i => ?_⟩
    have hh (k : I) : ‖Entry (E.U j).toLinearEquiv.toLinearMap i k‖ ≤ 1 :=
      (PiLp.norm_apply_le (E.U j (EuclideanSpace.basisFun I ℂ i)) k).trans
        ((E.U j).norm_map _ |>.trans ((EuclideanSpace.basisFun I ℂ).norm_eq_one i)).le
    apply (sum_le_sum (fun k _ => hh k)).trans
    simp [B]
  exact ⟨_,budget E hb⟩

end Coherent.Cycles

end QGCT.Masking
