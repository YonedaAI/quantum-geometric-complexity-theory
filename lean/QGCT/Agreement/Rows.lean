module

public import QGCT.Agreement.Costs
public import QGCT.Window.Quarter

/-!
# Distinct addresses and signed multiplicities of a labelled experiment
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

variable (z : Fin m → BitString n) (f : BooleanFunction n)

abbrev support := univ.image z
abbrev Index := ↥(support z)
def row (i : Fin m) : Index z := ⟨z i,mem_image_of_mem z (mem_univ _)⟩

def signs (x : Index z) : ℝ :=
  (#{i | row z i = x} : ℝ) * sign (f x)

theorem signs_mass : mass (signs z f) = m := by
  have hh := sum_card_fiberwise_eq_card_filter univ univ (row z)
  simp only [mass,signs,abs_mul,sign_abs,mul_one,Nat.abs_cast,← Nat.cast_sum,hh]
  simp

def payoff (g : BooleanFunction n) := ∑ i, sign (f (z i)) * sign (g (z i))

theorem collected (g : BooleanFunction n) :
    payoff z f g = ∑ x : Index z, signs z f x * sign (g x) := by
  let p (x : Index z) := sign (f x) * sign (g x)
  change (∑ i, p (row z i)) = _
  rw [← sum_fiberwise' univ (row z) p]
  simp only [sum_const,nsmul_eq_mul,p,signs,mul_assoc]

theorem eq_output (R : Fin d → BitString n) (W : Fin k → BitString d)
    (w : BitString (d*d)) (a : BooleanFunction k) :
    let x : Index z → BitString d := fun i => Interpolation.project R i
    payoff z f (predict W w a ∘ Interpolation.project R) =
      output (features ∘ x) (Interpolation.project W ∘ x) (signs z f) w a := by
  intro x
  rw [collected,output]
  simp only [Function.comp_apply,predict_sign,x,mul_assoc]

theorem payoff_count (g : BooleanFunction n) :
    payoff z f g = 2*(Phase.count (Window.flags (labelled f z) g (fun _ => false)) : ℝ) - m := by
  rw [← Window.marked_count]
  have he (x : BitString n) : shift (fun _ => false) x = x := by funext i; simp [shift]
  simp only [payoff,correlation,he]

theorem margin {ε : ℝ} (hε : 0 ≤ ε) (hm : 0 < m) (g : BooleanFunction n)
    (hh : Window.stable ε m (Window.flags (labelled f z) g (fun _ => false))) :
    payoff z f g < (1-4*ε)*m := by
  rw [payoff_count]
  linarith [(Window.stable_count hε hm _).mp hh]

theorem distinct_card : Fintype.card (Index z) = #(support z) := Fintype.card_coe _

theorem support_le : #(support z) ≤ m :=
  card_image_le.trans_eq (by rw [card_univ,Fintype.card_fin])

theorem compress_rows (hd : #(support z) * #(support z) < 2^d) :
    ∃ R : Fin d → BitString n, Function.Injective (fun i : Index z => Interpolation.project R i) := by
  obtain ⟨R,hR⟩ := Interpolation.projected (support z) hd
  exact ⟨R,fun a b h => Subtype.ext (hR a.property b.property h)⟩
end QGCT.Agreement
