module

public import QGCT.Gap.CubeCompare

/-!
# Strict savings under a self-dual majority encoding

The signed image of a self-dual wire is just the majority of the
wire and two fresh input bits. This preserves the decrease and
ordinary profile cost while it can strictly decrease the optimal
submodular price. The two nine-bit examples also depend on all
their input bits.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.FourCube

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ}

def UsesEveryBit (f : BooleanFunction n) :=
  ∀ i, ∃ x, f (Function.update x i (!(x i))) ≠ f x

theorem parity_uses (n : ℕ) : UsesEveryBit (parity n) := by
  intro i
  exact ⟨fun _ => false,by rw [parity_update_not]; simp⟩

theorem comparator_uses : UsesEveryBit comparator := by
  intro i
  let x : BitString 9 := fun _ => false
  have hf : negParity 7 (fun _ => false) = true := by
    simp [negParity,parity_eq_decide_weight,BitString.weight]
  have hd : SelfDual (negParity 7) := (parity_dual (by decide : 7%2=1)).neg
  induction i using Fin.cases with
  | zero =>
    refine ⟨x,?_⟩
    rw [comparator,majority_form hd,majority_form hd]
    have he : lowerBits (lowerBits (Function.update x 0 (!(x 0)))) = fun _ => false := by
      funext j
      simp [lowerBits,x]
    rw [he,hf]
    simp [med,x]
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      refine ⟨x,?_⟩
      change signedWire (negParity 7) (Function.update x 1 (!(x 1))) ≠ _
      rw [comparator,majority_form hd,majority_form hd]
      have he : lowerBits (lowerBits (Function.update x 1 (!(x 1)))) = fun _ => false := by
        funext j
        change Function.update x 1 true j.succ.succ = false
        rw [Function.update_of_ne (by fin_cases j <;> decide)]
      rw [he,hf]
      simp [med,x]
    | succ i =>
      let z : BitString 7 := fun _ => false
      refine ⟨face z,?_⟩
      have he : Function.update (face z) i.succ.succ (!(face z i.succ.succ)) =
          face (Function.update z i (!(z i))) := by
        funext j
        induction j using Fin.cases with
        | zero => rw [Function.update_of_ne (by fin_cases i <;> decide)]; rfl
        | succ j =>
          induction j using Fin.cases with
          | zero => rw [Function.update_of_ne (by fin_cases i <;> decide)]; rfl
          | succ j =>
            by_cases hj : j = i
            · subst j
              simp [face]
            simp [face,hj]
      rw [he]
      change readWire (signedWire (negParity 7)) _ ≠ readWire (signedWire (negParity 7)) _
      rw [read_signed]
      simp [negParity,parity_update_not]

theorem signed_no_increase (S : Pool n) :
    invariantRate 2 (signedPool S) + asymmetry S ≤ invariantRate 2 S := by
  rw [signed_rate]
  exact asymmetry_lower S

theorem majority_encoding_gap :
    SelfDual (parity 9) ∧
    decrease (panel {signedWire (parity 9)}) = decrease (panel {parity 9}) ∧
    profileCost 2 {signedWire (parity 9)} = profileCost 2 {parity 9} ∧
    invariantRate 2 {signedWire (parity 9)} + 1/10 ≤ invariantRate 2 {parity 9} := by
  have hd : SelfDual (parity 9) := parity_dual (by decide)
  have hr : invariantRate 2 {signedWire (parity 9)} = 5/2 := by
    rw [← signed_singleton,signed_rate,inversion_rate_formula (parity_decrease 9)]
    norm_num [show level (9/2) = 2 by decide,show slots (9/2) = 2 by decide,
      show excess (9/2) = 1 by decide]
  refine ⟨hd,signed_decrease hd,?_,by rw [hr]; linarith only [parity_rate]⟩
  rw [two_row_single,ite_eq_left (show SelfDual (signedWire (parity 9)) from signed_dual _),
    two_row_single,ite_eq_left hd,inversions,inversions,signed_decrease hd]

end QGCT.Gap.Slices.FourCube
