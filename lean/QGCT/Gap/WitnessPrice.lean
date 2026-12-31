module

public import QGCT.Gap.Charge

/-!
# Pair-capacity dual weights give actual gate prices

Assign a nonnegative integer weight to each triple. If every pair lies
in triples of total weight at most b, charging b for each target and
the indicated weight for presence of a witness gives an integer-valued
submodular price of gate budget b.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b : ℕ} {F : Family n} {w : Triple n → ℕ}

def pairLoad (F : Family n) (w : Triple n → ℕ) (D : Pair n) :=
  ∑ T ∈ F, if Hit T D then w T else 0

def Capacity (F : Family n) (b : ℕ) (w : Triple n → ℕ) : Prop :=
  ∀ D, pairLoad F w D ≤ b

def valuation (F : Family n) (b : ℕ) (w : Triple n → ℕ) (A : Config n) :=
  b * total F A + ∑ T ∈ F, w T * hits T A

theorem Capacity.bound (h : Capacity F b w) (u : Pairs n) :
    ∑ T ∈ F, w T * multiplicity T u ≤ b * u.card := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons D u ih =>
    rw [← Multiset.singleton_add,Multiset.card_add,Nat.mul_add]
    simp only [multiplicity_add,Nat.mul_add,sum_add_distrib]
    apply Nat.add_le_add _ ih
    simpa [pairLoad,mul_ite] using h D

@[simp] theorem valuation_add (F : Family n) (b : ℕ) (w : Triple n → ℕ) (A B : Config n) :
    valuation F b w (A+B) = valuation F b w A + valuation F b w B := by
  simp only [valuation,total_add,hits_add,mul_add,sum_add_distrib]
  omega

theorem valuation_mono (F : Family n) (b : ℕ) (w : Triple n → ℕ) {S R : Pool n}
    (h : S ⊆ R) : valuation F b w {S} ≤ valuation F b w {R} :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (total_discard F h))
    (sum_le_sum fun T _ => Nat.mul_le_mul_left _ (hits_discard T h))

theorem valuation_submod (F : Family n) (b : ℕ) (w : Triple n → ℕ) (S R : Pool n) :
    valuation F b w {S ∪ R} + valuation F b w {S ∩ R} ≤
      valuation F b w {S} + valuation F b w {R} := by
  rw [← valuation_add,← valuation_add,valuation,valuation,total_swap]
  exact Nat.add_le_add_left
    (sum_le_sum fun T _ => Nat.mul_le_mul_left _ (hits_swap T S R)) _

theorem Capacity.gate (h : Capacity F b w) (S : Pool n) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ j, v j ∈ S) :
    valuation F b w {insert (applyGate o v) S} ≤ valuation F b w {S} + b := by
  obtain ⟨u,hu,hh⟩ := charge_gate F S o v hv
  have hm := Nat.mul_le_mul_left b hu
  have ht := sum_le_sum (fun T ht => Nat.mul_le_mul_left (w T) (hh T ht))
  have hc := h.bound u
  rw [mul_add,mul_add,mul_one] at hm
  simp only [mul_add,sum_add_distrib] at ht
  unfold valuation
  omega

def Capacity.price (h : Capacity F b w) : SubmodPrice n b where
  value S := valuation F b w {S}
  mono _ _ hs := valuation_mono F b w hs
  free := by simp only [valuation,total_inputs,hits_inputs,mul_zero,sum_const_zero,add_zero]
  submod := valuation_submod F b w
  step := h.gate

theorem Capacity.price_value (h : Capacity F b w) :
    h.price.value (outputs F) = b * F.card + ∑ T ∈ F, w T := by
  change valuation F b w {outputs F} = _
  rw [valuation,total_outputs]
  congr 1
  exact sum_congr rfl fun T ht => by rw [hits_outputs ht,mul_one]

end QGCT.Gap.Cover
