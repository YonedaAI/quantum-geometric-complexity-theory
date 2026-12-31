module

public import QGCT.Cycles.LineDiagram
public import QGCT.TensorPricing.GraphOptimal

/-!
# Subadditive prices on finite bond dimensions

Dimension zero represents the zero matrix at no cost. Physical edge
dimensions are always positive. Both the logarithm and its ceiling are
included, so aggregation across a cut respects both price conventions.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset
open scoped Classical

namespace QGCT.Cycles

namespace Line
open QGCT.TensorPricing

variable {n m k : ℕ} {K : Type*} [Field K] {F : List Bool → K}

structure Rate where
  pay : ℕ → ℝ
  zero : pay 0 = 0
  one : pay 1 = 0
  mono : Monotone pay
  submul : ∀ {a b}, 0 < a → 0 < b → pay (a * b) ≤ pay a + pay b

def logRate : Rate where
  pay := bits
  zero := by simp [bits]
  one := bits_one
  mono := by
    intro a b h
    rcases Nat.eq_zero_or_pos a with rfl|ha
    · simpa [bits] using bits_nonneg b
    exact bits_mono ha h
  submul := fun ha hb => (bits_mul ha hb).le

def wholeRate : Rate where
  pay := fun d => Nat.clog 2 d
  zero := by simp
  one := by simp
  mono := fun _ _ h => Nat.cast_le.mpr (Nat.clog_mono_right _ h)
  submul := by
    intro a b _ _
    rw [← Nat.cast_add,Nat.cast_le,Nat.clog_le_iff_le_pow (by decide : 1 < 2),pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

def Rate.Calibrated (η : Rate) := ∀ d : ℕ, η.pay (2 ^ d) = d

theorem logRate_calibrated : logRate.Calibrated := by
  intro d
  simp [logRate]

theorem wholeRate_calibrated : wholeRate.Calibrated := by
  intro d
  simp [wholeRate,Nat.clog_pow 2 d (by decide)]

variable (η : Rate)

theorem Rate.nonneg (t : ℕ) : 0 ≤ η.pay t := η.zero ▸ η.mono (Nat.zero_le t)

theorem Rate.free (h : k ≤ 1) : η.pay k = 0 :=
  le_antisymm ((η.mono h).trans_eq η.one) (η.nonneg k)

theorem Rate.idle (t : ℕ) : η.pay (max 1 t) = η.pay t := by
  rcases Nat.eq_zero_or_pos t with rfl|ht
  · simp [η.zero,η.one]
  rw [max_eq_right ht]

theorem Rate.bound {E : Type*} (s : Finset E) (d : E → ℕ) (hd : ∀ e, 0 < d e)
    (h : k ≤ ∏ e ∈ s, d e) : η.pay k ≤ ∑ e ∈ s, η.pay (d e) := by
  refine (η.mono h).trans ?_
  clear h
  induction s using Finset.induction_on with
  | empty => simp [η.one]
  | @insert e s he ih =>
    rw [prod_insert he,sum_insert he]
    exact (η.submul (hd e) (prod_pos (fun i _ => hd i))).trans (add_le_add_right ih _)

def price (F : List Bool → K) (n : ℕ) :=
  ∑ k ∈ range (n+1), η.pay (slice F k (n-k)).rank

theorem price_tail (F : List Bool → K) (n : ℕ) :
    price η F n = ∑ k ∈ range n, η.pay (slice F k (n-k)).rank := by
  rw [price,sum_range_succ,η.free,add_zero]
  exact (rank_le_card_width _).trans (by simp [Config])

def Diagram.cost {V E P : Type*} [Fintype E] [PseudoMetricSpace P]
    (G : Diagram V E K n) (p : V → P) :=
  G.graph.weightedLength p (fun e => η.pay (G.dim e))


end Line

end QGCT.Cycles
