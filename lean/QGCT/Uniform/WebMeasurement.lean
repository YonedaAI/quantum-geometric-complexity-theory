module

public import QGCT.Uniform.CompactLimit
public import QGCT.TensorPricing.Euclidean

/-!
# Finite-block geometric measurements

A three-terminal network has a genuine finite-block excess in
Euclidean geometry. Its normalized response nevertheless gives the
same essential commutators as the language indicator for every
positive block length, including lengths depending on the word.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open QGCT.TensorPricing QGCT.TensorPricing.Triangle Filter
open Real (log exp)
open scoped Topology Classical

namespace QGCT.TensorPricing.Sites

variable {P : Type*} [PseudoMetricSpace P] (A : Sites P) (K : Type*) [Field K]

theorem price_one : A.price K 1 = 0 := by
  have hl := A.price_lower K (show 0 < 1 by decide)
  have hu := csInf_le (A.cost_bdd K (by decide : 0 < 1))
    (A.direct_cost (by decide : 0 < 1) (supports_path K 1))
  apply le_antisymm
  · simpa [weighted,price] using hu
  simpa using hl

def response (r t : ℕ) := 1 - exp (-(A.price K (r^t) / t / A.half))

@[simp] theorem response_one (t : ℕ) : A.response K 1 t = 0 := by
  simp [response,A.price_one K]

variable {t r : ℕ}

theorem response_bound (hr : 0 < r) (ht : 0 < t) :
    1-1/(r:ℝ) ≤ A.response K r t := by
  have h₁ : log r ≤ A.price K (r^t) / t / A.half := by
    rw [le_div_iff₀ A.half_pos,le_div_iff₀ (Nat.cast_pos.mpr ht)]
    have he := A.price_lower K (Nat.pow_pos (n := t) hr)
    rw [Nat.cast_pow,Real.log_pow] at he
    linarith only [he]
  unfold response
  apply sub_le_sub_left
  rw [one_div,← Real.exp_log (show 0 < (r:ℝ) from Nat.cast_pos.mpr hr),← Real.exp_neg]
  exact Real.exp_le_exp.mpr (neg_le_neg h₁)

theorem response_limit (hr : 0 < r) :
    Tendsto (fun t : ℕ => A.response K r t) atTop (𝓝 (1-1/(r:ℝ))) := by
  by_cases h : r = 1
  · simp [h]
  have he := (A.power_limit K (show 2 ≤ r by omega)).div_const A.half
  rw [mul_div_cancel_left₀ _ A.half_pos.ne'] at he
  have ho := tendsto_const_nhds (x := (1:ℝ)) |>.sub he.neg.rexp
  rw [Real.exp_neg,Real.exp_log (Nat.cast_pos.mpr hr),← one_div] at ho
  exact ho

end QGCT.TensorPricing.Sites

namespace QGCT.Uniform

variable {P : Type*} [PseudoMetricSpace P] (A : Sites P) (K : Type*) [Field K]
  (D : Description) (t : Word → ℕ) (ht : ∀ x, 0 < t x)

def labels (x : Word) := (Fiber.carrier (D.copies x)).rank

theorem labels_eq (x : Word) :
    labels D x = 2^x.length * D.multiplicity x + 1 := by
  rw [labels,Fiber.rank,D.copies_count]

theorem labels_pos (x : Word) : 0 < labels D x := by rw [labels_eq]; exact Nat.succ_pos _

theorem signal_rank (x : Word) :
    D.signal.reading.value x = 1 - 1/(labels D x:ℝ) := by
  rw [labels_eq,D.signal_value,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

def geometric (ht : ∀ x, 0 < t x) : Reading where
  value x := A.response K (labels D x) (t x)
  lo x := (D.signal.reading.lo x).trans ((signal_rank D x).le.trans
    (A.response_bound K (labels_pos D x) (ht x)))
  hi _ := sub_le_self _ (Real.exp_pos _).le

include ht in
theorem geometric_calibrated : Calibrated D (geometric A K D t ht) := by
  intro x
  constructor
  · rw [signal_rank]
    exact A.response_bound K (labels_pos D x) (ht x)
  rw [detect_value D.language x]
  split
  · exact Reading.hi _ _
  next h =>
    have hz : D.multiplicity x = 0 := Nat.eq_zero_of_not_pos (mt (D.mem_iff_count x).mpr h)
    simp [geometric,labels_eq,hz]

theorem geometric_limit (x : Word) :
    Tendsto (fun k : ℕ => A.response K (labels D x) k) atTop (𝓝 (D.signal.reading.value x)) := by
  rw [signal_rank]
  exact A.response_limit K (labels_pos D x)

theorem geometric_strict {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (T : Sites P) (ht : ∀ x, 0 < t x) {x : Word} (hx : x ∈ D.language) :
    D.signal.reading.value x < (geometric T K D t ht).value x := by
  have hr : 2 ≤ labels D x := by
    rw [labels_eq]
    have hh : 0 < D.multiplicity x := (D.mem_iff_count x).mp hx
    exact Nat.succ_le_succ (Nat.mul_pos (by positivity) hh)
  have hp : 2 ≤ labels D x ^ t x := by
    exact hr.trans (Nat.le_self_pow (ht x).ne' _)
  have he := T.euclidean_strict K hp
  rw [Nat.cast_pow,Real.log_pow] at he
  have h₁ : log (labels D x) < T.price K (labels D x ^ t x) / t x / T.half := by
    rw [lt_div_iff₀ T.half_pos,lt_div_iff₀ (Nat.cast_pos.mpr (ht x))]
    linarith only [he]
  rw [signal_rank]
  change _ < 1 - exp _
  apply sub_lt_sub_left
  rw [one_div,← Real.exp_log (show 0 < (labels D x:ℝ) from Nat.cast_pos.mpr (labels_pos D x)),
    ← Real.exp_neg]
  exact Real.exp_lt_exp.mpr (neg_lt_neg h₁)

end QGCT.Uniform
