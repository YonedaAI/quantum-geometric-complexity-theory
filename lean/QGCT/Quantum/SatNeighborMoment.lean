module

public import QGCT.Quantum.SatNeighborSignals

/-!
# An expected leaf-cost lower bound at the actual oracle amplitudes
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatNeighbor

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum
open scoped Classical BigOperators

variable {n L : ℕ} {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}
    {P Q : Finset (BitString n)}
variable {I : Type} [Fintype I] {θ : BitString n → I}
    {A Z : Type*} [Fintype A] [Fintype Z]
    {D : Process (BitString n) A Z} {T : ℕ} {δ : ℝ}
    {l : ℕ → A → I → ℕ}
namespace Process

/-- Expected leaf cost in the minus subspace, with uniform input. -/
def load (D : Process (BitString n) A Z) (θ : BitString n → I)
    (l : ℕ → A → I → ℕ) (t : ℕ) :=
  (∑ u : A × Z, ∑ x, (l t u.1 (θ x) : ℝ) * contrast (D.state t x) u ^ 2) / (2 * 2^n)

omit [Fintype I] in
lemma load_nonneg (D : Process (BitString n) A Z) (θ : BitString n → I)
    (l : ℕ → A → I → ℕ) (t : ℕ) : 0 ≤ D.load θ l t := by unfold load; positivity

omit [Fintype I] in
lemma norm_sum (D : Process (BitString n) A Z) (t : ℕ) :
    (∑ u, ∑ x, contrast (D.state t x) u ^ 2) ≤ 2 * 2^n := by
  rw [sum_comm]
  refine (sum_le_sum fun x _ => contrast_mass (D.state t x)).trans_eq ?_
  simp [mul_comm]

omit [Fintype I] in
lemma price_sq (D : Process (BitString n) A Z) (θ : BitString n → I)
    (l : ℕ → A → I → ℕ) (t : ℕ) : D.price θ l t ^ 2 ≤ D.load θ l t := by
  let a (z : (A × Z) × BitString n) := contrast (D.state t z.2) z.1
  let b (z : (A × Z) × BitString n) := Real.sqrt (l t z.1.1 (θ z.2))
  have h := sum_mul_sq_le_sq_mul_sq univ (fun z => b z * a z) a
  simp only [Fintype.sum_prod_type (α₂:=BitString n), a,b,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),
    mul_assoc,← sq] at h
  have hi := h.trans (mul_le_mul_of_nonneg_left (D.norm_sum t) (by positivity))
  rw [price,bill,load,div_pow,div_le_iff₀ (by positivity : 0 < (2 * (2:ℝ)^n)^2)]
  exact hi.trans_eq (by field_simp)

omit [Fintype I] in
lemma load_le {t M : ℕ} (hm : ∀ a i, l t a i ≤ M) :
    D.load θ l t ≤ M := by
  rw [load,div_le_iff₀ (by positivity : (0:ℝ) < 2 * 2^n)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (D.norm_sum t) (Nat.cast_nonneg _))
  simp only [mul_sum]
  exact sum_le_sum fun u _ => sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm u.1 (θ x))) (sq_nonneg _)

omit [Fintype I] in
lemma prices_sq (D : Process (BitString n) A Z) (θ : BitString n → I)
    (l : ℕ → A → I → ℕ) (T : ℕ) :
    (∑ t ∈ range T, D.price θ l t)^2 ≤ T * ∑ t ∈ range T, D.load θ l t := by
  have h := sum_mul_sq_le_sq_mul_sq (range T) (fun _ => (1 : ℝ)) (D.price θ l)
  simp at h
  exact h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => D.price_sq θ l t)
    (Nat.cast_nonneg _))

variable {f : BooleanFunction n}

theorem load_lower (hq : D.Offers θ l T) (hp : D.Public θ T)
    (hg : D.Separates T f (1/3)) :
    (max 0 (drift f - drift θ)) ^ 2 ≤
      36^2 * (T * ∑ t ∈ range T, D.load θ l t) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (D.prices_sq θ l T) (by norm_num))
  rw [← mul_pow]
  apply pow_le_pow_left₀ (le_max_left _ _)
  refine max_le ?_ (by linarith only [bounded hq hp hg])
  unfold price bill
  positivity

theorem size_lower (hq : D.Offers θ l T) (hp : D.Public θ T)
    (hg : D.Separates T f (1/3)) {M : ℕ} (hm : ∀ t < T, ∀ a i, l t a i ≤ M) :
    (max 0 (drift f - drift θ)) ^ 2 ≤ 36^2 * T^2 * (M:ℝ) := by
  have h := sum_le_sum (s:=range T) (fun t ht =>
    load_le (D:=D) (θ:=θ) (hm t (mem_range.mp ht)))
  rw [sum_const,card_range,nsmul_eq_mul] at h
  exact (load_lower hq hp hg).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (by norm_num)).trans_eq (by ring))

end Process

end QGCT.Quantum.SatNeighbor
