module

public import QGCT.Agreement.Rows

/-!
# A list length lower bound with explicit margin and circuit budget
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

variable {s r : ℕ} {B ε : ℝ} {z : Fin m → BitString n} {f : BooleanFunction n}

def affordable (n s r d k : ℕ) : Prop :=
  ∀ a : BooleanFunction k, r*(9*n) + cost d k + Moments.size a ≤ s

theorem lower (hn : 16 ≤ n) (hr : d ≤ r * Sparse.width n)
    (hd : #(support z) * #(support z) < 2^d) (hs : affordable n s r d k)
    (hm : 0 < m) (hB : 0 < B)
    (hh : ∀ g, Small s g → B * payoff z f g < m) :
    B^2 * (2:ℝ)^k < 3*((2:ℝ)^k-1+#(support z)) := by
  obtain ⟨R,hR⟩ := compress_rows z hd
  let x (i : Index z) := Interpolation.project R i
  have hx : Function.Injective x := hR
  have hv : 0 < mass (signs z f) := by rw [signs_mass]; positivity
  rw [← distinct_card]
  apply list_bound hx ((feature_code d).comp hx) _ hv hB
  intro W w a
  have ha := hh _ ((predict_comp R hn hr W w a).trans (hs a))
  rw [eq_output] at ha
  rw [signs_mass]
  exact ha

theorem robust (hn : 16 ≤ n) (hr : d ≤ r * Sparse.width n)
    (hd : #(support z) * #(support z) < 2^d) (hs : affordable n s r d k)
    (hm : 0 < m) (he : 0 ≤ ε) (he' : ε < 1/4)
    (hh : ∀ g, Small s g → ∀ a, Window.stable ε m (Window.flags (labelled f z) g a)) :
    (2:ℝ)^k < 3*(1-4*ε)^2 * ((2:ℝ)^k - 1 + #(support z)) := by
  have hp : 0 < 1-4*ε := by linarith
  have hh' (g : BooleanFunction n) (hg : Small s g) :
      (1-4*ε)⁻¹ * payoff z f g < m := by
    rw [inv_mul_lt_iff₀ hp]
    exact margin z f he hm g (hh g hg _)
  have ht := lower hn hr hd hs hm (inv_pos.mpr hp) hh'
  rw [inv_pow,inv_mul_lt_iff₀ (by positivity)] at ht
  linarith only [ht]

theorem lower_length (hn : 16 ≤ n) (hr : d ≤ r * Sparse.width n)
    (hd : m*m < 2^d) (hs : affordable n s r d k)
    (hm : 0 < m) (he : 0 ≤ ε) (he' : ε < 1/4)
    (h : Window.Witness (Window.stable ε) m f (Small s)) :
    (2:ℝ)^k < 3*(1-4*ε)^2 * ((2:ℝ)^k - 1 + m) := by
  obtain ⟨z,hz⟩ := h
  apply (robust hn hr ((Nat.mul_le_mul (support_le z) (support_le z)).trans_lt hd)
    hs hm he he' hz).trans_le
  exact mul_le_mul_of_nonneg_left (add_le_add_right (Nat.cast_le.mpr (support_le z)) _)
    (by positivity)

theorem table_budget : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n s r d : ℕ,
    k*(r*(9*n) + cost d k) + 2*2^k ≤ k*s → affordable n s r d k := by
  obtain ⟨k₀,hk⟩ := Interpolation.lupanov
  refine ⟨k₀+1,?_⟩
  intro k h n s r d hu a
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
  rw [mul_add]
  exact (Nat.add_le_add_left (hk k (by omega) a) _).trans hu
end QGCT.Agreement
