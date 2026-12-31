module

public import QGCT.Torsion.Gap

/-!
# The two ping-pong domains on a single qubit

Use coordinates a = sqrt(1-t²) x − t y, b = y. The reflection
interchanges them exactly. A nonidentity tick carries |a| < |b|
strictly to |b| < |a| in the chosen valuation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Torsion

abbrev Column := Matrix (Fin 2) (Fin 1) ℂ

def a (t : ℝ) (v : Column) : ℂ := Real.sqrt (1-t^2) * v 0 0 - t * v 1 0

def b (v : Column) : ℂ := v 1 0

variable {t : ℝ} (h : |t| < 1) (V : ValuationSubring ℂ)

theorem interchange (v : Column) :
    a t (R h • v) = b v ∧ b (R h • v) = a t v := by
  have he : (Real.sqrt (1-t^2) : ℂ)^2 = 1 - (t : ℂ)^2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by nlinarith [sq_abs t,abs_nonneg t])]
    push_cast
    rfl
  rw [GeneralLinearGroup.smul_def]
  change a t (reflect t * v) = b v ∧ b (reflect t * v) = a t v
  simp [a,b,reflect,Matrix.mul_apply,Fin.sum_univ_two]
  constructor
  · linear_combination (v 1 0) * he
  ring

theorem tick_pow (k : ℕ) : (U ^ k).val = !![1,0;0,phase ^ k] := by
  rw [Units.val_pow_eq_pow_val]
  change tick ^ k = _
  induction k with
  | zero => simp [one_fin_two]
  | succ k ih => rw [pow_succ,ih,tick,mul_fin_two]; simp [pow_succ]

theorem coordinates (t : ℝ) (v : Column) (k : ℕ) :
    a t (U ^ k • v) = a t v + t * (1 - phase^k) * b v ∧
      b (U ^ k • v) = phase^k * b v := by
  rw [GeneralLinearGroup.smul_def,tick_pow]
  simp [a,b,Matrix.mul_apply,Fin.sum_univ_two]
  ring

def side (t : ℝ) (i : Bool) : Set Column :=
  if i then {v | V.valuation (a t v) < V.valuation (b v)}
  else {v | V.valuation (b v) < V.valuation (a t v)}

theorem flip {v : Column} (hv : v ∈ side V t false) : R h • v ∈ side V t true := by
  change V.valuation (a t _) < V.valuation (b _)
  rw [(interchange h v).1,(interchange h v).2]
  exact hv

theorem turn (hg : Large V t) {k : ℕ} (hk : 0 < k) (hl : k < 6)
    {v : Column} (hv : v ∈ side V t true) : U ^ k • v ∈ side V t false := by
  change V.valuation (a t v) < V.valuation (b v) at hv
  change V.valuation (b _) < V.valuation (a t _)
  have hq : (phase ^ k) ^ 6 = 1 := by rw [← pow_mul,mul_comm,pow_mul,sixth,one_pow]
  rw [(coordinates t v k).1,(coordinates t v k).2,map_mul,norm_one V (by decide) hq,one_mul]
  have hl' : V.valuation (b v) < V.valuation (t * (1-phase^k) * b v) := by
    rw [map_mul]
    simpa using mul_lt_mul_of_pos_right (hg k hk hl) (lt_of_le_of_lt zero_le hv)
  rw [V.valuation.map_add_eq_of_lt_right (hv.trans hl')]
  exact hl'

include h in
theorem nonempty (i : Bool) : (side V t i).Nonempty := by
  let v : Column := !![1;0]
  have hx : v ∈ side V t false := by
    change V.valuation (b v) < V.valuation (a t v)
    have hs : 0 < 1-t^2 := by nlinarith [sq_abs t,abs_nonneg t]
    simp [b,a,v]
    exact lt_of_le_of_ne zero_le (Ne.symm ((map_ne_zero V.valuation).mpr (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne')))
  cases i
  · exact ⟨v,hx⟩
  exact ⟨_,flip h V hx⟩

end QGCT.Torsion
