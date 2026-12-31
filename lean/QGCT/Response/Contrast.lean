module

public import QGCT.Response.Entire
public import QGCT.Uniform.SectorTransfer

/-!
# Quadratic energies and polynomially many copies

For the pair at word length m, use m^2 copies. The response coefficient
is the difference of two no-click probabilities. Agreement of the
underlying predicate gives rapid decay, while opposite Boolean
answers give a contrast of at least one half.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open QGCT.Uniform QGCT.Uniform.Level Filter
open scoped Topology Classical

namespace QGCT.Response

def Faithful (A : Set Word) (v : Reading) :=
  ∀ x, (x ∈ A → 1 - 1/((x.length:ℝ)+1) ≤ v.value x) ∧
       (x ∉ A → v.value x = 0)

variable {A : Set Word} {v : Reading} {e : Pairs} {n : ℕ}

theorem faithful_of_calibrated {D : Description} (h : Calibrated D v) :
    Faithful D.language v := by
  intro x
  refine ⟨fun hx => (D.accepted hx).trans (h x).1,fun hx => le_antisymm ?_ (v.lo x)⟩
  have ht := (h x).2
  rw [detect_value D.language x,ite_eq_right hx] at ht
  exact ht

theorem faithful_indicator (A : Set Word) : Faithful A (detect A) := by
  intro x
  constructor
  · intro h
    rw [detect_value,ite_eq_left h]
    exact sub_le_self _ (by positivity)
  intro h
  simp [detect_value,h]

def quietMass (v : Reading) (x : Word) (n : ℕ) := (1-v.value x) ^ energy n
def contrast (v : Reading) (e : Pairs) (n : ℕ) : ℂ :=
  ↑(quietMass v (e (n,true)) n - quietMass v (e (n,false)) n)

theorem bounds (v : Reading) (x : Word) (n : ℕ) :
    0 ≤ quietMass v x n ∧ quietMass v x n ≤ 1 :=
  ⟨pow_nonneg (sub_nonneg.mpr (v.hi x)) _,pow_le_one₀
    (sub_nonneg.mpr (v.hi x)) (sub_le_self _ (v.lo x))⟩

theorem contrast_le (v : Reading) (e : Pairs) (n : ℕ) : ‖contrast v e n‖ ≤ 1 := by
  rw [contrast,Complex.norm_real,Real.norm_eq_abs,abs_sub_le_iff]
  constructor <;> linarith only [bounds v (e (n,true)) n,bounds v (e (n,false)) n]

variable (hv : Faithful A v) (he : Preserves e)

include hv he in
theorem miss_le {b : Bool} (h : e (n,b) ∈ A) :
    quietMass v (e (n,b)) n ≤ (1/((n:ℝ)+2))^energy n := by
  unfold quietMass
  apply pow_le_pow_left₀ (sub_nonneg.mpr (v.hi _))
  have hm := (hv _).1 h
  rw [he,Nat.cast_succ,show (n:ℝ)+1+1 = n+2 by ring] at hm
  linarith only [hm]

include hv he in
theorem match_le (h : agree e A n) : ‖contrast v e n‖ ≤ (1/((n:ℝ)+2))^energy n := by
  rw [contrast,Complex.norm_real,Real.norm_eq_abs]
  by_cases hx : e (n,false) ∈ A
  · rw [abs_sub_le_iff]
    constructor
    · exact (sub_le_self _ (bounds _ _ _).1).trans (miss_le hv he (h.mp hx))
    exact (sub_le_self _ (bounds _ _ _).1).trans (miss_le hv he hx)
  rw [quietMass,quietMass,(hv _).2 hx,(hv _).2 (mt h.mpr hx),sub_self,abs_zero]
  positivity

include hv he in
theorem contrast_high (h : oriented e A n) : (1:ℝ)/2 ≤ ‖contrast v e n‖ := by
  have hm : quietMass v (e (n,false)) n ≤ 1/2 := by
    apply (miss_le hv he h.1).trans
    have ht : 1/((n:ℝ)+2) ≤ 1/2 := by gcongr; linarith
    have hp := pow_le_pow_left₀ (by positivity) ht (energy n)
    apply hp.trans
    exact pow_le_of_le_one (by norm_num) (by norm_num) (by unfold energy; positivity)
  have hq : quietMass v (e (n,true)) n = 1 := by simp [quietMass,(hv _).2 h.2]
  rw [contrast,Complex.norm_real,Real.norm_eq_abs,hq]
  exact le_trans (by linarith only [hm]) (le_abs_self _)

include hv he in
theorem decay (h : ∀ᶠ n in atTop, agree e A n) : Fast (contrast v e) := by
  intro b hb
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hb
  filter_upwards [h,eventually_ge_atTop k] with n hn hkn
  apply (match_le hv he hn).trans
  apply pow_le_pow_left₀ (by positivity)
  apply le_trans _ hk.le
  have h : (k:ℝ) ≤ n := by exact_mod_cast hkn
  gcongr
  linarith

include hv he in
theorem peaks (h : ∃ᶠ n in atTop, oriented e A n) : Surges (signal (contrast v e)) :=
  surges (contrast_le _ _) (nonsummable (by norm_num : 0 < (1:ℝ)/2)
    (h.mono fun _ hn => contrast_high hv he hn))

end QGCT.Response
