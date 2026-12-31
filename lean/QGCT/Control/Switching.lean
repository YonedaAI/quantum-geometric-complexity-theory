module

public import QGCT.Control.Criterion

/-!
# Single-qubit control with fixed sixth-order generators
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion

namespace QGCT.Control

def reach (A B : Spin) := (Submonoid.closure ({A,B} : Set Spin)).topologicalClosure

theorem available (A B : Spin) : A ∈ reach A B ∧ B ∈ reach A B := by
  have h : ({A,B} : Set Spin) ⊆ (reach A B : Set Spin) :=
    Set.Subset.trans Submonoid.subset_closure (Submonoid.le_topologicalClosure _)
  exact ⟨h (by simp),h (by simp)⟩

theorem tick_trace : tick.trace ≠ 0 := by
  rw [trace_fin_two]
  change 1 + phase ≠ 0
  intro he
  have h : phase = -1 := by linear_combination he
  have hu := unit_factor
  rw [h] at hu
  norm_num at hu

theorem inverse_tick : tickᴴ = tick ^ 5 := by
  calc
    _ = tickᴴ * (tick * tick ^ 5) := by rw [← pow_succ',tick_return,mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,tick_unitary,one_mul]

variable {t : ℝ}

theorem distinct (h : |t| < 1) : tick * reflect t ≠ reflect t * tick := by
  intro hh
  have he := congrArg (fun A : Spin => A 0 1) hh
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at he
  simp [tick,reflect] at he
  have hs : 0 < Real.sqrt (1-t^2) := Real.sqrt_pos.mpr (by nlinarith [sq_abs t,abs_nonneg t])
  have hu : phase = 1 := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne')
    (he.symm.trans (mul_one _).symm)
  have ha := cube
  norm_num [hu] at ha

theorem sixth_special (h : |t| < 1) (k : ℕ) : Special ((tick ^ k * reflect t) ^ 6) := by
  have hd : (reflect t).det ^ 2 = 1 := by rw [← det_pow,reflect_two h.le,det_one]
  refine ⟨repeat_unitary (combine (repeat_unitary tick_unitary k) (reflect_unitary h.le)) _,?_⟩
  rw [det_pow,det_mul,mul_pow,← det_pow,← pow_mul,mul_comm k,pow_mul,tick_return,
    one_pow,det_one,one_mul,show 6 = 2*3 from rfl,pow_mul,hd,one_pow]

theorem noncommute (h : |t| < 1) (k : ℕ) :
    tick * (tick ^ k * reflect t) ≠ (tick ^ k * reflect t) * tick := by
  intro he
  rw [← Matrix.mul_assoc,← pow_succ',pow_succ,Matrix.mul_assoc,Matrix.mul_assoc] at he
  have hh := congrArg (fun X : Spin => (tick ^ k)ᴴ * X) he
  simp only [← Matrix.mul_assoc,repeat_unitary tick_unitary,one_mul] at hh
  exact distinct h hh

theorem controls (h : |t| < 1) (hn : t ≠ 0) : Universal (reach tick (reflect t)) := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, ¬ Returns (tick ^ k * reflect t) := by
    by_contra! hp
    exact hn ((words_iff h).mp ⟨by simpa using hp 1,hp 3⟩)
  obtain ⟨hu,hb⟩ := available tick (reflect t)
  let S := reach tick (reflect t)
  exact universal (Submonoid.isClosed_topologicalClosure _)
    (S.mul_mem (S.pow_mem hu k) hb) hk (by decide : 0 < 6) (sixth_special h k)
    hu (inverse_tick.symm ▸ S.pow_mem hu 5) tick_unitary tick_trace (noncommute h k)

end QGCT.Control
