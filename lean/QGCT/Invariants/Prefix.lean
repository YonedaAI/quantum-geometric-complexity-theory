module

public import QGCT.Invariants.Cyclic

/-!
# Equality of initial observations forces equality of invariants

This applies to all cyclic clocks of dimension equal to the period.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Matrix Finset MvPolynomial

namespace QGCT.Invariants

open QGCT.Marked

variable {W : Type*} [DecidableEq W] {n d : ℕ} [NeZero n] (e : W ≃ Fin n)

omit [DecidableEq W] in
theorem climbs (i j : W) (h : shift e i j ≠ 0) : (e i).val ≤ (e j).val + 1 := by
  by_cases hn : i = next e j
  · rw [hn,next,Equiv.apply_symm_apply]
    exact Nat.mod_le _ _
  simp [shift,hn] at h

theorem stays (m : ℕ → ℂ) (i j : W) (h : reset e m i j ≠ 0) :
    (e i).val ≤ (e j).val + 1 := by
  by_cases hz : i = e.symm 0
  · simp [hz]
  by_cases he : i = j
  · simp [he]
  simp [reset,hz,he] at h

theorem descends {m t : ℕ → ℂ} (he : ∀ k, k < d → m k = t k) (i j : W)
    (h : reset e m i j ≠ reset e t i j) : (e i).val + d ≤ (e j).val := by
  by_cases hz : i = e.symm 0
  · rw [hz,Equiv.apply_symm_apply,Fin.val_zero,zero_add]
    by_contra! hl
    simp only [reset,of_apply,he _ hl,ne_eq,not_true_eq_false] at h
  simp [reset,hz] at h

variable [Fintype W] {f : Form W} {U V : Operator W} {v w : W → ℂ}

include e in
theorem Invariant.initial (hf : Invariant f) (hd : f.totalDegree ≤ d)
    (hv : Cyclic U v n) (hw : Cyclic V w n)
    (he : ∀ k, k < d → listValues U v k = listValues V w k) :
    measure U (reflection v) f = measure V (reflection w) f := by
  let E := e
  obtain ⟨G,hG,hv'⟩ := model E hv
  obtain ⟨H,hH,hw'⟩ := model E hw
  rw [← hf G,← hf H V,hG,hH,hv',hw']
  apply hf.hidden hd (fun i => (E i).val) (climbs E) _ (descends E he)
  intro i j h
  exact h.elim (stays E _ i j) (stays E _ i j)

end QGCT.Invariants
