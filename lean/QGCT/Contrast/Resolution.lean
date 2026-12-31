module

public import QGCT.Contrast.Characters

/-!
# An explicit inverse on all surviving frequencies
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Real
variable {n : ℕ} [NeZero n]

def recover (n : ℕ) : Board n :=
  Matrix.of fun i l => ∑ k : Fin n, cos (freq k.val (θ i l)) / level n k.val

def defect (n : ℕ) : Board n := if n%2 = 0 then checker n else 0

theorem mode_inverse (k j l : Fin n) :
    (∑ i, magnitude n i j * (cos (freq k.val (θ i l)) / level n k.val)) +
      (if 2*k.val = n then checker n j l else 0) = cos (freq k.val (phase j l)) := by
  simp only [←mul_div_assoc,←sum_div,cosine_response]
  split
  · next h => rw [(level_missing k).mpr h,middle_cos h,zero_mul,zero_div,zero_add]
  next h => rw [add_zero,mul_div_cancel_left₀ _ (mt (level_missing k).mp h)]

theorem defect_sum (j l : Fin n) : (∑ k : Fin n, if 2*k.val = n then checker n j l else 0) =
    defect n j l := by
  unfold defect
  split
  · next h =>
      have hn := NeZero.pos n
      let m : Fin n := ⟨n/2,by omega⟩
      have he (k : Fin n) : 2*k.val = n ↔ m = k := by rw [Fin.ext_iff];dsimp [m];omega
      simp [he]
  next h =>
    have he (k : Fin n) : 2*k.val ≠ n := by omega
    simp [he]

theorem resolution (n : ℕ) [NeZero n] :
    (magnitude n).transpose * recover n + defect n = (n:ℝ) • (1 : Board n) := by
  ext j l
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,recover,Matrix.of_apply,
    mul_sum,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero]
  rw [sum_comm,←defect_sum,←sum_add_distrib]
  simp only [mode_inverse,resolve]

theorem annihilate (n : ℕ) [NeZero n] :
    (magnitude n).transpose * defect n = 0 := by
  unfold defect
  split
  · next h =>
      have hn := NeZero.pos n
      let k : Fin n := ⟨n/2,by omega⟩
      have hk : 2*k.val = n := by dsimp [k];omega
      ext j l
      simp only [Matrix.mul_apply,Matrix.transpose_apply,←middle_sin hk,sine_response,
        (level_missing k).mpr hk,zero_mul,Matrix.zero_apply]
  rw [mul_zero]
end QGCT.Contrast
