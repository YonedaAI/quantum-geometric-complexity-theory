module

public import QGCT.Gap.RowsSharp

/-!
# Balancing block size and block count for finite batches
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Rows

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics Hamilton Tour
open QGCT.Gap.Slices.Cut.Cover

variable {m k : ℕ} {C : Fin m → Fin k} {H S A : Finset (Fin m)}
  {u v i j a : Fin m} {g : Fin k} {t : Fin m → Fin m} {σ : Equiv.Perm (Fin m)}

variable {M : Mask m} {B : Finset (Fin m)} {z : Fin k → Fin m} {x : BitString (m*m)}
variable {q d b : ℕ} {r L : ℝ} {J : Finset (Fin k)}
variable {N : ℕ}

def leading (N : ℕ) : ℝ := (11*N+(↑(N%2:ℕ):ℝ))/8

theorem leading_eq (N : ℕ) :
    4*leading N = 11*(↑(N/2:ℕ):ℝ)+6*(↑(N%2:ℕ):ℝ) := by
  have he : (N:ℝ) = 2*(↑(N/2:ℕ):ℝ)+(↑(N%2:ℕ):ℝ) := by
    exact_mod_cast (show N = 2*(N/2)+N%2 by omega)
  unfold leading
  linarith only [he]

theorem leading_nonneg (N : ℕ) : 0 ≤ leading N := by unfold leading; positivity

theorem ideal_lower (hk : 2 ≤ k) (hm : k*block q ≤ m) (N : ℕ) :
    (4*leading N)*((k:ℝ)*(k-1)*q^2) ≤ ideal N m k q := by
  have hp : (1:ℝ) ≤ residue m k q := by exact_mod_cast residue_pos hk hm
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hh : 0 ≤ (k:ℝ)*(k-1)*q :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hk')) (Nat.cast_nonneg _)
  have h₁ : (6:ℝ)*(k*(k-1:ℝ)*q^2) ≤ total 1 m k q := by
    rw [total_one]
    linarith only [hh,hp]
  have h₂ : (11:ℝ)*(k*(k-1:ℝ)*q^2) ≤ total 2 m k q := by
    rw [total_two]
    linarith only [hh,hp]
  rw [leading_eq,ideal]
  have h₃ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (N%2))
  have h₄ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (N/2))
  linarith only [h₃,h₄]

theorem balance (hk : 4 ≤ k) (hm : k^2 ≤ m) :
    ∃ q, k*block q ≤ m ∧ m ≤ k*(block q + 2) := by
  have hb : 4*k ≤ m := (by
    rw [sq]
    exact Nat.mul_le_mul_right _ hk : 4*k ≤ k^2).trans hm
  let q := (m-4*k)/(2*k)
  have h₁ : 2*k*q ≤ m-4*k := Nat.mul_div_le _ _
  have h₂ : m-4*k < 2*k*(q+1) := Nat.lt_mul_div_succ _ (by omega)
  refine ⟨q,?_,?_⟩
  · rw [block,show k*(2*q+4) = 2*k*q+4*k by ring]
    omega
  rw [block,show k*(2*q+4+2) = 2*k*(q+1)+4*k by ring]
  omega

theorem balance_error {m k q : ℝ} (hk : 0 < k) (hq : 0 ≤ q) (hm : k^2 ≤ m)
    (hl : k*(2*q+4) ≤ m) (hu : m ≤ k*(2*q+4+2)) :
    (1-13/k)*m^2 ≤ 4*(k*(k-1)*q^2) := by
  have h₁ : 0 ≤ m := (sq_nonneg k).trans hm
  have h₂ : 2*k*q ≤ m := by linarith only [hl,hk]
  have h₃ : (2*k*q)^2 ≤ m^2 := pow_le_pow_left₀ (by positivity) h₂ _
  have h₄ : m^2 - (2*k*q)^2 ≤ 12*k*m := by
    rw [sq_sub_sq,mul_comm]
    apply le_trans (mul_le_mul (show m-2*k*q ≤ 6*k by linarith only [hu])
      (show m+2*k*q ≤ 2*m by linarith only [h₂]) (by positivity) (by positivity))
    exact le_of_eq (by ring)
  apply le_of_mul_le_mul_left _ hk
  rw [← mul_assoc,mul_sub,mul_div_cancel₀ _ hk.ne']
  linarith only [h₃,mul_le_mul_of_nonneg_left h₄ hk.le,mul_le_mul_of_nonneg_right hm h₁]

end QGCT.Gap.Slices.Cut.Rows
