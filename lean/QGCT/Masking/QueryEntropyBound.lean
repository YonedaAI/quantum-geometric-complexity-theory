module

public import QGCT.Masking.QueryEntropySlice

/-!
# Sparse circuit synthesis at the entropy scale

For a support of size at most 2^k the leading term is a constant
times (n+1-k)·2^k/(k+2). A polynomial additive term covers all
the projections and checks. The constant is absolute.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits Cslib.Circuits.Boolean QGCT.Moments
open scoped Classical

namespace Coherent.Entropy

open Interpolation (Dense)

variable {k m n A : ℕ}

def cost (n k A : ℕ) := 64*(n+1-k)*A*2^k + (k+2)^2*(64*(n+1)^2)

theorem initial (S : Finset (BitString n)) (hk : k ≤ 2) (hs : #S ≤ 2^k) (A : ℕ) :
    (k+2)*size (table S) ≤ cost n k A := by
  have hh := Synthesis.exists_mem S (fun y x => decide (x = y))
    (fun _ => 2*n+1) (fun y _ => synthesis_minterm id y)
  have ht : size (table S) ≤ #S * (2*n+2) + 1 := by
    unfold table
    simpa [size] using hh.complexity_le
  have hi : #S ≤ 4 := hs.trans (Nat.pow_le_pow_right (by decide) hk)
  apply (Nat.mul_le_mul (by omega : k+2 ≤ 4) (ht.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _))).trans
  apply le_add_left
  exact (show 4 * (4 * (2*n+2)+1) ≤ 64*(n+1)^2 by nlinarith).trans
    (Nat.le_mul_of_pos_left _ (by positivity))

theorem step {x y : ℕ} (hk : 2 ≤ k)
    (hr : (k+2) * x ≤ cost (k+2+m) k A)
    (hy : (k+2) * y ≤ (k+2) * x + (m+1)*A*2^(k+2) + (k+2)*(32*(k+2+m+1)^2)) :
    (k+1+2) * y ≤ cost (k+2+m) (k+1) A := by
  unfold cost at hr ⊢
  rw [show k+2+m+1-k = m+3 by omega] at hr
  rw [show k+2+m+1-(k+1) = m+2 by omega,pow_succ 2 k]
  rw [pow_add 2 k] at hy
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k+2)
  have hd := Nat.mul_le_mul_right (A*2^k) (show 76 ≤ 60*k + (60*k+52)*m by omega)
  linarith only [hd,Nat.mul_le_mul_left (k+3) hr,Nat.mul_le_mul_left (k+3) hy,
    Nat.zero_le ((k+2)*(k+3)*(k+2+m+1)^2)]

theorem entropy (hA : Dense A) (hk : k ≤ n) (S : Finset (BitString n)) (hs : #S ≤ 2^k) :
    (k+2)*size (table S) ≤ cost n k A := by
  induction k generalizing S with
  | zero => exact initial S (by omega) hs A
  | succ k ih =>
    by_cases hl : k+1 ≤ 2
    · exact initial S hl hs A
    rcases eq_or_lt_of_le hk with rfl|hu
    · unfold cost
      rw [show k+1+1-(k+1) = 1 by omega]
      apply le_add_right
      exact (Nat.mul_le_mul_right _ (show k+1+2 ≤ 64*(k+1) by omega)).trans
        (by simpa only [mul_assoc,mul_one] using Nat.mul_le_mul_left 64 (hA _ (table S)))
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k+2 ≤ n)
    obtain ⟨R,hr,hy⟩ := reduce S hA (by rw [pow_succ' 2 (k+1)]; exact Nat.mul_le_mul_left _ hs)
    apply step (by omega) _ hy
    exact ih (by omega) R (by rw [pow_succ] at hs; omega)

theorem uniform : ∃ A : ℕ, ∀ n k, k ≤ n → ∀ S : Finset (BitString n), #S ≤ 2^k →
    (k+2)*size (table S) ≤ cost n k A := by
  obtain ⟨A,hA⟩ := Interpolation.dense
  exact ⟨A,fun _ _ => entropy hA⟩

end Coherent.Entropy

end QGCT.Masking
