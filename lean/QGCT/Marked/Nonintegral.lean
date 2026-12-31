module

public import QGCT.Marked.Valued

/-!
# A sharp asymptotic for arbitrary finite mixtures with a nonintegral rate

Weights and rates can be transcendental. The coefficient of the horizon
is uniform. The additive loss may depend on both lists, but not on the
device, horizon, or return time.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


variable {r : ℕ}

def output (x c : Fin r → ℂ) (t : ℕ) := ∑ i, c i * x i ^ t

def dual (x c : Fin r → ℂ) (i j : Fin r) :=
  (c i)⁻¹ * ((vandermonde x)ᵀ)⁻¹ i j

theorem isolate {x c : Fin r → ℂ} (hx : Function.Injective x) (hc : ∀ i, c i ≠ 0)
    (i : Fin r) (t : ℕ) :
    (∑ j : Fin r, dual x c i j * output x c (t+j.val)) = x i ^ t := by
  let B := (vandermonde x)ᵀ
  let y : Fin r → ℂ := fun k => c k * x k ^ t
  have hd : IsUnit B.det := by
    rw [show B = (vandermonde x)ᵀ from rfl,det_transpose]
    exact isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hx)
  have he (j : Fin r) : output x c (t+j.val) = (B *ᵥ y) j := by
    unfold output
    refine sum_congr rfl fun k _ => ?_
    simp only [B,y,transpose_apply,vandermonde_apply,pow_add]
    ring
  unfold dual
  simp_rw [he,mul_assoc,← mul_sum]
  change (c i)⁻¹ * (B⁻¹ *ᵥ (B *ᵥ y)) i = _
  rw [mulVec_mulVec,nonsing_inv_mul _ hd,one_mulVec]
  exact inv_mul_cancel_left₀ (hc i) _

theorem nonintegral {x c : Fin r → ℂ} (hx : Function.Injective x) (hc : ∀ i, c i ≠ 0)
    (ha : ∃ i, ¬ IsIntegral ℤ (x i)) :
    ∃ C : ℕ, ∀ {W : Type*} [Fintype W] [DecidableEq W] {n L : ℕ} {U : Matrix W W ℂ}
      {v : W → ℂ} {m : ℕ → ℝ}, Matches U v m L → 0 < n → U ^ n = 1 →
      (∀ t, t ≤ L → (m t : ℂ) = output x c t) → 2*L ≤ Fintype.card W + 2*C := by
  obtain ⟨a,ha⟩ := ha
  let y := Sum.elim c (fun ij : Fin r × Fin r => dual x c ij.1 ij.2)
  obtain ⟨V,K,hV,hK⟩ := scale ha y
  let w := V.valuation
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => w (x j)) ⟨a,mem_univ a⟩
  let X := w (x i)
  have hm (j) : w (x j) ≤ X := hi j (mem_univ j)
  have hX : 1 < X := hV.trans_le (hm a)
  have hy (j) : w (y j) ≤ X ^ K := (hK j).trans (pow_le_pow_left₀ zero_le (hm a) _)
  refine ⟨r-1+2*K,?_⟩
  intro W _ _ n L U v m hv hn hu he
  let k := Fintype.card W / 2
  have hb : ∀ j, j ≤ L → w (output x c j) ≤ X ^ (K+k) := by
    intro t ht
    rw [← he t ht]
    refine hv.bound hn hu V _ (fun j hj hd => ?_) t ht
    rw [he j hj,pow_add]
    refine w.map_sum_le fun l _ => ?_
    rw [map_mul,map_pow]
    exact mul_le_mul' (hy (.inl l)) ((pow_le_pow_left₀ zero_le (hm l) _).trans
      (pow_le_pow_right₀ hX.le (by unfold k; omega)))
  by_cases hL : r-1 ≤ L
  · let t := L - (r-1)
    have ht : X ^ t ≤ X ^ (K+(K+k)) := by
      change w (x i) ^ t ≤ _
      rw [← map_pow,← isolate hx hc,pow_add X K (K+k)]
      refine w.map_sum_le fun j _ => ?_
      rw [map_mul]
      exact mul_le_mul' (hy (.inr (i,j))) (hb (t+j.val) (by unfold t; omega))
    have hh := (pow_le_pow_iff_right₀ hX).mp ht
    unfold t k at hh
    omega
  omega

end QGCT.Marked
