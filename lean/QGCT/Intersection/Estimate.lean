module

public import QGCT.Intersection.Grid
public import QGCT.Intersection.Scalar

/-!
# Unavoidable error on sparse transversals of large grids
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

open Contextual

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {P Q D M S : End 𝕜 H} {δ η : ℝ}

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty J] [DecidableEq I]

variable [Nonempty I] [FiniteDimensional 𝕜 H]

theorem estimate (L : ProjectiveLift (I × J) 𝕜 H δ)
    (h0 : L.obs ∅ = 0) {c r : ℝ} (hc : 0 < c)
    (hf : ∀ x, tr (sample L x) = c) (hd : ∀ i a, tr (cell L i a) = c)
    (hr : 1 ≤ r) (hi : r^2 ≤ Fintype.card I)
    (hj : r*Fintype.card I ≤ Fintype.card J) :
    r*(sharp-δ) ≤ 6 := by
  have hr' : 0 < r := by linarith
  have hδ := L.nonneg
  by_cases hs : δ ≤ sharp
  · have hd' : δ ≤ 3/4 := by nlinarith [sharp_eq]
    let f := sample L
    have hp (x) : (f x).IsSymmetricProjection := L.project _
    have hsym (x) := (hp x).isSymmetric
    obtain ⟨i,a,hv⟩ := small_pin hp hf
    let D := cell L i a
    let S := bary f
    let M := pinned f i a
    have hD : D.IsSymmetricProjection := L.project _
    have hm : M.IsSymmetric := pinned_symm f hsym i a
    have hS : S.IsSymmetric := bary_symm hsym
    have hv' : r^2 * tr ((M-S)*(M-S)) ≤ c :=
      (mul_le_mul_of_nonneg_right hi (tr_energy (hm.sub hS))).trans hv
    have he : (r+3*r^2)*tr ((M-S)*(M-S)) ≤ 4*c := by
      linarith only [hv',mul_le_mul_of_nonneg_right
        (show r ≤ r^2 by nlinarith) (tr_energy (hm.sub hS))]
    have hj' : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
    have h₁ : r * (1 / (Fintype.card J:ℝ)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ hj']
      nlinarith [show (1:ℝ) ≤ Fintype.card I by exact_mod_cast Fintype.card_pos (α:=I)]
    have h₂ : r * ((Fintype.card I:ℝ) / Fintype.card J) ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ hj']
      simpa using hj
    have h₃ := mul_le_mul_of_nonneg_right h₂ hc.le
    apply finite_bound (a:=tr (S*D)) (b:=cross D S S) hr hc hδ hs
    · have hu := overlap L h0 i a
      rw [hd] at hu
      change tr (S*D) ≤ _ at hu
      linarith only [mul_le_mul_of_nonneg_left hu hr'.le, mul_le_mul_of_nonneg_right h₁ hc.le]
    · have hu := incident L h0 i a
      rw [hd] at hu
      change cross D S S ≤ δ*tr (S*D) + _ at hu
      linarith only [mul_le_mul_of_nonneg_left hu hr'.le,h₃]
    · have hu := conditional L i a
      rw [hd] at hu
      change _ ≤ (4-3*δ-2*δ^2)*tr (M*D) + cross D M M + _ at hu
      have hq := replace_bound hr'.le hD hm hS hδ hd'
      rw [show tr D = c from hd i a] at hq
      linarith only [h₃,hq,he,mul_le_mul_of_nonneg_left hu hr'.le]
  · nlinarith
end QGCT.Intersection
