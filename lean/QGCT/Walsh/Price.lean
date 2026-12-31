module

public import QGCT.Walsh.Distance

/-!
# A common inequality for dimension, factorization norm and quadratic distortion
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Walsh

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry (panel panel_truth panel_length panel_decode series_vars panel_read)
open QGCT.Swap (resources)
open Matrix
variable {d n p q t r : ℕ} {f : Word → Bool}

open Factorization
variable {A : Board d} {B θ : ℝ}

theorem nonnegative (h : Budget A B) : 0 ≤ B := by
  obtain ⟨_,_,u,_,_,hu,_⟩ := h
  exact (sq_nonneg _).trans (hu 0)

theorem price_dual (h : Budget A B) (c : Bool) (S : Finset (BitString d)) :
    pairing A c S ≤ (2:ℝ)^d * B * Real.sqrt S.card := by
  have hb := nonnegative h
  obtain ⟨_,_,u,v,ha,hx,hy⟩ := h
  have hx' : (∑ i, ‖u i‖^2) ≤ (2:ℝ)^d * B := by
    simpa [BitString,Fintype.card_fun] using (sum_le_sum (s:=univ) (fun i _ => hx i))
  have hy' : (∑ j ∈ S, ‖v j‖^2) ≤ S.card * B := by
    simpa using (sum_le_sum (s:=S) (fun j _ => hy j))
  apply le_of_sq_le_sq _ (by positivity)
  have hh := certificate ha c S
  apply hh.trans
  refine (mul_le_mul hx' (mul_le_mul_of_nonneg_left hy' (by positivity))
      (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  ring

def credit (r : ℕ) (B θ s : ℝ) := θ^2*r + 2*(1-θ)*B*Real.sqrt s

theorem combination (h : Budget A B) (hθ : θ ≤ 1) (c : Bool) (S : Finset (BitString d)) :
    (2:ℝ)^d * S.card ≤
      (2:ℝ)^d * credit A.rank B θ S.card + loss A (exactMatrix c) S := by
  have ht : 0 ≤ mass A S := by unfold mass; positivity
  have hs : (θ * pairing A c S)^2 ≤ θ^2 * ((2:ℝ)^d * A.rank) * mass A S := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (dual A c S) (sq_nonneg θ)).trans_eq (by ring)
  have ha := estimate (by positivity) ht hs
  have hh := mul_le_mul_of_nonneg_left (price_dual h c S) (sub_nonneg.mpr hθ)
  rw [expand,credit]
  linarith only [ha,hh]

theorem credit_mono {r : ℕ} {s w : ℝ} (hb : 0 ≤ B) (hθ : θ ≤ 1) (h : s ≤ w) :
    credit r B θ s ≤ credit r B θ w := by
  unfold credit
  exact add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h)
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hθ)) hb)) _

theorem uniform (h : Budget A B) (hθ : θ ≤ 1) (c : Bool) (S : Finset (BitString d)) :
    (2:ℝ)^d * S.card ≤
      (2:ℝ)^d * credit A.rank B θ (2^d) + loss A (exactMatrix c) S := by
  have hc : (S.card:ℝ) ≤ 2^d := by
    exact_mod_cast (show S.card ≤ 2^d by
      simpa [BitString,Fintype.card_fun] using S.card_le_univ)
  apply (combination h hθ c S).trans
  exact add_le_add_left (mul_le_mul_of_nonneg_left (credit_mono (nonnegative h) hθ hc)
    (by positivity)) _
end QGCT.Walsh
