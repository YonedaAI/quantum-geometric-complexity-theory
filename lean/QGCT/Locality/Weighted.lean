module

public import QGCT.Locality.Layers

/-!
# A single cheap family covers at least forty-five sixty-fourths of any weight
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Locality

variable {n m k : ℕ}

open Cslib.BitString.LinearHash

def setup (n r : ℕ) := 16*n + 28*(r+1)*2^r
def budget (n r : ℕ) := setup n r + cost (spanBits r) r r

theorem compress_cost (r : ℕ) (H : Fin (spanBits r) → BitString n) :
    complexity interpretation (hash H) ≤ setup n r := by
  have hh : spanBits r ⌈/⌉ (r+1) ≤ 4 :=
    (ceilDiv_le_iff_le_mul (by omega : 0 < r+1)).mpr (by unfold spanBits; omega)
  refine (complexity_linearHash_le_blocked H (Nat.succ_pos r)).trans ?_
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel,pow_succ]
  have hn := Nat.mul_le_mul_right n hh
  have hx := Nat.mul_le_mul_right (2^r * 2) hh
  unfold setup spanBits at *
  have hp : 0 < 2^r := by positivity
  nlinarith only [hn,hx,Nat.mul_le_mul_left (r+1) (Nat.succ_le_of_lt hp)]

variable {I : Type*} (w : I → ℝ) (J : Finset I) (R : I → Finset (BitString n))

theorem weighted (r : ℕ) (hw : ∀ i, 0 ≤ w i) (hR : ∀ i ∈ J, (R i).card ≤ 4^r) :
    ∃ (C : Code n) (U : Finset I), U ⊆ J ∧ C.Cheap (budget n r) ∧
      (∀ i ∈ U, C.Full (R i)) ∧ 45*mass w J ≤ 64*mass w U := by
  obtain ⟨H,T,ht,hj,he⟩ := compress_rows w J R r hw hR
  obtain ⟨V,U,hu,hv,hf,hg⟩ := layers w r r hw T (fun i => (R i).image (hash H))
    (fun i hi => card_image_le.trans (hR i (ht hi)))
  refine ⟨V.pull (hash H),U,hu.trans ht,?_,fun i hi => lift (hj i (hu hi)) (hf i hi),?_⟩
  · exact fun f h => (hv.pull (hash H) f h).trans (Nat.add_le_add_right (compress_cost r H) _)
  have h₁ : 4 * (mass w T - mass w U) ≤ mass w T := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^r)
    linarith
  linarith

variable [Fintype I]

theorem mask_bound (p : Model n I) (J : Finset I) (r : ℕ)
    (hR : ∀ i ∈ J, (p.row i).points.card ≤ 4^r)
    {S : Pool n} (hs : inputs n ⊆ S) (f : BooleanFunction n) :
    45 * p.total J S f ≤ 64 * (2*(budget n r:ℝ)+4) := by
  obtain ⟨C,U,_,hc,hf,he⟩ := weighted (fun i => (p.row i).charge S f)
    J (fun i => (p.row i).points) r (fun i => (p.row i).nonneg S f) hR
  exact he.trans (mul_le_mul_of_nonneg_left (p.masked U hs f C hc
    (fun i hi => hf i hi f)) (by norm_num))

end QGCT.Locality
