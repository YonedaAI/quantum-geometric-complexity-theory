module

public import QGCT.Cuts.Scale

/-!
# Affine sampling pays for every exceptional cut in a low rank row
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

open Locality

variable {n k : ℕ} {R A H U B M D : Finset (BitString n)} {x : BitString n}

variable {C : ℝ}

theorem thin_trace (hC : Gain C) (hu : U ⊆ R) (hh : ¬ Rich U x (axes U x))
    (g : BooleanFunction n) (hg : g ∈ inputs n) :
    (U.card:ℝ)^3 ≤ C * 2^R.card * (draw (affine n)).prob (fun a => Match R a.val g) := by
  let p := (draw (affine n)).prob (fun a => Match R a.val g)
  have hp : 0 ≤ p := Law.pr_nonneg _ _
  have hc := hC.pos
  by_cases ht : 10 ≤ U.card
  · unfold Rich at hh
    obtain ⟨M,hm,_,hm',hk⟩ := by
      push Not at hh
      exact hh ht
    let r := R.card - M.card + (cutting (axes U x) M).card + 1
    have hr : 10*r + U.card ≤ 10*R.card := by
      have hb := card_le_card (hm.trans hu)
      unfold r
      omega
    have he : 1 ≤ (2:ℝ)^r * p := trace_affine hu hm x g hg
    calc
      _ ≤ C * (1001/1000:ℝ)^U.card := hC.2 _
      _ ≤ C * (1001/1000:ℝ)^U.card * ((2:ℝ)^r * p) :=
        le_mul_of_one_le_right (by positivity) he
      _ = C * ((1001/1000:ℝ)^U.card * 2^r) * p := by ring
      _ ≤ C * 2^R.card * p := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (rank_gain hr) hc.le) hp
  have he : 1 ≤ (2:ℝ)^R.card * p := trace_naive (affine n) R g (inputs_affine hg)
  rw [mul_assoc]
  refine le_trans ?_ (le_mul_of_one_le_right hc.le he)
  have h : (U.card:ℝ) ≤ 10 := by exact_mod_cast (by omega : U.card ≤ 10)
  exact (pow_le_pow_left₀ (by positivity) h 3).trans (by norm_num; exact hC.1)

end QGCT.Cuts
