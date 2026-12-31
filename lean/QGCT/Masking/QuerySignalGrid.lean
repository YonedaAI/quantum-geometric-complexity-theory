module

public import QGCT.Masking.QuerySignalKernel

/-!
# A repaired derivative is a translate once the coarse quotient grid separates
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

variable {β γ δ : ℝ}

variable {P : Chart n m} {q : ℕ}

open Noise (weight failures shift_assoc)

def Approx (f g : BooleanFunction n) (d : ℕ) (ε : ℝ) :=
  ∀ k≤d, Near f g 1 k ε

theorem Approx.diff (h : Approx f g (2*d) ε) (x : BitString n) :
    Approx (Noise.diff f x) (Noise.diff g x) d ε :=
  fun i hi => (h (i+i) (by omega)).diff x

theorem Near_grid (h : Near f g 1 d ε) (he : ε*2^n < 2)
    (xs : Fin d → BitString n) : moment f xs = moment g xs := by
  have hh := (near_iff.mp h) xs
  rw [pow_one,pow_one,pow_one] at hh
  apply signed_grid
  have ht := hh.trans_lt he
  rw [← Rigidity.zmoment_cast,← Rigidity.zmoment_cast] at ht ⊢
  have h₁ : |Rigidity.zmoment f xs - Rigidity.zmoment g xs| < 2 := by exact_mod_cast ht
  exact_mod_cast (show |Rigidity.zmoment f xs - Rigidity.zmoment g xs| ≤ 1 by omega)

theorem Approx.translated (h : Approx f g d ε) (hf : P.Fixed f) (hg : P.Fixed g)
    (hm : m<d+Nat.clog 2 (d+1)) (he : ε*2^m < 2) : IsTranslate f g := by
  have hh : Agreement (f ∘ P.lift) (g ∘ P.lift) d :=
    fun k hk => Near_grid ((h k hk).descend hf hg) he
  obtain ⟨z,hz⟩ := (agreement_iff_translate hm).mp hh
  refine ⟨P.lift z,?_⟩
  calc
    f = (f ∘ P.lift) ∘ P.drop := hf.rep.symm
    _ = ((g ∘ P.lift) ∘ shift z) ∘ P.drop := by rw [hz]
    _ = _ := by
      funext x
      apply hg
      rw [P.section_id,P.down,P.section_id]

theorem Approx.edit (h : Approx f g d ε) {u : BooleanFunction n}
    (hu : Noise.edits f u ≤ q) :
    Approx u g d (ε+2*d*q/2^n) := by
  intro k hk
  apply near_iff.mpr
  intro xs
  have ht := (near_iff.mp (h k hk)) xs
  rw [pow_one,pow_one,pow_one] at ht ⊢
  rw [add_mul,div_mul_cancel₀ _ (by positivity),add_comm]
  apply (abs_sub_le _ (moment f xs) _).trans
  apply add_le_add _ ht
  rw [abs_sub_comm]
  exact (Mixed.raw_edits f u xs).trans (by gcongr)

theorem repaired_translate (h : Near f g (c+1) 2 ε) (hg : P.Fixed g)
    (he : ε*2^n ≤ (q:ℝ)) (hw : Approx f g (2*d) δ)
    (hd : m<d+Nat.clog 2 (d+1)) (hx : (δ+2*d*q/2^n)*2^m < 2) (x : BitString n) :
    ∃ u, IsTranslate u (diff g x) ∧ Noise.edits (diff f x) u ≤ q := by
  obtain ⟨u,hu,hh⟩ := repair_axis h hg he x
  exact ⟨u,((hw.diff x).edit hh).translated hu (hg.diff x) hd hx,hh⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
