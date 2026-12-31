module

public import QGCT.Masking.QueryFusionFrames

/-!
# Support-sensitive finite comparison on a compressed frame

The selected slice test is expressed directly through a pair of
compressed phase lists. This makes the comparison applicable on a
quotient without simulating an ambient workspace there.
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

open Sparsify (ListFrame)
open Cycles (row)
open Fingerprint (character)
open Noise (diff)
open QGCT.Langlands.Arithmetic

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {I : Type} [Fintype I] {s t q l : ℕ} {f g : BooleanFunction n} {ε : ℝ}

open Sparsify (Protected tolerance)
open Noise (emptyTable)

theorem Frames.protected (h : Frames f g (l+1) t q ε)
    (ht : r*k ≤ t) (hw : r ≤ 2^n) (hs : 0 < s) (hr : s ≤ r*(2^n)^l) (hq : s ≤ 2^q)
    (hp : (16384 * 2^n * ε)^2 * ((2:ℝ)^n)^l < s*(r:ℝ)) :
    Protected f g l k := by
  intro a m hm z
  by_contra! hh
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card (BitString n) by simpa using hw)
  obtain ⟨P,y,hP,hf,hg⟩ := Sparsify.one_slice f a (Sparsify.tol_pos n) hh
  obtain ⟨Q,hQ,hu,hv⟩ := Sparsify.many_slices x P hf hg
  obtain ⟨E,_,he,hc⟩ := Sparsify.pooled_frame Q x (t := t)
    (by rwa [hQ,hP]) hu hv (Sparsify.tol_bound n)
  let R := (r:ℝ)*((2:ℝ)^n)^l
  have hR : 0 < R := by unfold R; exact_mod_cast hs.trans_le hr
  obtain ⟨U,V,hc'⟩ := E.compress E _ (lt_of_lt_of_le (by positivity) hc)
    he hs (by exact_mod_cast hr)
  have hh' := (mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg (s/R))).trans
    (hc'.trans (mul_le_mul_of_nonneg_left (h.raw hq U V) (by norm_num)))
  have hx : Real.sqrt (s/R)*R ≤ 16384 * 2^n * ε *((2:ℝ)^n)^l := by
    change Real.sqrt (s/R)*(R/8) ≤ 256*(8*ε*(2^n)^(l+1)) at hh'
    rw [pow_succ] at hh'
    linarith only [hh']
  have hm' := pow_le_pow_left₀ (by positivity) hx 2
  rw [mul_pow,Real.sq_sqrt (by positivity),sq R,← mul_assoc,div_mul_cancel₀ _ hR.ne',
    mul_pow,sq (((2:ℝ)^n)^l)] at hm'
  unfold R at hm'
  rw [← mul_assoc,← mul_assoc] at hm'
  exact hp.not_ge ((mul_le_mul_iff_of_pos_right (by positivity)).mp hm')

structure Data (f g : BooleanFunction n) (c t q : ℕ) (ε : ℝ) : Prop where
  close : ∀ d ≤ t, Near f g c d (2*ε)
  frames : ∀ j, q = j+4 → Frames f g c t j ε

theorem observed (h : Sparsify.Agrees f g c t q ε) : Data f g c t q ε :=
  ⟨fun d hd => near_iff.mpr (h.adaptive.fixed.close d hd),
    fun _ hj => from_sparse (hj ▸ h)⟩

theorem Data.diff (h : Data f g c t q ε) (x : BitString n) :
    Data (Noise.diff f x) (Noise.diff g x) c (t/2) q ε :=
  ⟨fun d hd => (h.close (d+d) (by omega)).diff x,
    fun j hj => Frames.diff (h.frames j hj) x (Nat.mul_div_le ..)⟩

theorem Data.descend (h : Data f g c t q ε) {P : Chart n m} (hf : P.Fixed f) (hg : P.Fixed g) :
    Data (f ∘ P.lift) (g ∘ P.lift) c t q ε :=
  ⟨fun d hd => (h.close d hd).descend hf hg,
    fun j hj => Frames.descend (h.frames j hj) hf hg⟩

theorem Data.refl (f : BooleanFunction n) (c t q : ℕ) (he : 0 ≤ ε) :
    Data f f c t q ε :=
  ⟨fun _ _ _ => by rw [sub_self,abs_zero]; positivity,
    fun _ _ => by intro _ _ _ _ _ _ _ _; rw [sub_self]; positivity⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
