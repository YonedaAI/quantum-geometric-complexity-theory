module

public import QGCT.Masking.QuerySignalHierarchy

/-!
# When every available precision is below inverse ambient size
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

theorem EditTolerance.weaken (h : EditTolerance b M) (he : b≤a) :
    EditTolerance a M := fun v hv => h v (he.trans_lt hv)

theorem EditTolerance.pair (h : EditTolerance a M) (k : EditTolerance b N) :
    EditTolerance (max a b) (Mixed.pair M N) :=
  (h.weaken (le_max_left ..)).union (k.weaken (le_max_right ..))

theorem EditTolerance.packing (h : EditTolerance b M) (hα : 0<α) (hl : α≤1)
    (hb : 0<b) (he : b<2) :
    ∃ D, Mass α M D ∧ ∃ c : ℕ, ∀ᶠ n in atTop, 2^n ≤ (D n + 2)^c := by
  let W : Schedule := fun _ _ => ∅
  have hp : HiddenRange α 0 b := HiddenRange.general hα hl (by simpa)
  obtain ⟨D,⟨B,hB,hd⟩,c,hc⟩ := hp.missing h (by norm_num : (0:ℝ)<1) hb W
  refine ⟨D,⟨B,hB,?_⟩,c,?_⟩
  · filter_upwards [hd] with n hn
    obtain ⟨S,g,hg,hs,⟨P,hP⟩,hu,hh⟩ := hn
    exact ⟨S,g,hg,hs,Tree.fixed hP,hu,fun f hf v hv => (hh f hf v hv).2⟩
  simpa [penalty,Present,W] using hc

theorem EditTolerance.failure (h : EditTolerance b M) (hα : 0<α) (hl : α≤1)
    (hb : 0<b) (he : b<2) (hA : Base A) (hf : BelowFull A) (r : ℕ) :
    DepthClassification α A r M False ∧ Everywhere α r M := by
  obtain ⟨D,hd,c,hc⟩ := h.packing hα hl hb he
  have hx (hh : Fits A D) : False :=
    hf ((hA.apply hh (show PolynomiallyBounded (fun n => (n+2)^c) by fun_prop)).weaken hc)
  have hv (hh : PackingAt α r A M) := hx (hh.packing D hd)
  refine ⟨⟨⟨fun hr => hv (depth_of_retains hA (.inl hr)),False.elim⟩,
    ⟨fun hr => hv (depth_of_retains hA (.inr hr)),False.elim⟩,
    ⟨fun hr => hv (hr.at_depth hA),False.elim⟩,⟨hv,False.elim⟩,
    ⟨fun _ => id,fun _ => hd.obstruction hA hx r⟩⟩,?_⟩
  obtain ⟨B,hB,hb'⟩ := hd.gaps r
  obtain ⟨p,hp,ht⟩ := radius_exponent c
  refine ⟨B,hB,p,hp,?_⟩
  filter_upwards [hb',hc,ht] with n hn hu hh
  have hw := hh _ hu
  exact (hn (fraction p n) (by omega)).mono (by omega)

theorem window_tolerance (ha : 0<a) (hd : PolynomiallyBounded D) (c : ℕ) (P : Prop) :
    EditTolerance a (Mixed.Reads (window D c P) a) := by
  apply EditTolerance.entries ha
  refine ⟨fun n => D n+c,by fun_prop,Eventually.of_forall ?_⟩
  rintro n d _ ⟨hu,_,rfl⟩ _
  exact ⟨hu.trans (Nat.le_add_right ..),Nat.le_add_left ..⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
