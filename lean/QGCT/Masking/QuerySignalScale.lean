module

public import QGCT.Masking.QuerySignalCost

/-!
# Cost transfer under arbitrary auxiliary tests with an exponential edit allowance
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

def Stronger (M N : Magnitude.Tests) :=
  ∀ᶠ n in atTop, ∀ f g, M n f g → N n f g

theorem Stronger.pair (h : Stronger M N) (C : Magnitude.Tests) :
    Stronger (Mixed.pair C M) (Mixed.pair C N) :=
  h.mono fun _ hn f g hh => ⟨hh.1,hn f g hh.2⟩

theorem Stronger.retains (h : Stronger M N) (ht : Retains R α A r N) :
    Retains R α A r M := by
  intro f g hh
  apply ht
  filter_upwards [hh,h] with n hn hu
  exact ⟨hn.1,hu _ _ hn.2⟩

theorem Stronger.entropy (h : Stronger M N) (ht : Entropy α r A N) :
    Entropy α r A M := by
  intro B hB
  obtain ⟨H,hH,hh⟩ := ht B hB
  refine ⟨H,hH,?_⟩
  filter_upwards [h,hh] with n hn hu
  intro g hg hs
  apply le_trans _ (hu g hg hs)
  exact Set.ncard_mono fun f hf => hn f g hf

theorem HiddenRange.enlarge (h : HiddenRange α r b) (hα : 0<α) (hl : α≤1)
    (ha : 2≤a) (hb : 0<b) (hA : Base A) (hf : BelowFull A)
    (hm : Conditional α V N) (hv : Fits A (load V))
    (hs : Stronger M N) (he : EditTolerance b M) (hc : 0<c) (k : ℕ) (P : Prop) :
    DepthClassification α A r (pair (Mixed.Reads (window (fun _ => k) c P) a) M)
      (P ∧ 2^(r+1)≤k) := by
  let W := window (fun _ => k) c P
  have hw : Mixed.high_capped W (adjust α a) :=
    ⟨fun _ => k,by fun_prop,Eventually.of_forall fun _ _ _ hu _ _ => hu.1⟩
  obtain ⟨D,hd,d,hD⟩ := h.missing he (by linarith : 0<a) hb W
  have hx (hh : Fits A D) : P ∧ 2^(r+1)≤k := by
    by_contra hu
    apply hf
    apply (hA.apply hh (show PolynomiallyBounded (fun n => (n+2)^d) by fun_prop)).weaken
    filter_upwards [hD] with n hn
    rw [penalty,ite_eq_right (mt (window_status hc n k r P).mp hu)] at hn
    exact hn
  have hp (hh : PackingAt α r A (pair (Mixed.Reads W a) M)) := hx (hh D hd)
  have ht (hh : P ∧ 2^(r+1)≤k) :
      Fits A (load (enabled W r (union (Mixed.admitted W (adjust α a)) V))) := by
    rw [enabled_load hA,bounded_add hA (bound_window a α c k P)]
    refine ⟨hv,0,Eventually.of_forall fun n => ?_⟩
    rw [penalty,ite_eq_left ((window_status hc n k r P).mpr hh)]
    exact Nat.zero_le _
  have hz := hs.pair (Mixed.Reads W a)
  have hu := (Profile.entries hα hl ha hw).conditional.union hm
  have hw' (hh : P ∧ 2^(r+1)≤k) := hu.recovers hA (first_sees W a N) ha (ht hh)
  have hh (hp : P ∧ 2^(r+1)≤k) := hz.entropy (hw' hp).2.2
  exact ⟨⟨fun hr => hp (depth_of_retains hA (.inl hr)),fun h => hz.retains (hw' h).1⟩,
    ⟨fun hr => hp (depth_of_retains hA (.inr hr)),fun h => hz.retains (hw' h).2.1⟩,
    ⟨fun hr => hp (hr.at_depth hA),hh⟩,
    ⟨hp,fun h => (hh h).at_depth hA⟩,
    ⟨fun ho h => (hh h).no_gaps hA ho,fun h => hd.obstruction hA (mt hx h)⟩⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
