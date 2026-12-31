module

public import QGCT.Masking.QuerySignalFailure

/-!
# Exact order criterion with arbitrary intermittent precision at a fixed depth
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

theorem HiddenRange.classify (h : HiddenRange α r b) (hα : 0<α) (hl : α≤1)
    (ha : 2≤a) (hb : 0<b) (hA : Base A) (hw : Mixed.high_capped W (adjust α a))
    (hm : Conditional α V M) (he : EditTolerance b M) :
    DepthClassification α A r (pair (Mixed.Reads W a) M)
      (Fits A (load (enabled W r (union (Mixed.admitted W (adjust α a)) V)))) := by
  obtain ⟨D,hd,c,hc⟩ := h.missing he (by linarith : 0<a) hb W
  have hx (h : Fits A D) : Fits A (penalty W r) :=
    (hA.apply h (show PolynomiallyBounded (fun n => (n+2)^c) by fun_prop)).weaken hc
  have ht := (Profile.entries hα hl ha hw).conditional.union hm
  have hv := ht.recovers (r := r) hA (first_sees W a M) ha
  have hp (hh : PackingAt α r A (pair (Mixed.Reads W a) M)) :=
    (enabled_load hA).mpr ⟨ht.lower.packing_required hα hl hA hh.packing,hx (hh D hd)⟩
  refine ⟨⟨fun hr => hp (depth_of_retains hA (.inl hr)),fun hf => (hv hf).1⟩,
    ⟨fun hr => hp (depth_of_retains hA (.inr hr)),fun hf => (hv hf).2.1⟩,
    ⟨fun hr => hp (hr.at_depth hA),fun hf => (hv hf).2.2⟩,
    ⟨hp,fun hf => (hv hf).2.2.at_depth hA⟩,
    ⟨fun ho hf => (hv hf).2.2.no_gaps hA ho,?_⟩⟩
  intro hf
  rw [enabled_load hA] at hf
  by_cases hu : Fits A D
  · exact ht.lower.obstruction hα hl hA (fun hh => hf ⟨hh,hx hu⟩) _
  exact hd.obstruction hA hu

theorem window_status (hc : 0<c) (n k r : ℕ) (P : Prop) :
    Present (window (fun _ => k) c P) r n ↔ P ∧ 2^(r+1)≤k := by
  constructor
  · rintro ⟨t,ht,_,hd,hp,_⟩
    rw [pow_succ,mul_comm]
    exact ⟨hp,(Nat.mul_le_mul_left _ ht).trans hd⟩
  exact fun h => (window_presence hc h.2 n).mpr h.1

theorem HiddenRange.activation (h : HiddenRange α r b) (hα : 0<α) (hl : α≤1)
    (ha : 2≤a) (hb : 0<b) (hA : Base A) (hf : BelowFull A)
    (hm : Conditional α V M) (he : EditTolerance b M) (hc : 0<c) (k : ℕ) (P : Prop) :
    DepthClassification α A r (pair (Mixed.Reads (window (fun _ => k) c P) a) M)
      ((P ∧ 2^(r+1)≤k) ∧ Fits A (load V)) := by
  let W := window (fun _ => k) c P
  have hw : Mixed.high_capped W (adjust α a) :=
    ⟨fun _ => k,by fun_prop,Eventually.of_forall fun _ _ _ hu _ _ => hu.1⟩
  have hp : Fits A (penalty W r) ↔ P ∧ 2^(r+1)≤k := by
    constructor
    · intro hh
      by_contra hx
      apply hf
      apply hh.weaken
      filter_upwards with n
      rw [penalty,ite_eq_right (mt (window_status hc n k r P).mp hx)]
    intro hx
    refine ⟨0,Eventually.of_forall fun n => ?_⟩
    rw [penalty,ite_eq_left ((window_status hc n k r P).mpr hx)]
    exact Nat.zero_le _
  apply (h.classify hα hl ha hb hA hw hm he).iff
  rw [enabled_load hA,hp,bounded_add hA (bound_window a α c k P),and_comm]

theorem HiddenRange.blind (h : HiddenRange α r b) (ha : 0<a) (hb : 0<b)
    (he : EditTolerance b M) (hc : 0<c) {P : Prop} (hx : ¬ (P ∧ 2^(r+1)≤k)) :
    Everywhere α r (pair (Mixed.Reads (window (fun _ => k) c P) a) M) :=
  h.everywhere he ha hb (Eventually.of_forall fun n => mt (window_status hc n k r P).mp hx)

end Coherent.Quotients.Fusion

end QGCT.Masking
