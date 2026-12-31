module

public import QGCT.Masking.QuerySignalAccess

/-!
# Exact mixed-precision criterion with an intermittent measurement schedule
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

theorem first_sees (W : Schedule) (a : ℝ) (M : Magnitude.Tests) :
    Mixed.Sees W a (pair (Mixed.Reads W a) M) :=
  (reads_sees W a).mono fun _ hn f g h => hn f g h.1

theorem Covered.intermittent (h : Covered X b M) (hα : 0 < α) (hl : α ≤ 1)
    (hw : Free.Window X) (ha : 2 ≤ a) (hb : 0 < b) (he : b < 2)
    (hA : Base A) (hw' : Mixed.high_capped W (adjust α a)) (hm : Conditional α V M)
    (hu : ∀ᶠ n in atTop, Present W 0 n → Present W r n) :
    Classification α A r (pair (Mixed.Reads W a) M)
      (Fits A (load (enabled W r (union (Mixed.admitted W (adjust α a)) V)))) := by
  obtain ⟨D,hd,c,hc⟩ := h.missing hα hl hw (by linarith : 0<a) hb he W
  have hx (h : Fits A D) : Fits A (penalty W r) := by
    apply (hA.apply h (show PolynomiallyBounded (fun n => (n+2)^c) by fun_prop)).weaken
    filter_upwards [hc,hu] with n hn hh
    apply le_trans _ hn
    unfold penalty
    split_ifs <;> first | exact Nat.zero_le _ | exact le_rfl | tauto
  have ht := (Profile.entries hα hl ha hw').conditional.union hm
  have hv := ht.recovers (r := r) hA (first_sees W a M) ha
  have hp (hh : Packing α A (pair (Mixed.Reads W a) M)) :=
    (enabled_load hA).mpr ⟨ht.lower.packing_required hα hl hA hh,hx (hh D hd)⟩
  refine ⟨⟨fun hr => hp (packing_of_retains hA (.inl hr)),fun hf => (hv hf).1⟩,
    ⟨fun hr => hp (packing_of_retains hA (.inr hr)),fun hf => (hv hf).2.1⟩,
    ⟨fun hr => hp (hr.packing hA),fun hf => (hv hf).2.2⟩,
    ⟨hp,fun hf => (hv hf).2.2.packing hA⟩,
    ⟨fun ho hf => (hv hf).2.2.no_gaps hA ho,?_⟩⟩
  intro hf
  rw [enabled_load hA] at hf
  by_cases hu : Fits A D
  · exact ht.lower.obstruction hα hl hA (fun hh => hf ⟨hh,hx hu⟩) _
  exact hd.obstruction hA hu _

theorem Covered.at_zero (h : Covered X b M) (hα : 0 < α) (hl : α ≤ 1)
    (hw : Free.Window X) (ha : 2 ≤ a) (hb : 0 < b) (he : b < 2)
    (hA : Base A) (hw' : Mixed.high_capped W (adjust α a)) (hm : Conditional α V M) :
    Classification α A 0 (pair (Mixed.Reads W a) M)
      (Fits A (load (enabled W 0 (union (Mixed.admitted W (adjust α a)) V)))) :=
  h.intermittent hα hl hw ha hb he hA hw' hm (Eventually.of_forall fun _ hh => hh)

theorem penalty_iff (ha : ∀ d, ∀ᶠ n in atTop, A n ^ d < 2^n) :
    Fits A (penalty W r) ↔ ∀ᶠ n in atTop, Present W r n := by
  constructor
  · rintro ⟨d,hd⟩
    filter_upwards [hd,ha d] with n hn hh
    by_contra hx
    rw [penalty,ite_eq_right hx] at hn
    exact hh.not_ge hn
  intro h
  refine ⟨0,?_⟩
  filter_upwards [h] with n hn
  simp [penalty,hn]

theorem Covered.polynomial (h : Covered X b M) (hα : 0 < α) (hl : α ≤ 1)
    (hw : Free.Window X) (ha : 2 ≤ a) (hb : 0 < b) (he : b < 2)
    (hw' : Mixed.high_capped W (adjust α a)) (hm : Conditional α V M) :
    Classification α id 0 (pair (Mixed.Reads W a) M)
      (Coverage id (Magnitude.depth (union (Mixed.admitted W (adjust α a)) V)) ∧
        ∀ᶠ n in atTop, Present W 0 n) := by
  have hi : Base id := Eventually.of_forall fun _ => le_rfl
  apply (h.at_zero hα hl hw ha hb he hi hw' hm).iff
  rw [enabled_load hi,load_iff hi,penalty_iff (A := id) power_domination]

end Coherent.Quotients.Fusion

end QGCT.Masking
