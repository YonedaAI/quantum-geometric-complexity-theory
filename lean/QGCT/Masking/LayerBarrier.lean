module

public import QGCT.Masking.LayerWidth

/-!
# A degree barrier for simultaneous translated samples

Below any fixed power of the input width, the degree allowance must
stay bounded to force polynomial cost even if both tables meet the
degree bound, their top parts agree, and the reference is quartic.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Noise Cslib.Circuits QGCT.Moments QGCT.Voting QGCT.Batch Filter
open Cslib.Circuits.Boolean (interpretation)

theorem Noise.Low.weaken {n r s : ℕ} {f : BooleanFunction n} (h : Low r f) (hr : r ≤ s) :
    Low s f := by
  induction hr with
  | refl => exact h
  | step _ ih => exact ih.mono

namespace Layers

variable {m n t r : ℕ} {R D : ℕ → ℕ} {f g : BooleanFunction n}

structure Pair (r t : ℕ) (f g : BooleanFunction n) : Prop where
  left : Low (r+1) f
  right : Low (r+1) g
  top : Low r (combine f g)
  small : size g ≤ ceiling n
  samples : SampleAgreement f g t

theorem pair_zero (n r t : ℕ) : Pair r t (emptyTable n) (emptyTable n) := by
  refine ⟨Low.empty _,Low.empty _,Low.empty _,?_,fun _ _ _ => ?_⟩
  · exact (show size (emptyTable n) ≤ 1 from
      (Synthesis.const (s := inputs n) false).complexity_le).trans (by unfold ceiling;omega)
  exact ⟨Equiv.refl _,fun _ => rfl,fun _ _ => rfl⟩

theorem maximal (n r t : ℕ) :
    ∃ f g : BooleanFunction n, Pair r t f g ∧
      ∀ s l, s+1 ≤ r → 0 < l → 2^s ≤ n → count (s*l) t + s*l ≤ n →
        l^s ≤ classExponent n (batchSize f) := by
  let S := {f : BooleanFunction n | ∃ g, Pair r t f g}
  obtain ⟨f,⟨g,hg⟩,hf⟩ := Set.exists_max_image S
    (fun u => classExponent n (batchSize u)) (Set.toFinite _)
    ⟨_,_,pair_zero n r t⟩
  refine ⟨f,g,hg,fun s l hr hl hs hn => ?_⟩
  obtain ⟨u,v,hv,hc,⟨hu,hd,he⟩,hp⟩ := witness hl hs hn
  exact hp.trans (hf u ⟨v,hu.weaken (Nat.succ_le_succ hr),hv.weaken (Nat.succ_le_succ hr),
    hd.weaken hr,hc,he⟩)

def Bounded (R : ℕ → ℕ) := ∃ s : ℕ, ∀ᶠ n in atTop, R n ≤ s

theorem Bounded.size (hr : Bounded R) {F : Tables}
    (hF : ∀ᶠ n in atTop, Low (R n+1) (F n)) :
    PolynomiallyBounded (fun n => size (F n)) := by
  obtain ⟨s,hs⟩ := hr
  have hp : PolynomiallyBounded (fun n => 6 * (n+1)^s) := by fun_prop
  apply hp.mono
  filter_upwards [hF,hs] with n hn h
  exact (Nat.le_add_right _ 5).trans (hn.weaken (Nat.succ_le_succ h)).size

theorem PowerOrder.large (hD : PowerOrder D) (R : ℕ → ℕ) :
    ∃ F G : Tables, (∀ n, Pair (R n) (D n) (F n) (G n)) ∧
      ∀ j, ∃ s, ∀ᶠ n in atTop, s < R n → n^j < batchSize (F n) := by
  choose F G hfg hf using fun n => maximal n (R n) (D n)
  refine ⟨F,G,hfg,fun j => ?_⟩
  have hp : PolynomiallyBounded (fun n => 289 * (n+n^j+1)^3) := by fun_prop
  obtain ⟨k,hk⟩ := hp
  obtain ⟨s,hs⟩ := hD.exceeds k
  refine ⟨s,?_⟩
  filter_upwards [hk,hs] with n hn he
  rintro hr
  obtain ⟨h₂,l,hl,hw,hm⟩ := he
  by_contra! hu
  apply hm.not_ge
  apply ((hf n s l hr hl h₂ hw).trans (classExponent_le _ _)).trans
  exact le_trans (by gcongr) hn

theorem PowerOrder.families (hD : PowerOrder D) (R : ℕ → ℕ) :
    ∃ F G : Tables, (∀ n, Pair (R n) (D n) (F n) (G n)) ∧
      (PolynomiallyBounded (fun n => size (F n)) ↔ Bounded R) ∧
      (PolynomiallyBounded (fun n => batchSize (F n)) ↔ Bounded R) := by
  obtain ⟨F,G,hfg,hf⟩ := hD.large R
  have hb : PolynomiallyBounded (fun n => batchSize (F n)) → Bounded R := by
    rintro ⟨j,hj⟩
    obtain ⟨s,hs⟩ := hf j
    refine ⟨s,?_⟩
    filter_upwards [hj,hs] with n hn hh
    exact le_of_not_gt fun ht => hn.not_gt (hh ht)
  have hu (h : Bounded R) := h.size (F := F) (Eventually.of_forall fun n => (hfg n).left)
  exact ⟨F,G,hfg,⟨fun h => hb (batch_poly_of_size h),hu⟩,⟨hb,fun h => batch_poly_of_size (hu h)⟩⟩

theorem PowerOrder.hard (hD : PowerOrder D) (hr : Tendsto R atTop atTop) :
    ∃ F G : Tables, (∀ n, Pair (R n) (D n) (F n) (G n)) ∧
      ∀ j, ∀ᶠ n in atTop, n^j < batchSize (F n) ∧ n^j < size (F n) := by
  obtain ⟨F,G,hfg,hf⟩ := hD.large R
  refine ⟨F,G,hfg,fun j => ?_⟩
  obtain ⟨s,hs⟩ := hf j
  filter_upwards [hs,hr.eventually (eventually_gt_atTop s)] with n hn hh
  exact ⟨hn hh,(hn hh).trans_le (Nat.ceil_le.mpr (maximum_complexity _))⟩

end Layers

end QGCT.Masking
