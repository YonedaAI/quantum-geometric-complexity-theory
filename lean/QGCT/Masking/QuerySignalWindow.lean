module

public import QGCT.Masking.QuerySignalBounded

/-!
# One bounded precise channel with a coarser family of tests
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

open Mixed (once)

variable {P : Prop} {L z : ℝ}


theorem window_presence (hc : 0 < c) (hk : 2^(r+1) ≤ k) (n : ℕ) :
    Present (window (fun _ => k) c P) r n ↔ P := by
  constructor
  · rintro ⟨_,_,_,_,hp,_⟩
    exact hp
  intro hp
  rw [pow_succ,mul_comm] at hk
  exact ⟨2^r,le_rfl,c-1,hk,hp,Nat.sub_add_cancel hc⟩

theorem window_activation (P : Prop) (h : Covered X b M) (hα : 0 < α) (hl : α ≤ 1)
    (hw : Free.Window X) (ha : 2 ≤ a) (hb : 0 < b) (he : b < 2)
    (hc : 0 < c) (hk : 2^(r+1) ≤ k)
    (hA : Base A) (hf : BelowFull A) (hm : Conditional α V M) :
    let C := Mixed.Reads (window (fun _ => k) c P) a
    Everywhere α r C ∧ Everywhere α r M ∧
      Classification α A r (pair C M) (P ∧ Fits A (load V)) := by
  let W := window (fun _ => k) c P
  have ht : Mixed.high_capped W (adjust α a) :=
    ⟨fun _ => k,by fun_prop,Eventually.of_forall fun _ _ _ hu _ _ => hu.1⟩
  have hs := bound_window a α c k P
  have hu : ∀ᶠ n in atTop, Present W 0 n → Present W r n := by
    refine Eventually.of_forall ?_
    rintro n ⟨_,_,_,_,hp,_⟩
    exact (window_presence hc hk n).mpr hp
  have hp : Fits A (penalty W r) ↔ P := by
    constructor
    · intro hh
      by_contra hx
      apply hf
      apply hh.weaken
      filter_upwards with n
      simp [penalty,W,window_presence hc hk,hx]
    intro hx
    refine ⟨0,Eventually.of_forall fun n => ?_⟩
    simp [penalty,W,window_presence hc hk,hx]
  refine ⟨((Profile.entries hα hl ha ht).everywhere hα hl r).mpr
      ⟨k,Eventually.of_forall hs⟩,h.everywhere hl hw hb he r,?_⟩
  apply (h.intermittent hα hl hw ha hb he hA ht hm hu).iff
  rw [enabled_load hA,hp,bounded_add hA hs,and_comm]

theorem active_once (D : ℕ → ℕ) (hc : 0 < c) :
    Joint.active (once D c) = Magnitude.interval (fun n => 2*D n) (fun _ => True) := by
  ext n d
  constructor
  · rintro ⟨_,⟨_,hd,rfl,rfl⟩,_⟩
    exact ⟨hd,trivial⟩
  exact fun hh => ⟨c,⟨D n,hh.1,rfl,rfl⟩,hc⟩

theorem full_activation (P : Prop) (hα : 0 < α) (hl : α ≤ 1)
    (ha : 2 ≤ a) (hb : (2:ℝ)^α ≤ b) (he : b < 2)
    (hc : 0 < c) (hk : 2^(r+1) ≤ k) (hj : 0 < j)
    (hA : Base A) (hf : BelowFull A) (hd : PolynomiallyBounded D) :
    let C := Mixed.Reads (window (fun _ => k) c P) a
    let T := Joint.full (once D j) b
    Everywhere α r C ∧ Everywhere α r T ∧
      Classification α A r (pair C T) (P ∧ Coverage A D) := by
  have hp : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hu : ∀ n t, ∀ i ∈ once D j n t, i ≤ j := fun _ _ _ hi => hi.2.le
  have hh := window_activation P (half_full hp) hα hl (once_window hd j) ha hp he hc hk hA hf
    (Conditional.unrestricted hα hl hb hu)
  simpa only [active_once D hj,interval_coverage hA,Coverage.double] using hh

end Coherent.Quotients.Fusion

end QGCT.Masking
