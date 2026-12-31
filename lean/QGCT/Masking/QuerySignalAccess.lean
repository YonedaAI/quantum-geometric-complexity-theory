module

public import QGCT.Masking.QuerySignalMissing

/-!
# Access to auxiliary measurements can vary with the width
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

def enabled (W : Schedule) (r : ℕ) (U : ℕ → Set ℕ) (n : ℕ) :=
  if Present W r n then U n else ∅

def access (α : ℝ) (W : Schedule) (r : ℕ) : Magnitude.Tests :=
  fun n f g => Present W r n → certified α n f g

theorem enabled_load (hA : Base A) :
    Fits A (load (enabled W r U)) ↔ Fits A (load U) ∧ Fits A (penalty W r) := by
  have he (n) : load (enabled W r U) n = if Present W r n then load U n else 2^n := by
    split
    · rename_i h
      simp only [load,Magnitude.depth,enabled,ite_eq_left h]
    rename_i h
    have hu := congrFun load_empty n
    simpa only [load,Magnitude.depth,enabled,ite_eq_right h] using hu
  constructor
  · intro h
    constructor
    · apply h.weaken
      filter_upwards with n
      rw [he]
      split
      · exact le_rfl
      exact Nat.pow_le_pow_right (by decide : 0<2) (Nat.div_le_self ..)
    apply h.weaken
    filter_upwards with n
    rw [he,penalty]
    split <;> omega
  rintro ⟨hu,hp⟩
  apply (hA.sum hu hp).weaken
  filter_upwards with n
  rw [he,penalty]
  split <;> omega

theorem Conditional.enabled (h : Conditional α U M) (W : Schedule) (r : ℕ) :
    Transfer α (Fusion.enabled W r U) (pair (access α W r) M) := by
  intro j
  obtain ⟨B,hB,hb⟩ := h.certified.transfer j
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with n hn
  intro t ht x hx he f g hg hm
  by_cases hp : Present W r n
  · rw [Fusion.enabled,ite_eq_left hp] at ht
    exact hn _ ht x hx he f g hg ⟨hm.1 hp,hm.2⟩
  rw [Fusion.enabled,ite_eq_right hp] at ht
  exact ht.elim

theorem access_of_sees (α : ℝ) (r : ℕ) (hs : Mixed.Sees W a M) (ha : 2 ≤ a) :
    ∀ᶠ n in atTop, ∀ f g, Tree (width α n) r g → M n f g → access α W r n f g := by
  filter_upwards [hs,allowed ha] with n hn hh
  intro f g hg hm hp j hj
  obtain ⟨t,ht,c,hc⟩ := hp
  have hu : Near f g (c+1) (2*t) (error a n) := by
    rw [near_iff]
    have hv : error a n * (2^n)^(c+1) = 2*(2^(c+1)/a)^n := by
      rw [error,div_pow,Dense.swapped (2:ℝ) n (c+1),one_div,mul_assoc,inv_mul_eq_div]
    rw [hv]
    exact hn f g hm _ _ hc
  rcases le_total j r with hr|hr
  · exact hu.shared ((Nat.pow_le_pow_right (by decide : 0<2) hr).trans ht) hh hj
  exact (hu.shared ht hh hg).raise (Nat.succ_le_succ hr)

theorem Conditional.recovers (h : Conditional α U M) (hA : Base A)
    (hs : Mixed.Sees W a M) (ha : 2 ≤ a) (hu : Fits A (load (Fusion.enabled W r U))) :
    Retains size α A r M ∧ Retains batchSize α A r M ∧ Entropy α r A M := by
  have ht := h.enabled W r
  have hx := access_of_sees α r hs ha
  have hv : ∀ {R : Resource}, (@R = @size ∨ @R = @batchSize) → Retains R α A r M := by
    intro R hr f g hh
    apply ht.retains hA hu r hr f g
    filter_upwards [hh,hx] with n hn he
    exact ⟨hn.1,he _ _ hn.1 hn.2,hn.2⟩
  refine ⟨hv (.inl rfl),hv (.inr rfl),?_⟩
  intro B hB
  obtain ⟨H,hH,hh⟩ := ht.entropy hA hu r B hB
  refine ⟨H,hH,?_⟩
  filter_upwards [hh,hx] with n hn he
  intro g hg hc
  apply le_trans _ (hn g hg hc)
  exact Set.ncard_mono (fun f hf => ⟨he f g hg hf,hf⟩)

end Coherent.Quotients.Fusion

end QGCT.Masking
