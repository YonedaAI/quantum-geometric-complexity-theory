module

public import QGCT.Masking.NoiseBroken
public import QGCT.Masking.OddLower

/-!
# Sharp finite tolerances for recovery by an unrestricted readout

For positive width and d = 2k ≤ 2^n, total variation strictly below
d / 2^n or normalized order d entry error strictly below 2d / 2^n
forces signed readout from the translated comparison table. At equality
the point indicator and the zero function already defeat ordinary
readout. This obstruction concerns the form of recovery. It does
not by itself give a separation of polynomial circuit classes.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {n k d : ℕ} {ε : ℝ}

def emptyTable (n : ℕ) : BooleanFunction n := fun _ => false

theorem point_variation (S : Finset (BitString n)) :
    variation (translates (originPoint n)) (translates (emptyTable n)) S = 2*(#S : ℤ) := by
  have hh : ∀ a, a ∉ S → ∀ x ∈ S,
      translates (originPoint n) a x = translates (emptyTable n) a x := by
    intro a ha x hx
    have hn : a ≠ x := fun he => ha (he.symm ▸ hx)
    change decide (shift a x = origin n) = false
    simp [hn]
  apply le_antisymm (coupling (Equiv.refl _) S hh)
  let p := fun u : BitString n → Bool => if u = emptyTable n then (1:ℤ) else -1
  have hp (u) : |p u| ≤ 1 := by unfold p; split <;> norm_num
  have h₁ (a : BitString n) : p (sample (translates (emptyTable n)) S a) = 1 := by
    apply ite_eq_left
    funext x
    simp [sample,clip,translates,emptyTable]
  have h₂ (a : BitString n) : p (sample (translates (originPoint n)) S a) =
      1 - 2*(if a ∈ S then 1 else 0) := by
    by_cases ha : a ∈ S
    · have he : sample (translates (originPoint n)) S a ≠ emptyTable n := by
        intro he
        have hh := congrFun he a
        rw [sample,clip_apply _ ha,translates,shift_self] at hh
        simp [originPoint,emptyTable] at hh
        exact hh rfl
      norm_num [p,ha,he]
    have he : sample (translates (originPoint n)) S a = emptyTable n := by
      funext x
      by_cases hx : x ∈ S
      · rw [sample,clip_apply _ hx,hh _ ha _ hx]
        rfl
      simp [sample,clip,hx,emptyTable]
    simp [p,ha,he]
  have he := difference_le (translates (originPoint n)) (translates (emptyTable n)) S p hp
  simp only [h₁,h₂,sum_sub_distrib,← mul_sum,sum_boole,show (univ.filter fun x => x ∈ S) = S by ext; simp] at he
  apply le_trans _ he
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (by positivity)]

theorem point_tv (n d : ℕ) : TVClose (originPoint n) (emptyTable n) d ((d:ℝ)/2^n) := by
  intro S hs
  rw [tv,point_variation]
  push_cast
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)

theorem point_even (n k : ℕ) : EvenClose (originPoint n) (emptyTable n) k ((4:ℝ)*k/2^n) := by
  have he : 2 * (((2*k : ℕ):ℝ) / 2^n) = (4:ℝ)*k/2^n := by push_cast; ring
  rw [← he]
  exact (point_tv n (2*k)).entries _ le_rfl

theorem point_not_readout (hn : 0 < n) : ¬ Readout (originPoint n) (emptyTable n) := by
  rintro ⟨p,hp⟩
  have he : originPoint n (origin n) = originPoint n (fun _ => true) :=
    by rw [← hp,← hp]; rfl
  have hne : (fun _ : Fin n => true) ≠ (fun _ => false) :=
    fun h => (by decide : true ≠ false) (congrFun h ⟨0,hn⟩)
  simp [originPoint,hne] at he
  exact he rfl

theorem tv_readout_iff (hn : 0 < n) (hk : 2*k ≤ 2^n) :
    (∀ f g : BooleanFunction n, TVClose f g (2*k) ε → Readout f g) ↔
      ε < (2:ℝ)*k / 2^n := by
  constructor
  · intro h
    by_contra! he
    apply point_not_readout hn
    apply h
    intro S hs
    exact (point_tv _ _ _ hs).trans (by push_cast;exact he)
  exact fun he _ _ h => (h.signedReadout hk he).readout

theorem even_readout_iff (hn : 0 < n) (hk : 2*k ≤ 2^n) :
    (∀ f g : BooleanFunction n, EvenClose f g k ε → Readout f g) ↔
      ε < (4:ℝ)*k / 2^n := by
  constructor
  · intro h
    by_contra! he
    exact point_not_readout hn (h _ _ (fun xs => (point_even n k xs).trans he))
  exact fun he _ _ h => (h.signedReadout hk he).readout

theorem tv_signed_iff (hn : 0 < n) (hk : 2*k ≤ 2^n) :
    (∀ f g : BooleanFunction n, TVClose f g (2*k) ε → SignedReadout f g) ↔
      ε < (2:ℝ)*k / 2^n := by
  exact ⟨fun h => (tv_readout_iff hn hk).mp (fun _ _ he => (h _ _ he).readout),
    fun he _ _ h => h.signedReadout hk he⟩

theorem even_signed_iff (hn : 0 < n) (hk : 2*k ≤ 2^n) :
    (∀ f g : BooleanFunction n, EvenClose f g k ε → SignedReadout f g) ↔
      ε < (4:ℝ)*k / 2^n := by
  exact ⟨fun h => (even_readout_iff hn hk).mp (fun _ _ he => (h _ _ he).readout),
    fun he _ _ h => h.signedReadout hk he⟩

end Noise

end QGCT.Masking
