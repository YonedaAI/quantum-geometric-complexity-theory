module

public import QGCT.Masking.ScalarResources

/-!
# Exact order and position thresholds with scalar observations

For the general tradeoff, count distinct positions in each response
list. For exponentially many queries at the original half-order,
even the total length of each list, repetitions included, fits the
same cap. Every query is fixed independently of the two functions.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics

namespace Positions.Scalar

variable {a h t : ℕ → ℕ} {Q : Menus}

theorem necessary (ha : Counted a Q) (hc : Capped h Q)
    (hs : PreservesSize t Q ∨ PreservesPrice t Q) : Required a h ∧ Scale t :=
  tensor_necessary (within_pools ha hc) (hs.imp PreservesSize.tensor PreservesPrice.tensor)

theorem reconstruction_iff (a h t : ℕ → ℕ) :
    (∃ Q, Counted a Q ∧ Capped h Q ∧ Reconstruction t Q) ↔ Required a h ∧ Scale t := by
  constructor
  · rintro ⟨Q,ha,hc,hr⟩
    exact necessary ha hc (Or.inl hr.size)
  intro hh
  obtain ⟨P,hw,B,hB,he⟩ := (tensor_reconstruction_iff _ _ _).mpr hh
  obtain ⟨Q,hq,hs,_,hm⟩ := select hw t
  refine ⟨Q,hq,hs,B,hB,?_⟩
  filter_upwards [he] with n hn
  exact fun f g hp => hn f g ((hm n f g).mp hp)

theorem preservation_iff (a h t : ℕ → ℕ) :
    (∃ Q, Counted a Q ∧ Capped h Q ∧ (PreservesSize t Q ∨ PreservesPrice t Q)) ↔
      Required a h ∧ Scale t := by
  constructor
  · rintro ⟨Q,ha,hc,hs⟩
    exact necessary ha hc hs
  intro hh
  obtain ⟨Q,ha,hc,hr⟩ := (reconstruction_iff _ _ _).mpr hh
  exact ⟨Q,ha,hc,Or.inl hr.size⟩

theorem tradeoff (a h t : ℕ → ℕ) :
    (∃ Q, Counted a Q ∧ Capped h Q ∧ PreservesSize t Q ∧ PreservesPrice t Q) ↔
      (fun n : ℕ => (n:ℝ) / Real.log n) =O[atTop] (fun n => (t n:ℝ)) ∧
      (fun n : ℕ => (n:ℝ) / Real.log n) =O[atTop] (fun n => ((2^(n-h n) : ℕ):ℝ)) ∧
      ∃ C : ℕ, ∀ᶠ n in atTop, h n ^ 2 ≤ C * (a n + n) * (Nat.log 2 n+1) := by
  rw [← scale_iff_bigO,← scale_iff_bigO]
  change _ ↔ Scale t ∧ Required a h
  constructor
  · rintro ⟨Q,ha,hc,hs,_⟩
    exact (necessary ha hc (Or.inl hs)).symm
  intro hh
  obtain ⟨Q,ha,hc,hr⟩ := (reconstruction_iff _ _ _).mpr hh.symm
  exact ⟨Q,ha,hc,hr.size,hr.price⟩

theorem half_length {n h : ℕ} (hw : h+2*digits n+2*digits n ≤ n) :
    4*halfOrder n * 2^(n-(h+2*digits n+2*digits n)) ≤ 2^(n-h) := by
  have hd : 0 < digits n := digits_pos _
  have he : n+1 ≤ 2^(digits n) := Nat.lt_pow_succ_log_self (by decide) _
  have hh : 4*halfOrder n ≤ 2^(4*digits n) := by
    apply (Nat.mul_le_mul (le_refl 4) ((order_bound n).trans he)).trans
    rw [show 4 = 2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.mul_le_mul_right _ hh).trans
  rw [← pow_add,show 4*digits n + (n-(h+2*digits n+2*digits n)) = n-h by omega]

theorem half_order_iff (h : ℕ → ℕ) :
    (∃ Q, Counted (fun _ => 0) Q ∧ LengthCap h Q ∧
      ∀ᶠ n in atTop, Reconstructs (n+2) (halfOrder n) (Q n)) ↔ Fits h := by
  constructor
  · rintro ⟨Q,ha,hc,hr⟩
    have hu : Reconstruction halfOrder Q := ⟨fun n => n+2,by fun_prop,hr⟩
    exact (required_zero_iff _).mp (necessary ha hc.capped (Or.inl hu.size)).1
  intro hh
  obtain ⟨P,hw,he⟩ := (Positions.half_order_iff _).mpr hh.inflate.inflate
  have hp : Within (fun _ => 0) (fun n => h n+2*digits n+2*digits n) P := by
    simpa [Within,Exponential] using hw
  obtain ⟨Q,hq,_,hl,hm⟩ := select hp halfOrder
  refine ⟨Q,hq,?_,?_⟩
  · filter_upwards [hl,inflated_fits hh.inflate] with n hn hd
    exact fun q hu => (hn q hu).trans (half_length hd)
  filter_upwards [he] with n hn
  exact fun f g hu => hn f g ((hm n f g).mp hu)

end Positions.Scalar

end QGCT.Masking
