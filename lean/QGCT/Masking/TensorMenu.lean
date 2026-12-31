module

public import QGCT.Masking.PositionTensor
public import QGCT.Masking.PositionFinite

/-!
# A finite universal family at one even order

Use the same tensor order on the spanning lists and on the prefix
classes. The first collection handles small spectra by exact expansion.
The second supplies the shorter tensor required for the Walsh weighting
when the spectrum is large.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Rigidity

namespace Positions

variable {n t B k w C a : ℕ}

theorem tensor_family (hw : w ≤ n) (hB : 0 < B) (hk : 0 < k) (ht : k+1 ≤ t)
    (hp : 2^w ≤ B^(2*k)) (hr : 2^n ≤ B^(2*t)) :
    ∃ F : Family n, F.card ≤ (2^n+1) + 2^(w*(2*(k+1))) ∧
      (∀ U ∈ F, U.card ≤ max (2^(n-w)*(n+1)) (2*(k+1)*2^(n-w))) ∧
      TensorReconstructs B t F := by
  obtain ⟨F,hf,hF,ha⟩ := walsh_anchors n (by positivity : 0 < 2^(n-w))
  obtain ⟨G,hg,hG,hb⟩ := universal_buckets hw (2*(k+1))
  refine ⟨F ∪ G,(card_union_le _ _).trans (Nat.add_le_add hf hg),?_,?_⟩
  · intro U hu
    rcases mem_union.mp hu with h|h
    · exact (hF U h).trans (le_max_left _ _)
    exact (hG U h).trans (le_max_right _ _)
  intro f g hm H hc
  have he := (hm.mono subset_union_right).covered (Nat.succ_pos _) ht hb
  rcases le_total (spectrum f).card (2^(n-w)) with hs|hs
  · obtain ⟨U,hu,z,hz,heq⟩ := ha (spectrum f) hs
    have ht' : EvenAgreement f g t :=
      extend_moment (spectrum_eq (Nat.succ_pos _) he) heq
        (fun u => hm U (mem_union_left _ hu) _ fun i => hz (u i))
    exact full_majority ht' (by omega) hB hr hc
  apply Weighted.spectrum_majority he hB hk _ hc
  exact (show 2^n = 2^w * 2^(n-w) by rw [← pow_add,Nat.add_sub_of_le hw]).le.trans
    (Nat.mul_le_mul hp hs)

theorem tensor_menu_split (hn : 0 < n) (ha : n ≤ a) (hw : w ≤ n) (hB : n+2 ≤ B)
    (hc : w^2 ≤ C*a*digits n) (ht : 2 ≤ t)
    (hsmall : 2^w ≤ B^(2*(t-1))) (hr : 2^n ≤ B^(2*t)) :
    ∃ F : Family n, F.card ≤ 2^((2*C+5)*a) ∧
      (∀ U ∈ F, U.card ≤ (2*n+4)*2^(n-w)) ∧ TensorReconstructs B t F := by
  let k := min (t-1) (w/digits n+1)
  have hk : 0 < k := lt_min (by omega) (Nat.succ_pos _)
  have hu : k ≤ w/digits n+1 := min_le_right _ _
  have hp : 2^w ≤ B^(2*k) := by
    unfold k
    rcases min_choice (t-1) (w/digits n+1) with he|he
    · rw [he]
      exact hsmall
    rw [he]
    exact order_budget hn hB w
  obtain ⟨F,hf,hF,he⟩ := tensor_family hw (by omega : 0 < B) hk
    (show k+1 ≤ t by unfold k; omega) hp hr
  refine ⟨F,hf.trans (le_trans ?_ (menu_count hn ha hw hc)),fun U hU =>
    (hF U hU).trans ?_,he⟩
  · exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity))
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.add_le_add_right hu _))))
  apply max_le
  · rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  exact Nat.mul_le_mul_right _ (by have := Nat.div_le_self w (digits n);omega)

theorem tensor_menu (hn : 0 < n) (ha : n ≤ a) (hw : w ≤ n) (hB : n+2 ≤ B)
    (hc : w^2 ≤ C*a*digits n) (ht : 2 ≤ t) (hr : 2^n ≤ B^(2*(t/2))) :
    ∃ F : Family n, F.card ≤ 2^((2*C+5)*a) ∧
      (∀ U ∈ F, U.card ≤ (2*n+4)*2^(n-w)) ∧ TensorReconstructs B t F := by
  apply tensor_menu_split hn ha hw hB hc ht
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) hw).trans
      (hr.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  exact hr.trans (Nat.pow_le_pow_right (by omega) (by omega))

end Positions

end QGCT.Masking
