module

public import QGCT.Masking.RigidityPlainLift

/-!
# Divisibility on a minimal relation modulo a power of two

If all higher correlations in a block are divisible by 2^d and the
block contains at least d independent signs, then each singleton
correlation is divisible by 2^d as well. This permits a simultaneous
choice of translation on every frequency with low two-adic valuation.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Rigidity

namespace SignSystem

variable {D I : Type*} [Fintype D] [DecidableEq I]
    {M : SignSystem I D} {A S : Finset I} {H : D → ℤ} {d : ℕ}

def fiber (M : SignSystem I D) (S : Finset I) (i : I) (x : D) : ℤ :=
  M.Y i x * weight M.Y (S.erase i) (fun _ => 1) x

theorem expand_fiber (M : SignSystem I D) (S : Finset I) (i : I) (H : D → ℤ) :
    ∑ x, H x * M.fiber S i x =
      ∑ T ∈ (S.erase i).powerset, ∑ x, H x * block M.Y (insert i T) x := by
  have he := expand_weight M.Y (S.erase i) (fun _ => 1) (fun x => H x * M.Y i x)
  simp only [prod_const_one,one_mul] at he
  simp only [fiber,← mul_assoc]
  rw [he]
  apply sum_congr rfl
  intro T ht
  have hi : i ∉ T := fun h => notMem_erase _ _ (mem_powerset.mp ht h)
  exact sum_congr rfl fun _ _ => by simp [block,prod_insert hi,mul_assoc]

theorem Minimal.zero_fiber (h : M.Minimal A S) {i : I} (hi : i ∈ S) :
    ∑ x, M.fiber S i x = 0 := by
  have hh := M.expand_fiber S i (fun _ => 1)
  simp only [one_mul] at hh
  rw [hh]
  exact sum_eq_zero fun T ht => h.independent _
    (insert_subset hi ((mem_powerset.mp ht).trans (erase_subset _ _))) (insert_nonempty _ _)

theorem Minimal.dvd_fiber (h : M.Minimal A S) {i : I} (hi : i ∈ S)
    (hh : ∀ x, H x ^ 2 = 1) :
    (2:ℤ)^S.card ∣ ∑ x, H x * M.fiber S i x := by
  rw [← sub_zero (∑ x, H x * _),← h.zero_fiber hi,← sum_sub_distrib]
  apply dvd_sum
  intro x _
  rw [← sub_one_mul,fiber]
  have ho : (2:ℤ)^S.card = 2*2^(S.erase i).card := by
    rw [← pow_succ',card_erase_add_one hi]
  rw [ho]
  apply mul_dvd_mul
  · rcases sq_eq_one_iff.mp (hh x) with he|he <;> rw [he] <;> decide
  apply dvd_mul_of_dvd_right
  rcases weight_value M.Y (S.erase i) (fun _ => 1) M.sign_sq (fun _ => by decide) x with he|he
  · rw [he];exact dvd_zero _
  rw [he]

theorem Minimal.dvd_corr (h : M.Minimal A S) (hd : d ≤ S.card)
    (hh : ∀ x, H x ^ 2 = 1)
    (hu : ∀ T ⊆ S, 1 < T.card → (2:ℤ)^d ∣ ∑ x, H x * block M.Y T x)
    {i : I} (hi : i ∈ S) : (2:ℤ)^d ∣ corr M.Y H i := by
  have ht := (pow_dvd_pow (2:ℤ) hd).trans (h.dvd_fiber hi hh)
  rw [expand_fiber,← add_sum_erase _ _ (show ∅ ∈ (S.erase i).powerset by simp)] at ht
  have hm : (2:ℤ)^d ∣ ∑ T ∈ (S.erase i).powerset.erase ∅,
      ∑ x, H x * block M.Y (insert i T) x := by
    apply dvd_sum
    intro T hT
    obtain ⟨hne,hs⟩ := mem_erase.mp hT
    have hsub := mem_powerset.mp hs
    apply hu _ (insert_subset hi (hsub.trans (erase_subset _ _)))
    rw [card_insert_of_notMem (fun h => notMem_erase _ _ (hsub h))]
    exact Nat.succ_lt_succ (card_pos.mpr (ne_empty_iff_nonempty.mp hne))
  simpa [corr,block] using (dvd_add_left hm).mp ht

theorem Minimal.modular {B : Finset I} {N : ℤ} {c : I → ℤ}
    (h : M.Minimal A S) (hd : d ≤ S.card) (hh : ∀ x, H x ^ 2 = 1)
    (hn : N ≠ 0) (hexp : ∀ x, N * H x = ∑ i ∈ B, c i * M.Y i x)
    (hb : ∀ i ∈ B, ¬(2:ℤ)^d ∣ corr M.Y H i → i ∈ A)
    {i : I} (hi : i ∈ S) : (2:ℤ)^d ∣ corr M.Y H i := by
  apply h.dvd_corr hd hh _ hi
  intro T ht hlen
  by_contra hp
  have hne : ∑ x, H x * block M.Y T x ≠ 0 := by
    intro he
    exact hp (he.symm ▸ dvd_zero _)
  obtain ⟨j,hj,he⟩ := block_frequency hn hexp T hne
  have hn' : ¬(2:ℤ)^d ∣ corr M.Y H j := by simpa only [corr,he] using hp
  exact hlen.not_ge (h.isolated T ht j (hb j hj hn') he)

end SignSystem

end Rigidity

end QGCT.Masking
