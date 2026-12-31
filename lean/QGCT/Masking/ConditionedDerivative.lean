module

public import QGCT.Masking.Conditioned
public import QGCT.Masking.PairTensor

/-!
# Conditioning a translated tensor on a Boolean difference

Two additional slots suffice to retain just the translations where
the function changes between two specified inputs. If this event
has few positive occurrences, the majority bound uses their count
in place of the full cube size.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Rigidity
open QGCT.Batch (maximumPrice)

namespace Conditioned

variable {n m k B : ℕ} {f g : BooleanFunction n} {u v : BitString n}

def changes (f : BooleanFunction n) (u v : BitString n) : Finset (BitString n) :=
  univ.filter fun a => f (shift a u) ≠ f (shift a v)

@[simp] theorem mem_changes (f : BooleanFunction n) (u v a : BitString n) :
    a ∈ changes f u v ↔ f (shift a u) ≠ f (shift a v) := by simp [changes]

theorem entry_changes (f : BooleanFunction n) (u v : BitString n) (xs : Fin m → BitString n) :
    2 * entry f (changes f u v) xs =
      moment f xs - moment f (Fin.cons u (Fin.cons v xs)) := by
  rw [entry,changes,sum_filter,mul_sum,moment,moment,← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  cases h₁ : f (shift a u) <;> cases h₂ : f (shift a v) <;> simp [sign] <;> ring

theorem changes_card (f : BooleanFunction n) (u v : BitString n) :
    2 * ((changes f u v).card : ℝ) =
      (2:ℝ)^n - moment f ![u,v] := by
  have he := entry_changes f u v (fun _ : Fin 0 => origin n)
  have h₁ : entry f (changes f u v) (fun _ : Fin 0 => origin n) = (changes f u v).card := by
    simp [entry]
  have h₂ : moment f (fun _ : Fin 0 => origin n) = (2:ℝ)^n := by simp [moment,BitString]
  rw [h₁,h₂] at he
  have h₃ : Fin.cons u (Fin.cons v (fun _ : Fin 0 => origin n)) = ![u,v] := by
    funext i
    fin_cases i <;> rfl
  rwa [h₃] at he

theorem changes_shift_card (f : BooleanFunction n) (u v a : BitString n) :
    (changes f (shift a u) (shift a v)).card = (changes f u v).card := by
  apply card_equiv (translate a)
  intro x
  have he (y : BitString n) : shift x (shift a y) = shift (shift a x) y := by
    funext
    simp [shift,Bool.xor_comm,Bool.xor_left_comm]
  rw [mem_changes,mem_changes,translate_apply,he,he]

theorem lower (h : EvenAgreement f g (k+1)) (xs : Fin (2*k) → BitString n) :
    moment f xs = moment g xs := by
  rw [← zmoment_cast,← zmoment_cast,lower_zmoment h (by omega) (even_two_mul k)]

theorem equal_changes (h : EvenAgreement f g (k+1)) (u v : BitString n) :
    Equal f g (changes f u v) (changes g u v) (2*k) := by
  intro xs
  have hh (ℓ : ℕ) (hl : ℓ = 2*(k+1)) (ys : Fin ℓ → BitString n) :
      moment f ys = moment g ys := by subst ℓ; exact h _
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [entry_changes,entry_changes,lower h,hh _ (by omega)]

theorem changes_card_eq (h : EvenAgreement f g (k+1)) (u v : BitString n) :
    (changes f u v).card = (changes g u v).card := by
  apply Nat.cast_injective (R := ℝ)
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [changes_card,changes_card,← zmoment_cast,← zmoment_cast,
    lower_zmoment h (by omega) even_two]

theorem condition_on_change (h : EvenAgreement f g (k+1))
    (ht : (changes g u v).Nonempty) :
    ∃ S T : Finset (BitString n), Equal f g S T (2*k) ∧
      (fun _ => false) ∈ S ∧ T.Nonempty ∧ T.card = (changes g u v).card := by
  have hh : (changes f u v).Nonempty := card_pos.mp
    ((changes_card_eq h u v).symm ▸ card_pos.mpr ht)
  obtain ⟨a,ha⟩ := hh
  have hc := changes_shift_card g u v a
  refine ⟨_,_,equal_changes h (shift a u) (shift a v),?_,
    card_pos.mp (by rw [hc];exact card_pos.mpr ht),hc⟩
  change origin n ∈ _
  rw [mem_changes,shift_origin,shift_origin]
  exact (mem_changes _ _ _ _).mp ha

theorem transfer_of_change (h : EvenAgreement f g (k+1)) (hB : 0 < B) (hk : 0 < k)
    (ht : (changes g u v).Nonempty) (hc : (changes g u v).card ≤ B^(2*k)) :
    size f ≤ reconstruction n B (size g) ∧
      batchSize f ≤ reconstruction n B (batchSize g) := by
  obtain ⟨S,T,he,hs,ht',hT⟩ := condition_on_change h ht
  have hh := hT.le.trans hc
  exact ⟨he.size_le hs ht' hB hk hh,Nat.ceil_le.mpr (he.price_le hs ht' hB hk hh (Nat.le_ceil _))⟩

end Conditioned

end QGCT.Masking
