module

public import QGCT.Gap.TwistRound

/-!
# Universal finite batch error for triple disjunctions

Round each pair count independently. Each remaining local
deficit can be repaired separately. Averaging the resulting
upper bounds gives an additive error at most 8/27 per output.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.RandomRound

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n N : ℕ} {F : Family n} {w : Pair n → ℝ}

theorem eligible_size (T : Triple n) : (eligible T).card = 3 := by
  have h : (eligible T).card = (T.val.powersetCard 2).card := by
    refine card_bij (fun D _ => D.val) ?_ ?_ ?_
    · exact fun D hd => mem_powersetCard.mpr ⟨mem_eligible.mp hd,D.property⟩
    · exact fun _ _ _ _ he => Subtype.ext he
    intro A ha
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
    exact ⟨⟨A,hc⟩,mem_eligible.mpr hs,rfl⟩
  rw [h,card_powersetCard,T.property]
  decide

theorem repair (F : Family n) (N : ℕ) (u : Pairs n) :
    integerCost F N ≤ u.card + ∑ T ∈ F, (N-multiplicity T u) := by
  have h (T : Triple n) : ∃ D, Hit T D := by
    obtain ⟨D,hd⟩ := card_pos.mp (show 0 < (eligible T).card by rw [eligible_size]; decide)
    exact ⟨D,mem_eligible.mp hd⟩
  choose D hD using h
  let add (T : Triple n) : Pairs n := (N-multiplicity T u) • ({D T} : Pairs n)
  have hc : Covers F N (u + ∑ T ∈ F, add T) := by
    intro T ht
    rw [← add_sum_erase _ add ht,multiplicity_add,multiplicity_add]
    have he : multiplicity T (add T) = N-multiplicity T u := by simp [add,hD]
    omega
  exact hc.integer_upper.trans_eq (by simp [add,Multiset.card_sum])

def scaled (hw : FractionalCover F w) (N : ℕ) : Vector (Pair n) :=
  ⟨fun D => N*w D,fun D => mul_nonneg (Nat.cast_nonneg _) (hw.1 D)⟩

theorem estimate (hw : FractionalCover F w) (N : ℕ) :
    (integerCost F N : ℝ) ≤ N*(∑ D, w D) + F.card*(8/27:ℝ) := by
  let v := scaled hw N
  let q (x : Pair n → Bool) (T : Triple n) := N - ∑ D ∈ eligible T, v.amount x D
  have hs (T) (ht : T ∈ F) : v.trial.mean (fun x => (q x T : ℝ)) ≤ 8/27 := by
    refine v.short (eligible_size T) ?_
    change (N:ℝ) ≤ ∑ D ∈ eligible T, N*w D
    rw [← mul_sum]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (hw.2 T ht)
  have hg (x : Pair n → Bool) : (integerCost F N : ℝ) ≤
      ((∑ D, v.amount x D : ℕ) : ℝ) + ∑ T ∈ F, (q x T : ℝ) := by
    have h := repair F N (pack (v.amount x))
    rw [card_pack] at h
    simp only [multiplicity_pack] at h
    unfold q
    exact_mod_cast h
  have hu := v.trial.monotone _ _ hg
  rw [Trial.const,Trial.add,v.average,Trial.interchange] at hu
  refine hu.trans (add_le_add ?_ ?_)
  · change ∑ D, N*w D ≤ _
    rw [mul_sum]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hs

theorem upper (F : Family n) (N : ℕ) :
    (batchCost (outputs F) N : ℝ) ≤ N*maximumPrice (outputs F) + F.card*(8/27:ℝ) := by
  obtain ⟨_,_,_,_,hw,he⟩ := fractional_attained F
  have h := estimate hw N
  rw [he] at h
  rw [integer_exact,fractional_exact,Nat.cast_add,Nat.cast_mul,mul_add,add_assoc]
  exact add_le_add le_rfl h

theorem ordinary (F : Family n) :
    (poolCost (outputs F) : ℝ) ≤ maximumPrice (outputs F) + F.card*(8/27:ℝ) := by
  simpa only [batchCost_one,Nat.cast_one,one_mul] using upper F 1

end QGCT.Gap.Cover.RandomRound
