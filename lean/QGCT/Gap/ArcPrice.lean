module

public import QGCT.Gap.ArcGates

/-!
# Combining output count and ordered change coverage

The certificate is an integral coverage price. Every selected
output counts once. A test counts once when it changes an output
which already changed at a strictly earlier test.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Arc

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {g h : BooleanFunction n} {i j : Fin m}

variable {A : Screen n m} {P : Family A}

namespace Family

variable (P : Family A)

theorem paid_mono : Monotone P.paid := by
  intro S T he i hi
  obtain ⟨f,hf,hu⟩ := mem_paid.mp hi
  exact first (he hf) hu

theorem outputs_mono : Monotone P.outputs :=
  fun _ _ he _ hf => mem_outputs.mpr ((mem_outputs.mp hf).imp_left fun h => he h)

theorem paid_square (S T : Pool n) :
    (P.paid (S ∪ T)).card + (P.paid (S ∩ T)).card ≤ (P.paid S).card + (P.paid T).card := by
  rw [← card_union_add_card_inter (P.paid S) (P.paid T)]
  refine Nat.add_le_add (card_le_card ?_) (card_le_card
    (subset_inter (P.paid_mono Set.inter_subset_left) (P.paid_mono Set.inter_subset_right)))
  intro i hi
  obtain ⟨f,hf,hu⟩ := mem_paid.mp hi
  exact mem_union.mpr (hf.imp (fun h => first h hu) (fun h => first h hu))

theorem outputs_square (S T : Pool n) :
    (P.outputs (S ∪ T)).card + (P.outputs (S ∩ T)).card =
      (P.outputs S).card + (P.outputs T).card := by
  have hu : P.outputs (S ∪ T) = P.outputs S ∪ P.outputs T := by
    ext f; simp only [mem_outputs,mem_union,Set.mem_union]; tauto
  have hi : P.outputs (S ∩ T) = P.outputs S ∩ P.outputs T := by
    ext f; simp only [mem_outputs,mem_inter,Set.mem_inter_iff]; tauto
  rw [hu,hi,card_union_add_card_inter]

def price : SubmodPrice n 1 where
  value S := (P.paid S).card + (P.outputs S).card
  mono _ _ h := Nat.add_le_add (card_le_card (P.paid_mono h)) (card_le_card (P.outputs_mono h))
  free := by simp [P.paid_inputs,P.outputs_inputs]
  submod S T := by linarith only [P.paid_square S T,P.outputs_square S T]
  step S o v hv := by
    have hg := P.gate S o v hv
    have hh := P.output_step S (applyGate o v)
    unfold Budget at hg
    omega

def after (A : Screen n m) (S : Pool n) :=
  univ.filter fun i => ∃ f ∈ S, i ∈ A.active f ∧ A.Earlier f i

theorem mem_after : i ∈ after A S ↔ ∃ f ∈ S, i ∈ A.active f ∧ A.Earlier f i :=
  by simp [after]

theorem after_eq : P.paid P.select = after A P.select := by
  ext i
  rw [mem_paid,mem_after]
  exact exists_congr fun f => and_congr_right fun hf => selected hf

theorem total : P.price.value P.select = Nat.card P.select + (after A P.select).card := by
  have he : P.outputs P.select = P.select.toFinset := by simp [outputs]
  change (P.paid P.select).card + (P.outputs P.select).card = _
  rw [after_eq,he,Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card',Nat.add_comm]

theorem maximum : ((Nat.card P.select + (after A P.select).card:ℕ):ℝ) ≤ maximumPrice P.select :=
  by simpa only [P.total,Nat.cast_one,div_one] using price_le_maximum P.price Nat.one_pos P.select

theorem batch (N : ℕ) :
    N*(Nat.card P.select + (after A P.select).card) ≤ batchCost P.select N := by
  simpa only [P.total,mul_one] using price_le_batch P.price Nat.one_pos P.select N

theorem circuit : Nat.card P.select + (after A P.select).card ≤ poolCost P.select := by
  simpa only [batchCost_one,one_mul] using P.batch 1

theorem reserve {Z : Multiset (Pool n)}
    (hr : Run (rules n) (Z + N • {∅}) (Z + N • {P.select}) c) :
    N*(Nat.card P.select + (after A P.select).card) ≤ c := by
  have hh := hr.reserve_bound (score_feasible P.price Nat.one_pos)
  rw [score_empty,sub_zero,score,Nat.cast_one,div_one,P.total] at hh
  exact_mod_cast hh

end Family

end QGCT.Gap.Library.Arc
