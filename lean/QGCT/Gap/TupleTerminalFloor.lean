module

public import QGCT.Gap.TupleTerminalTests

/-!
# Rigidity at the first two price levels

When the optimum price is at most one above the number
of paid terminals, ordinary complexity and all finite batch
costs are exact. Otherwise the price exceeds this threshold
by at least an explicit reciprocal quadratic in the input
arity and number of outputs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Terminal

variable {E U V W : Pool n} {x y z : BooleanFunction n} {a c : ℕ}
  {A B C : Multiset (Pool n)} {o : Op} {v : Fin (signature.Arity o) → BooleanFunction n}


theorem base_price (he : Disjoint E (inputs n)) : (E.ncard:ℝ) ≤ maximumPrice E := by
  obtain ⟨_,_,p,_,hp⟩ := exact_price he Set.Subset.rfl
  rw [hp]
  exact le_add_of_nonneg_left (by positivity)

theorem first (he : Disjoint E (inputs n)) (hh : E.ncard < poolCost E) :
    (E.ncard:ℝ)+1 ≤ maximumPrice E := by
  obtain ⟨p,hp⟩ := one_unit he hh
  have hl := price_le_maximum p Nat.one_pos E
  rw [Nat.cast_one,div_one] at hl
  exact le_trans (by exact_mod_cast hp) hl

theorem second (he : Disjoint E (inputs n)) (hh : E.ncard+1 < poolCost E) :
    (E.ncard:ℝ)+1+1/budget E ≤ maximumPrice E := by
  obtain ⟨b,hb,hu,p,hp⟩ := two_units he hh
  have hd : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have h₁ : (1:ℝ)/budget E ≤ 1/b :=
    one_div_le_one_div_of_le hd (Nat.cast_le.mpr hu)
  apply le_trans _ (price_le_maximum p hb E)
  apply (add_le_add_right h₁ _).trans
  rw [le_div_iff₀ hd,add_mul,div_mul_cancel₀ _ hd.ne',mul_comm _ (b:ℝ)]
  exact_mod_cast hp

theorem second_batch (he : Disjoint E (inputs n)) (hh : E.ncard+1 < poolCost E) (N : ℕ) :
    N ≤ budget E * (batchCost E N - N*(E.ncard+1)) := by
  obtain ⟨b,hb,hu,p,hp⟩ := two_units he hh
  have hl := price_le_batch p hb E N
  have ha := Nat.mul_le_mul_left N hp
  rw [mul_add,mul_one,Nat.mul_left_comm N b] at ha
  have hc : b * (N*(E.ncard+1)) + N ≤ b * batchCost E N := by
    rw [Nat.mul_comm b (batchCost E N)]
    exact ha.trans hl
  apply le_trans _ (Nat.mul_le_mul_right _ hu)
  rw [Nat.mul_sub]
  omega

theorem zero_iff (he : Disjoint E (inputs n)) :
    poolCost E = E.ncard ↔ maximumPrice E < E.ncard+1 := by
  have hl := base_price he
  have hu := Voting.maximum_cost E
  constructor
  · intro h
    rw [h] at hu
    linarith
  intro h
  have hh : poolCost E ≤ E.ncard := le_of_not_gt (fun hh => h.not_ge (first he hh))
  exact le_antisymm hh (by exact_mod_cast hl.trans hu)

theorem one_iff (he : Disjoint E (inputs n)) :
    poolCost E = E.ncard+1 ↔ maximumPrice E = E.ncard+1 := by
  have hu := Voting.maximum_cost E
  constructor
  · intro h
    apply le_antisymm
    · rw [h] at hu
      simpa using hu
    exact first he (by omega)
  intro h
  have h₁ : E.ncard+1 ≤ poolCost E := by rw [h] at hu; exact_mod_cast hu
  apply le_antisymm _ h₁
  apply le_of_not_gt
  intro hh
  have hl := second he hh
  have hp : 0 < budget E := by unfold budget; positivity
  have : (0:ℝ) < 1/budget E := by positivity
  linarith

theorem rigid (he : Disjoint E (inputs n))
    (hh : maximumPrice E < E.ncard+1+1/budget E) :
    poolCost E ≤ E.ncard+1 ∧ maximumPrice E = poolCost E ∧
      ∀ N, batchCost E N = N*poolCost E := by
  have hl := base_price he
  have hc : poolCost E ≤ E.ncard+1 := le_of_not_gt (fun hu => hh.not_ge (second he hu))
  have hp : maximumPrice E = poolCost E := by
    rcases eq_or_lt_of_le hc with h|h
    · rw [(one_iff he).mp h,h,Nat.cast_add,Nat.cast_one]
    have h' := Voting.maximum_cost E
    exact le_antisymm h' ((Nat.cast_le.mpr (Nat.le_of_lt_succ h)).trans hl)
  refine ⟨hc,hp,fun N => le_antisymm (batchCost_upper E N) ?_⟩
  obtain ⟨_,hb⟩ := bounded_overhead E
  have hu := (hb N).1
  rw [hp] at hu
  exact_mod_cast hu

end Terminal

end QGCT.Gap.Tuple