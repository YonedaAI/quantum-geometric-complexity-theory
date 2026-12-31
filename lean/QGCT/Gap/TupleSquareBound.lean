module

public import QGCT.Gap.TupleSquarePrice

/-!
# Charges for certificates and mandatory labels add exactly
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Square

open Terminal renaming count → tally

variable {E H U V W : Pool n} {x y z : BooleanFunction n} {r a c : ℕ}
  {o : Op} {v : Fin (signature.Arity o) → BooleanFunction n}

variable {f : Code n → BooleanFunction n}


theorem initial (he : Disjoint E (inputs n)) (H : Pool n) (f : Code n → BooleanFunction n) (r : ℕ) :
    value E H f r (inputs n) ≤ (2*r+1)*tally H (inputs n) := by
  rcases le_total (tally H (inputs n)) r with h|h
  · apply (upper E f Set.Subset.rfl h).trans
    rw [raw,Terminal.no_inputs he,mul_zero,add_zero]
    exact Nat.sub_le _ _
  apply (cap _ _ _ _ _).trans
  rw [sq]
  exact Nat.mul_le_mul (by omega) h

theorem certificate (he : Disjoint E (inputs n)) (hd : Disjoint E H)
    (hf : Certifies E H f) (hi : tally H (inputs n) ≤ k) (r : ℕ) :
    ∃ p : SubmodPrice n (2*r+1),
      (2*r+1)*E.ncard + min (r^2) (2*E.ncard) ≤ p.value E + (2*r+1)*k := by
  refine ⟨Terminal.charged _ he (cheap hd hf r),?_⟩
  rw [Terminal.charged_eq _ _ _ Set.Subset.rfl]
  have := (initial he H f r).trans (Nat.mul_le_mul_left (2*r+1) hi)
  have := lower (E:=E) (Set.subset_union_left (t:=inputs n)) H f r
  change _ ≤ value E H f r (E ∪ inputs n) - value E H f r (inputs n) + _ + _
  omega

theorem bound (he : Disjoint E (inputs n)) (hd : Disjoint E H)
    (hf : Certifies E H f) (hi : tally H (inputs n) ≤ k) (r : ℕ) :
    (E.ncard:ℝ) + (min (r^2) (2*E.ncard) : ℕ) / (2*r+1:ℝ) ≤ maximumPrice E + k := by
  obtain ⟨p,hp⟩ := certificate he hd hf hi r
  have hh := price_le_maximum p (by omega) E
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hh
  apply le_trans _ (add_le_add_left hh _)
  rw [add_div_eq_mul_add_div _ _ (by positivity : (2*r+1:ℝ) ≠ 0),add_comm _ (k:ℝ),
    add_div_eq_mul_add_div _ _ (by positivity : (2*r+1:ℝ) ≠ 0),add_comm ((k:ℝ)*_),
    mul_comm (k:ℝ),mul_comm (E.ncard:ℝ)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hp) (by positivity)

theorem all_batches (he : Disjoint E (inputs n)) (hd : Disjoint E H)
    (hf : Certifies E H f) (hi : tally H (inputs n) ≤ k) (r N : ℕ) :
    N*((2*r+1)*E.ncard + min (r^2) (2*E.ncard)) ≤ (batchCost E N + N*k)*(2*r+1) := by
  obtain ⟨p,hp⟩ := certificate he hd hf hi r
  apply (Nat.mul_le_mul_left N hp).trans
  rw [mul_add,add_mul (batchCost E N)]
  exact Nat.add_le_add (price_le_batch p (by omega) E N) (by rw [mul_comm (2*r+1),mul_assoc])

end Square

end QGCT.Gap.Tuple