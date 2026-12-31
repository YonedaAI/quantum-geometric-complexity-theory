module

public import QGCT.Gap.GuardPool

/-!
# Additive savings without discarding the auxiliary outputs

Batch execution and normalized submodular prices spend
at most 21/2 per added term, with an explicit rounding
correction for an odd batch.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}


def merge (e : Vertex ⊕ Fin r ≃ Fin n) (g : Wire r) (i : Fin 2) : Wire n :=
  if i.val = 0 then seven ∘ left e else g ∘ right e

theorem merge_parents (e : Vertex ⊕ Fin r ≃ Fin n) (g : Wire r) (U : Pool r) (i : Fin 2) :
    merge e g i ∈ augment e (insert g U) := by
  unfold merge
  split
  · exact Or.inl (Set.mem_singleton _)
  exact Or.inr ⟨g,Set.mem_insert _ _,rfl⟩

theorem merge_sub (e : Vertex ⊕ Fin r ≃ Fin n) (g : Wire r) (U : Pool r) :
    insert (joined e g) (extend e U) ⊆
    insert (applyGate .or (merge e g)) (augment e (insert g U)) := by
  refine Set.insert_subset (Set.mem_insert _ _) ?_
  rintro _ ⟨w,hw,rfl⟩
  exact Set.mem_insert_of_mem _ (Or.inr ⟨w,Set.mem_insert_of_mem _ hw,rfl⟩)

theorem merge_batch (e : Vertex ⊕ Fin r ≃ Fin n) (g : Wire r) (U : Pool r) (N : ℕ) :
    batchCost (insert (joined e g) (extend e U)) N + N/2 ≤
      batchCost (insert g U) N + N*11 := by
  let S := augment e (insert g U)
  have h := batch e (insert g U) N
  have hh := (gate_run S .or _ (merge_parents e g U)).trans (discard_run (merge_sub e g U))
  have hr := (produces_iff.mp (batchCost_spec S N)).trans (hh.smul N)
  have he := batchCost_le (produces_iff.mpr hr)
  unfold S at he
  omega

theorem merge_price (e : Vertex ⊕ Fin r ≃ Fin n) (g : Wire r) (U : Pool r) :
    maximumPrice (insert (joined e g) (extend e U)) ≤ maximumPrice (insert g U) + 21/2 := by
  let S := augment e (insert g U)
  obtain ⟨b,hb,p,hp⟩ := maximumPrice_attained (insert (joined e g) (extend e U))
  have hh : p.value (insert (joined e g) (extend e U)) ≤ p.value S + b :=
    (p.mono (merge_sub e g U)).trans (p.step _ _ _ (merge_parents e g U))
  have hc := (price_le_maximum p hb S).trans (price e (insert g U))
  rw [← hp]
  have hu : (p.value (insert (joined e g) (extend e U)):ℝ)/b ≤ (p.value S:ℝ)/b + 1 := by
    rw [← div_self (show (b:ℝ) ≠ 0 by positivity),← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)
  linarith only [hu,hc]

theorem attach_batch (g : Wire r) (U : Pool r) (m N : ℕ) :
    batchCost (attach g U m) N + m*(N/2) ≤ batchCost (insert g U) N + N*(11*m) := by
  induction m with
  | zero => simp [attach,along,chain]
  | succ m ih =>
    have hb := merge_batch (next (r+7*m)) (chain g m) (along U m) N
    rw [attach] at ih
    rw [attach_step,Nat.succ_mul m (N/2),Nat.mul_succ 11 m,Nat.mul_add N (11*m) 11]
    omega

theorem attach_price (g : Wire r) (U : Pool r) (m : ℕ) :
    maximumPrice (attach g U m) ≤ maximumPrice (insert g U) + (21*(m:ℝ))/2 := by
  induction m with
  | zero => simp [attach,along,chain]
  | succ m ih =>
    rw [attach_step,Nat.cast_succ]
    apply (merge_price _ _ _).trans
    rw [attach] at ih
    linarith only [ih]

end QGCT.Gap.PairTests.Isolation.Guard
