module

public import QGCT.Gap.PromiseXor

/-!
# Transferring savings against every compatible ordinary circuit

One completion realizes the batch savings and lower cost.
All other completions incur at least its ordinary cost.
The comparison also works when the old task is partial.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Promise

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

variable {T : Tests r} {U : Tests n} {p : Program signature n k}

variable {F : Wire (r+7*m)} {α β : ℝ}
local notation "oneWire" => Cslib.Circuits.single

theorem lower (h : Both T) (hF : Passes (expand T m) F)
    {c : ℕ} (hc : ∀ u, Passes T u → c ≤ poolCost {u}) :
    c + 11*m ≤ poolCost {F} := by
  obtain ⟨t,ht⟩ := poolCost_spec ({F} : Pool (r+7*m))
  obtain ⟨j,Q,u,hQ,hu,hk,_⟩ := inverse h hF (ht (Set.mem_singleton _))
  exact (Nat.add_le_add_right ((hc u hu).trans (poolCost_le Q
    (Set.singleton_subset_iff.mpr hQ))) _).trans hk

theorem savings (h : Both T) (g : Wire r) (hF : Passes (expand T m) F)
    {c : ℕ} (hc : ∀ u, Passes T u → c ≤ poolCost {u}) (N : ℕ) :
    batchCost {chain g m} N + N*c + m*(N/2) ≤ N*poolCost {F} + batchCost {g} N := by
  have hh := Nat.mul_le_mul_left N (lower h hF hc)
  rw [Nat.mul_add] at hh
  have hb := chain_batch g m N
  omega

theorem savings_price (h : Both T) (hF : Passes (expand T m) F)
    {c : ℕ} (hc : ∀ u, Passes T u → c ≤ poolCost {u}) (g : Wire r) :
    maximumPrice {chain g m} + (c:ℝ) + (m:ℝ)/2 ≤ (poolCost {F}:ℝ) + maximumPrice {g} := by
  have hh : (c:ℝ) + 11*m ≤ poolCost {F} := by exact_mod_cast lower h hF hc
  linarith only [chain_price g m,hh]

theorem transfer (h : Both T) (hg : Passes T g) (m : ℕ)
    {c : ℕ} (hc : ∀ u, Passes T u → c ≤ poolCost {u}) :
    ∃ f, Passes (expand T m) f ∧
      ∀ F, Passes (expand T m) F →
        c + 11*m ≤ poolCost {F} ∧
        maximumPrice {f} + (c:ℝ) + (m:ℝ)/2 ≤ (poolCost {F}:ℝ) + maximumPrice {g} ∧
        ∀ N, batchCost {f} N + N*c + m*(N/2) ≤ N*poolCost {F} + batchCost {g} N :=
  ⟨chain g m,hg.chain m,fun _ hF =>
    ⟨lower h hF hc,savings_price h hF hc _,savings h g hF hc⟩⟩

theorem sparse_transfer (hg : ¬ Static g) (m : ℕ) :
    ∃ S : Finset (BitString (r+7*m)),
      64^m * S.card ≤ (4*m+1)*13^m * 2^(r+7*m) ∧
      ∀ F, (∀ x ∈ S, F x = chain g m x) →
        poolCost {g} + 11*m ≤ poolCost {F} ∧ binarySize g + 11*m ≤ binarySize F ∧
        maximumPrice {chain g m} + (poolCost {g}:ℝ) + (m:ℝ)/2 ≤
          (poolCost {F}:ℝ) + maximumPrice {g} ∧
        ∀ N, batchCost {chain g m} N + N*poolCost {g} + m*(N/2) ≤
          N*poolCost {F} + batchCost {g} N := by
  refine ⟨testSet g m,test_fraction _ _,fun F hh => ?_⟩
  have hF := test_iff.mpr hh
  have hc : ∀ u, Passes (full g) u → poolCost {g} ≤ poolCost {u} :=
    fun _ h => (congrArg (fun f => poolCost {f}) (full_eq h).symm).le
  exact ⟨completion_pool hg hF,completion_binary hg hF,savings_price (both_full hg) hF hc _,
    savings (both_full hg) g hF hc⟩

end QGCT.Gap.PairTests.Isolation.Promise
