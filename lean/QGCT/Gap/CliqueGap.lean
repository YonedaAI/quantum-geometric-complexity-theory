module

public import QGCT.Gap.Cliques
public import QGCT.Gap.GraphParity

/-!
# Exact gaps on disjoint cliques

With a shared extra input, r copies of the four-vertex clique have
ordinary cost 9r and maximal submodular price 8r. Every odd batch pays
exactly r above the scaled optimum, and every even batch is optimal.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

def cliquePool (k r : ℕ) : Pool ((k+2)*r+1) := edgePool (cliques (k+2) r)

theorem clique_batch (k r N : ℕ) :
    batchCost (cliquePool k r) N = r * (N * (k+2).choose 2 + blockCost k N) := by
  rw [cliquePool,edgePool,integer_exact,triples_card,cliques_card,cliques_integer]
  ring

theorem clique_cost (k r : ℕ) :
    poolCost (cliquePool k r) = r * ((k+2).choose 2 + k+1) := by
  rw [← batchCost_one,clique_batch,blockCost]
  have he : (1+1 : ℕ)/2 = 1 := rfl
  rw [he,mul_one,one_mul]
  ring

theorem clique_two_lower (k r N : ℕ) :
    N * batchCost (cliquePool k r) 2 ≤ 2 * batchCost (cliquePool k r) N :=
  graph_two_lower _ _

theorem clique_two_optimal (k r : ℕ) :
    (batchCost (cliquePool k r) 2 : ℝ) = 2 * maximumPrice (cliquePool k r) :=
  graph_two_optimal _

theorem clique_price (k r : ℕ) :
    maximumPrice (cliquePool k r) =
      (r : ℝ) * (((k+2).choose 2 : ℝ) + (k+2:ℝ)/2) := by
  have he := clique_two_optimal k r
  rw [clique_batch,blockCost,show (2+1 : ℕ)/2 = 1 from rfl,mul_one] at he
  push_cast at he
  linarith only [he]

def fourPool (r : ℕ) : Pool (4*r+1) := cliquePool 2 r

theorem four_batch (r N : ℕ) :
    batchCost (fourPool r) N = r * (8*N + N%2) := by
  rw [fourPool,clique_batch,blockCost,show (2+2:ℕ).choose 2 = 6 by decide]
  congr 1
  omega

theorem four_cost (r : ℕ) : poolCost (fourPool r) = 9*r := by
  rw [← batchCost_one,four_batch]
  exact Nat.mul_comm _ _

theorem four_price (r : ℕ) : maximumPrice (fourPool r) = 8*r := by
  rw [fourPool,clique_price,show (2+2:ℕ).choose 2 = 6 by decide]
  push_cast
  ring

theorem four_ratio (r : ℕ) :
    8 * (poolCost (fourPool r) : ℝ) = 9 * maximumPrice (fourPool r) := by
  rw [four_cost,four_price]
  push_cast
  ring

theorem additive_gap (r : ℕ) :
    ∃ S : Pool (4*r+1), (poolCost S : ℝ) - maximumPrice S = r ∧
      ∀ N : ℕ, (batchCost S N : ℝ) = N * maximumPrice S + r * ((N%2 : ℕ) : ℝ) := by
  refine ⟨fourPool r,?_,fun N => ?_⟩
  · rw [four_cost,four_price]
    push_cast
    ring
  · rw [four_batch,four_price]
    push_cast
    ring

end QGCT.Gap.Cover
